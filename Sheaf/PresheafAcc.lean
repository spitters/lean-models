/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Sheaf.W

/-!
# Accessibility with elimination into types in presheaves of setoids

Over a context `Γ`: a type `A` and a relation `r : PRel A` on it, stable under restriction and compatible with the
equality of `A`. `r.r p γ y x` reads "`y` is below `x`".

* `PAcc r p γ x`: the accessibility predicate of the model, an inductive proposition with the Kripke rule. `x` is
  accessible at `(p, γ)` when every `y` below a restriction of `x` at a later stage is accessible there. It is stable
  under restriction and under the equality of `A` (`PAcc.mono`), so it is a proposition of the model: `Tm.acc r`, with
  the type of its proofs `Ty.Acc r`. `Ty.Acc.intro` is the introduction rule and `accInv` is the inversion.
* Accessibility corresponds to the indexed W-type `Ty.accW r` with index `A`, one shape, positions at `x` the elements of
  `Ty.below r`, the pairs of a `y` and a proof that `y` is below `x`, and child index `y`. The inductive proposition
  eliminates into types, so a proof gives a tree (`accTree`), and a tree gives a proof (`PAcc.ofTree`). Two trees over
  related elements are related (`accTree_unique`).
* `Tm.accRec`: the recursor, with a motive `C` over the proofs of accessibility, as for `Acc.rec`. The induction
  hypotheses `accIHTy r C` are a Kripke function on the pairs `(y, proof that y is below x)`. It is `Tm.elim` on the
  tree of the proof.
* `Tm.accRec_step`: the computation rule, up to the relation of the motive.
* `PRel.ofTm`: the relation given by a term of `Ty.omega` in two variables.

The last section computes the Fibonacci function by `Tm.accRec` over the one-point preorder, on the natural numbers with
`<`.
-/

set_option autoImplicit false

universe u

namespace Sheaf

open Sheaf.Setoid (Proof SmallSetoid)

variable {K : BasePreorder.{u}} {Γ : Ctx K} {A : Ty Γ}

/-! ## Relations -/

/-- A relation on a type of the model: at each stage and element of the context a relation on the elements, stable
under restriction and compatible with the equality. `r p γ y x` reads "`y` is below `x`". -/
structure PRel (A : Ty Γ) : Type u where
  /-- The relation. -/
  r : ∀ p (γ : Γ.V p), A.V p γ → A.V p γ → Prop
  /-- Stability under restriction; along the identity this is compatibility with the equality. -/
  mono : ∀ {p q} {h : K.le q p} {γ γ'} (e : Γ.R h γ γ') {x x' y y'}, A.R e x x' → A.R e y y' →
    r p γ y x → r q γ' y' x'

/-- The relation given by a proposition of the model in two variables: the first variable is `x`, the second is `y`,
and the proposition reads "`y` is below `x`". -/
def PRel.ofTm (ρ : Tm (ext (ext Γ A) (A.sub (wk A))) (Ty.omega _)) : PRel A where
  r := fun p γ y x => (ρ.V p ⟨⟨γ, x⟩, y⟩).1 p (K.refl p)
  mono := fun {p q h γ γ'} e {x x' y y'} ex ey H =>
    (ρ.R (h := h) (γ := ⟨⟨γ, x⟩, y⟩) (γ' := ⟨⟨γ', x'⟩, y'⟩) ⟨⟨e, ex⟩, ey⟩ q (K.refl q)).mp
      ((ρ.V p ⟨⟨γ, x⟩, y⟩).2 p q (K.refl p) h H)

/-! ## The accessibility predicate -/

/-- **The accessibility predicate of the model.** `x` is accessible at `(p, γ)` when for every later stage `q`,
restriction `γ'` of `γ`, restriction `x'` of `x` and `y` below `x'`, `y` is accessible at `(q, γ')`. -/
inductive PAcc (r : PRel A) : (p : K.P) → (γ : Γ.V p) → A.V p γ → Prop where
  | intro {p : K.P} {γ : Γ.V p} {x : A.V p γ}
      (H : ∀ q (h : K.le q p) (γ' : Γ.V q) (e : Γ.R h γ γ') (x' : A.V q γ'), A.R e x x' →
        ∀ y, r.r q γ' y x' → PAcc r q γ' y) : PAcc r p γ x

variable {r : PRel A}

/-- Inversion: the elements below a restriction of an accessible element are accessible. -/
theorem PAcc.inv {p : K.P} {γ : Γ.V p} {x : A.V p γ} (H : PAcc r p γ x) :
    ∀ q (h : K.le q p) (γ' : Γ.V q) (e : Γ.R h γ γ') (x' : A.V q γ'), A.R e x x' →
      ∀ y, r.r q γ' y x' → PAcc r q γ' y := by
  cases H with
  | intro H => exact H

/-- Inversion at the same stage. -/
theorem PAcc.lower{p : K.P} {γ : Γ.V p} {x y : A.V p γ} (H : PAcc r p γ x) (hy : r.r p γ y x) :
    PAcc r p γ y :=
  H.inv p (K.refl p) γ (Γ.R_refl p γ) x (A.R_refl p γ x) y hy

/-- Accessibility is stable under restriction; along the identity, under the equality of `A`. -/
theorem PAcc.mono {p : K.P} {γ : Γ.V p} {x : A.V p γ} (H : PAcc r p γ x) {q : K.P} {h : K.le q p}
    {γ' : Γ.V q} (e : Γ.R h γ γ') {x' : A.V q γ'} (ex : A.R e x x') : PAcc r q γ' x' :=
  .intro fun s k γ'' e' x'' ex' y hy =>
    H.inv s (K.trans k h) γ'' (Γ.R_trans e e') x'' (A.R_trans ex ex') y hy

/-- Two restrictions of an element along composable arrows are related along the second arrow. -/
private theorem ctx_div (Γ : Ctx K) {p q s : K.P} {h : K.le q p} {h' : K.le s q} {x : Γ.V p}
    {y : Γ.V q} {z : Γ.V s} (e : Γ.R h x y) (e' : Γ.R (K.trans h' h) x z) : Γ.R h' y z :=
  Γ.R_trans (Γ.res_R h' y) (Γ.R_func (Γ.R_trans e (Γ.res_R h' y)) e')

/-- The same for the elements of a type. -/
private theorem ty_div (A : Ty Γ) {p q s : K.P} {h : K.le q p} {h' : K.le s q} {γ₁ : Γ.V p}
    {γ₂ : Γ.V q} {γ₃ : Γ.V s} {e : Γ.R h γ₁ γ₂} {e' : Γ.R (K.trans h' h) γ₁ γ₃} {a : A.V p γ₁}
    {b : A.V q γ₂} {c : A.V s γ₃} (ra : A.R e a b) (ra' : A.R e' a c) :
    A.R (h := h') (ctx_div Γ e e') b c :=
  A.R_trans (A.res_R (Γ.res_R h' γ₂) b) (A.R_func (A.R_trans ra (A.res_R (Γ.res_R h' γ₂) b)) ra')

variable (r)

/-- **Accessibility as a proposition of the model**: at `(p, γ, x)` the sieve of the later stages at which the
restriction of `x` is accessible. -/
def Tm.acc : Tm (ext Γ A) (Ty.omega (ext Γ A)) where
  V := fun _ g => ⟨fun q h => PAcc r q (Γ.res h g.1) (A.res (Γ.res_R h g.1) g.2),
    fun _ _ h h' H => H.mono (h := h')
      (ctx_div Γ (h := h) (h' := h') (Γ.res_R h g.1) (Γ.res_R (K.trans h' h) g.1))
      (ty_div A (h := h) (h' := h') (A.res_R (Γ.res_R h g.1) g.2) (A.res_R (Γ.res_R (K.trans h' h) g.1) g.2))⟩
  R := fun {_ _ h g g'} e s h' =>
    have e₁ : Γ.R (K.refl s) (Γ.res (K.trans h' h) g.1) (Γ.res h' g'.1) :=
      ctx_div Γ (h := K.trans h' h) (h' := K.refl s) (Γ.res_R (K.trans h' h) g.1)
        (Γ.R_trans e.fst (Γ.res_R h' g'.1))
    have e₂ : A.R e₁ (A.res (Γ.res_R (K.trans h' h) g.1) g.2) (A.res (Γ.res_R h' g'.1) g'.2) :=
      ty_div A (h := K.trans h' h) (h' := K.refl s) (A.res_R _ g.2) (A.R_trans e.snd (A.res_R _ g'.2))
    ⟨fun H => PAcc.mono (r := r) H e₁ e₂, fun H => PAcc.mono (r := r) H (Γ.R_symm e₁) (A.R_symm e₂)⟩

/-- The proposition holds at a stage exactly when the element is accessible there. -/
theorem Tm.acc_iff {p : K.P} (γ : Γ.V p) (x : A.V p γ) :
    ((Tm.acc r).V p ⟨γ, x⟩).1 p (K.refl p) ↔ PAcc r p γ x :=
  ⟨fun H => PAcc.mono (r := r) (γ := Γ.res (K.refl p) γ) (x := A.res (Γ.res_R (K.refl p) γ) x) H
      (Γ.R_symm (Γ.res_R (K.refl p) γ)) (A.R_symm (A.res_R _ x)),
    fun H => PAcc.mono (r := r) H (Γ.res_R (K.refl p) γ) (A.res_R _ x)⟩

/-- **The type of the proofs of accessibility.** -/
abbrev Ty.Acc : Ty (ext Γ A) := Ty.prf (Tm.acc r)

/-- A proof of accessibility in the model, from the predicate. -/
def Ty.Acc.mk {p : K.P} {γ : Γ.V p} {x : A.V p γ} (H : PAcc r p γ x) : (Ty.Acc r).V p ⟨γ, x⟩ :=
  ⟨⟨(Tm.acc_iff r γ x).mpr H⟩⟩

/-- The predicate, from a proof of accessibility in the model. -/
theorem Ty.Acc.out {p : K.P} {g : (ext Γ A).V p} (a : (Ty.Acc r).V p g) : PAcc r p g.1 g.2 :=
  (Tm.acc_iff r g.1 g.2).mp a.down.down

/-- **The introduction rule**: an element is accessible when the elements below its restrictions are. -/
def Ty.Acc.intro {p : K.P} {γ : Γ.V p} {x : A.V p γ}
    (H : ∀ q (h : K.le q p) (γ' : Γ.V q) (e : Γ.R h γ γ') (x' : A.V q γ'), A.R e x x' →
      ∀ y, r.r q γ' y x' → (Ty.Acc r).V q ⟨γ', y⟩) : (Ty.Acc r).V p ⟨γ, x⟩ :=
  Ty.Acc.mk r (.intro fun q h γ' e x' ex y hy => Ty.Acc.out r (H q h γ' e x' ex y hy))

/-- The elements below the last variable, with the proof: the pairs `(y, proof that y is below x)`. -/
def Ty.below : Ty (ext Γ A) where
  V := fun p g => {y : A.V p g.1 // r.r p g.1 y g.2}
  R := fun e y y' => A.R e.fst y.1 y'.1
  R_refl := fun p g y => A.R_refl p g.1 y.1
  R_symm := fun h => A.R_symm h
  R_trans := fun h h' => A.R_trans h h'
  res := fun e y => ⟨A.res e.fst y.1, r.mono e.fst e.snd (A.res_R e.fst y.1) y.2⟩
  res_R := fun e y => A.res_R e.fst y.1
  R_func := fun h h' => A.R_func h h'

/-- **Inversion**, as a substitution: `(x, a, (y, h)) ↦ (y, the proof that y is accessible)`. -/
def accInv : Hom (ext (ext (ext Γ A) (Ty.Acc r)) ((Ty.below r).sub (wk (Ty.Acc r))))
    (ext (ext Γ A) (Ty.Acc r)) where
  map := fun _ g => ⟨⟨g.1.1.1, g.2.1⟩, Ty.Acc.mk r ((Ty.Acc.out r g.1.2).lower g.2.2)⟩
  rel := fun e => ⟨⟨e.fst.fst.fst, e.snd⟩, trivial⟩

/-- The type of the induction hypotheses for a motive `C`: `Π (y, h : y below x), C (y, inversion)`. -/
abbrev accIHTy (C : Ty (ext (ext Γ A) (Ty.Acc r))) : Ty (ext (ext Γ A) (Ty.Acc r)) :=
  Ty.pi ((Ty.below r).sub (wk (Ty.Acc r))) (C.sub (accInv r))

/-! ## Accessibility as a W-type -/

/-- The shapes: one at every index. -/
abbrev accShape (A : Ty Γ) : Ty (ext Γ A) := Ty.const _ (SmallSetoid.ofEq PUnit)

/-- The positions at `x`: the elements below `x`. -/
abbrev accPos : Ty (ext (ext Γ A) (accShape A)) := (Ty.below r).sub (wk (accShape A))

/-- The index of the child at a position `(y, h)`: `y`. -/
def accSrc : Tm (ext (ext (ext Γ A) (accShape A)) (accPos r))
    (A.sub ((wk A).comp ((wk (accShape A)).comp (wk (accPos r))))) where
  V := fun _ g => g.2.1
  R := fun e => e.snd

/-- **Accessibility as an indexed W-type**: index `A`, one shape, positions the elements below, child index the
element. -/
abbrev Ty.accW : Ty (ext Γ A) := Ty.W A (accShape A) (accPos r) (accSrc r)

/-- Two trees over related elements are related: the W-type is a proposition. -/
theorem accTree_unique {p : K.P} {x : (ext Γ A).V p} (w : WV A (accShape A) (accPos r) (accSrc r) p x) :
    ∀ {q : K.P} {y : (ext Γ A).V q} {h : K.le q p} (w' : WV A (accShape A) (accPos r) (accSrc r) q y),
      (ext Γ A).R h x y → WR A (accShape A) (accPos r) (accSrc r) h w w' := by
  induction w with
  | sup a f ih =>
    intro q y h w' e
    cases w' with
    | sup a' f' =>
      exact WR.mk e rfl (fun s k z r' a'' ra' b =>
        ih s (K.trans k h) z _ a'' _ b _ ((ext Γ A).R_refl s _))

/-- **The tree of a proof of accessibility**, by elimination of the inductive proposition into a type. -/
noncomputable def accTree {p : K.P} {γ : Γ.V p} {x : A.V p γ} (H : PAcc r p γ x) :
    WV A (accShape A) (accPos r) (accSrc r) p ⟨γ, x⟩ :=
  PAcc.rec (motive := fun p γ x _ => WV A (accShape A) (accPos r) (accSrc r) p ⟨γ, x⟩)
    (fun _ ih => .sup PUnit.unit (fun q h y e _ _ b => ih q h y.1 e.fst y.2 e.snd b.1 b.2)) H

/-- The tree of a proof is natural. -/
theorem accTree_nat {p : K.P} {γ : Γ.V p} {x : A.V p γ} (H : PAcc r p γ x) :
    WNat A (accShape A) (accPos r) (accSrc r) (accTree r H) := by
  induction H with
  | intro H ih =>
    exact WNat.mk (fun q h y e _ _ b => ih q h y.1 e.fst y.2 e.snd b.1 b.2)
      (fun q s h h' y z e e' _ _ _ _ b₁ b₂ rb => accTree_unique r _ _ ⟨e'.fst, rb⟩)

/-- A tree gives a proof of accessibility. -/
theorem PAcc.ofTree {p : K.P} {x : (ext Γ A).V p} (w : WV A (accShape A) (accPos r) (accSrc r) p x) :
    PAcc r p x.1 x.2 := by
  induction w with
  | sup a f ih =>
    exact .intro fun q h γ' e x' ex y hy => ih q h ⟨γ', x'⟩ ⟨e, ex⟩ PUnit.unit rfl ⟨y, hy⟩

/-- From the proofs of accessibility to the W-type. -/
noncomputable def accToTree : Hom (ext (ext Γ A) (Ty.Acc r)) (ext (ext Γ A) (Ty.accW r)) where
  map := fun _ g => ⟨g.1, ⟨accTree r (Ty.Acc.out r g.2), accTree_nat r _⟩⟩
  rel := fun e => ⟨e.fst, accTree_unique r _ _ e.fst⟩

/-- From the W-type to the proofs of accessibility. -/
def treeToAcc : Hom (ext (ext Γ A) (Ty.accW r)) (ext (ext Γ A) (Ty.Acc r)) where
  map := fun _ g => ⟨g.1, Ty.Acc.mk r (PAcc.ofTree r g.2.1)⟩
  rel := fun e => ⟨e.fst, trivial⟩

/-! ## The recursor -/

section Rec

/-- The context of the arguments of the constructor of `Ty.accW r`. -/
abbrev AccArgCtx : Ctx K := argCtx A (accShape A) (accPos r) (accSrc r) (Ty.accW r)

/-- The induction hypotheses over the trees, for a motive over the proofs. -/
abbrev AccTreeIH (C : Ty (ext (ext Γ A) (Ty.Acc r))) : Ty (AccArgCtx r) :=
  ihTy A (accShape A) (accPos r) (accSrc r) (C.sub (treeToAcc r))

/-- Arguments of the constructor are related as soon as their indices are. -/
theorem accArg_rel {p q : K.P} {h : K.le q p} {g : (AccArgCtx r).V p} {g' : (AccArgCtx r).V q}
    (e : (ext Γ A).R h g.1.1 g'.1.1) : (AccArgCtx r).R h g g' :=
  ⟨⟨e, rfl⟩, fun t _ _ _ _ => accTree_unique r _ _ ((ext Γ A).R_refl t _)⟩

/-- The arguments of the constructor at a restriction of the index: the same children. -/
def accArgRes {p q : K.P} {h : K.le q p} (g : (AccArgCtx r).V p) (γ' : (ext Γ A).V q)
    (e : (ext Γ A).R h g.1.1 γ') : (AccArgCtx r).V q :=
  ⟨⟨γ', PUnit.unit⟩, Ty.piRes _ _ (h := h) (γ := g.1) (γ' := ⟨γ', PUnit.unit⟩) ⟨e, rfl⟩ g.2⟩

variable (C : Ty (ext (ext Γ A) (Ty.Acc r)))

/-- The induction hypotheses over the proofs, from the induction hypotheses over the trees. -/
def accIH {p : K.P} (g : (AccArgCtx r).V p) (φ : (AccTreeIH r C).V p g) (a : (Ty.Acc r).V p g.1.1) :
    (accIHTy r C).V p ⟨g.1.1, a⟩ :=
  ⟨fun q h γ' e b => φ.1 q h (accArgRes r g γ'.1 e.fst) (accArg_rel r e.fst) b,
    fun q s h h' γ' γ'' e e' b b' rb =>
      φ.2 q s h h' (accArgRes r g γ'.1 e.fst) (accArgRes r g γ''.1 ((ext Γ A).R_trans e.fst e'.fst))
        (accArg_rel r e.fst) (accArg_rel r e'.fst) b b' rb⟩

variable (step : Tm (ext (ext (ext Γ A) (Ty.Acc r)) (accIHTy r C)) (C.sub (wk (accIHTy r C))))

/-- The algebra of the recursor of the W-type, from the step. -/
def accAlg : Tm (elimCtx A (accShape A) (accPos r) (accSrc r) (C.sub (treeToAcc r)))
    ((C.sub (treeToAcc r)).sub ((supHom A (accShape A) (accPos r) (accSrc r)).comp (wk (AccTreeIH r C)))) where
  V := fun p G => step.V p ⟨⟨G.1.1.1, _⟩, accIH r C G.1 G.2 _⟩
  R := fun {_ _ h G G'} E =>
    step.R (h := h) (γ := ⟨⟨G.1.1.1, _⟩, accIH r C G.1 G.2 _⟩) (γ' := ⟨⟨G'.1.1.1, _⟩, accIH r C G'.1 G'.2 _⟩)
      ⟨⟨E.fst.fst.fst, trivial⟩, fun s h' γ'' e' a =>
        C.R_trans
          (G.2.2 s s (K.trans h' h) (K.refl s) (accArgRes r G.1 γ''.1 _) (accArgRes r G'.1 γ''.1 e'.fst)
            (accArg_rel r ((ext Γ A).R_trans E.fst.fst.fst e'.fst)) (accArg_rel r ((ext Γ A).R_refl s _)) a a
            (A.R_refl _ _ _))
          (E.snd s h' (accArgRes r G'.1 γ''.1 e'.fst) (accArg_rel r e'.fst) a)⟩

/-- **The recursor of accessibility**, with a motive over the proofs: `Tm.elim` on the tree of the proof. -/
noncomputable def Tm.accRec : Tm (ext (ext Γ A) (Ty.Acc r)) C where
  V := fun p g => (Tm.elim (C.sub (treeToAcc r)) (accAlg r C step)).V p ((accToTree r).map p g)
  R := fun e => (Tm.elim (C.sub (treeToAcc r)) (accAlg r C step)).R ((accToTree r).rel e)

/-- The recursive values at the elements below: `fun (y, h) => accRec (y, inversion)`. -/
noncomputable def accIHTm : Tm (ext (ext Γ A) (Ty.Acc r)) (accIHTy r C) :=
  Tm.lam ((Tm.accRec r C step).sub (accInv r))

/-- The arguments of the constructor at the tree of a proof. -/
noncomputable def accArgs {p : K.P} (g : (ext (ext Γ A) (Ty.Acc r)).V p) : (AccArgCtx r).V p :=
  ⟨⟨g.1, PUnit.unit⟩, ⟨fun q h γ' e b =>
      ⟨accTree r ((Ty.Acc.out r g.2).inv q h γ'.1.1 e.fst.fst γ'.1.2 e.fst.snd b.1 b.2), accTree_nat r _⟩,
    fun _ _ _ _ _ _ _ e' _ _ rb => accTree_unique r _ _ ⟨e'.fst.fst, rb⟩⟩⟩

/-- **The computation rule**, up to the relation of the motive: the recursor at `x` is the step at `x` and the
function of the recursive values at the elements below `x`. -/
theorem Tm.accRec_step (p : K.P) (g : (ext (ext Γ A) (Ty.Acc r)).V p) :
    C.R ((ext (ext Γ A) (Ty.Acc r)).R_refl p g) ((Tm.accRec r C step).V p g)
      (step.V p ⟨g, (accIHTm r C step).V p g⟩) := by
  have h₁ := (Tm.elim (C.sub (treeToAcc r)) (accAlg r C step)).R (h := K.refl p)
    (γ := (accToTree r).map p g)
    (γ' := (supHom A (accShape A) (accPos r) (accSrc r)).map p (accArgs r g))
    ⟨(ext Γ A).R_refl p g.1, accTree_unique r _ _ ((ext Γ A).R_refl p g.1)⟩
  have h₂ := Tm.elim_sup (C.sub (treeToAcc r)) (accAlg r C step) p (accArgs r g)
  have h₃ := step.R (h := K.refl p)
    (γ := ⟨⟨g.1, _⟩, accIH r C (accArgs r g)
      ((ihTm (C.sub (treeToAcc r)) (accAlg r C step)).V p (accArgs r g)) _⟩)
    (γ' := ⟨g, (accIHTm r C step).V p g⟩)
    ⟨⟨(ext Γ A).R_refl p g.1, trivial⟩, fun s h' γ'' e' a =>
      (Tm.elim (C.sub (treeToAcc r)) (accAlg r C step)).R (h := K.refl s)
        (γ' := (accToTree r).map s ((accInv r).map s ⟨γ'', a⟩))
        ⟨(ext Γ A).R_refl s _, accTree_unique r _ _ ((ext Γ A).R_refl s _)⟩⟩
  exact C.R_trans (C.R_trans h₁ h₂) h₃

/-- The computation rule as an identity of the model. -/
def Tm.accRec_step_id : Tm (ext (ext Γ A) (Ty.Acc r))
    (Ty.id (Tm.accRec r C step) (step.sub (inst (accIHTm r C step)))) where
  V := fun p g => ⟨⟨Tm.accRec_step r C step p g⟩⟩
  R := fun _ => trivial

end Rec

/-! ## A test: strong recursion on the natural numbers -/

namespace AccTest

/-- The one-point preorder: presheaves on it are setoids. -/
def K1 : BasePreorder.{0} := ⟨Unit, fun _ _ => True, fun _ => trivial, fun _ _ => trivial⟩

/-- The natural numbers, as a constant type over the empty context. -/
abbrev natTy : Ty (unit K1) := Ty.const _ (SmallSetoid.ofEq Nat)

/-- The strict order of the natural numbers. -/
def ltRel : PRel natTy where
  r := fun _ _ (y x : Nat) => y < x
  mono := fun {_ _ _ _ _} _ {x x' y y' : Nat} (ex : x = x') (ey : y = y') (H : y < x) => by
    cases ex
    cases ey
    exact H

/-- Every number below `n` is accessible. -/
theorem ltAcc_aux : ∀ n m : Nat, m < n → PAcc ltRel () PUnit.unit m
  | 0, m, h => absurd h (Nat.not_lt_zero m)
  | n + 1, m, h => .intro fun _ _ _ _ (x' : Nat) (ex : m = x') (y : Nat) (hy : y < x') =>
      ltAcc_aux n y (Nat.lt_of_lt_of_le (ex ▸ hy : y < m) (Nat.le_of_lt_succ h))

/-- Every number is accessible in the model. -/
theorem ltAcc (n : Nat) : PAcc ltRel () PUnit.unit n :=
  ltAcc_aux (n + 1) n (Nat.lt_succ_self n)

/-- The context of the motive: a number and a proof that it is accessible. -/
abbrev natAccCtx : Ctx K1 := ext (ext (unit K1) natTy) (Ty.Acc ltRel)

/-- The motive: the constant family of the natural numbers. -/
abbrev natC : Ty natAccCtx := Ty.const _ (SmallSetoid.ofEq Nat)

/-- The body of the Fibonacci function by strong recursion: the values below `n` are given. -/
def fibBody : (n : Nat) → ((y : Nat) → y < n → Nat) → Nat
  | 0, _ => 0
  | 1, _ => 1
  | n + 2, ih => ih (n + 1) (Nat.lt_succ_self _) + ih n (Nat.lt_succ_of_lt (Nat.lt_succ_self _))

theorem fibBody_congr : ∀ (n : Nat) (ih ih' : (y : Nat) → y < n → Nat), (∀ y hy, ih y hy = ih' y hy) →
    fibBody n ih = fibBody n ih'
  | 0, _, _, _ => rfl
  | 1, _, _, _ => rfl
  | n + 2, ih, ih', H =>
    show ih (n + 1) _ + ih n _ = ih' (n + 1) _ + ih' n _ from congr (congrArg HAdd.hAdd (H _ _)) (H _ _)

/-- The step of the recursion, as a term of the model. -/
def fibStep : Tm (ext natAccCtx (accIHTy ltRel natC)) (natC.sub (wk (accIHTy ltRel natC))) where
  V := fun p g => fibBody g.1.1.2 (fun y hy => g.2.1 p (K1.refl p) g.1 (natAccCtx.R_refl p g.1) ⟨y, hy⟩)
  R := fun {p q h g g'} E => by
    obtain ⟨⟨⟨γ, n⟩, ⟨⟨pf⟩⟩⟩, ih⟩ := g
    obtain ⟨⟨⟨γ', n'⟩, ⟨⟨pf'⟩⟩⟩, ih'⟩ := g'
    obtain ⟨⟨⟨_, en⟩, _⟩, eih⟩ := E
    have en : n = n' := en
    cases en
    exact fibBody_congr _ _ _ (fun y hy =>
      eih q (K1.refl q) ⟨⟨γ', n⟩, ⟨⟨pf'⟩⟩⟩ (natAccCtx.R_refl q _) ⟨y, hy⟩)

/-- The Fibonacci function of the model, by `Tm.accRec`. -/
noncomputable def fibTm : Tm natAccCtx natC := Tm.accRec ltRel natC fibStep

/-- Its value at a number. -/
noncomputable def fibAt (n : Nat) : Nat := fibTm.V () ⟨⟨PUnit.unit, n⟩, Ty.Acc.mk ltRel (ltAcc n)⟩

/-- The computation rule gives the unfolding of the strong recursion. -/
theorem fibAt_eq (n : Nat) : fibAt n = fibBody n (fun y _ => fibAt y) :=
  Tm.accRec_step ltRel natC fibStep () ⟨⟨PUnit.unit, n⟩, Ty.Acc.mk ltRel (ltAcc n)⟩

/-- The Fibonacci function by structural recursion, as a reference. -/
def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

/-- The function of the model is the reference, by the computation rule. -/
theorem fibAt_fib : ∀ n, fibAt n = fib n ∧ fibAt (n + 1) = fib (n + 1)
  | 0 => ⟨fibAt_eq 0, fibAt_eq 1⟩
  | n + 1 => ⟨(fibAt_fib n).2,
      (fibAt_eq (n + 2)).trans (congr (congrArg HAdd.hAdd (fibAt_fib n).2) (fibAt_fib n).1)⟩

#guard fib 10 == 55

/-- A value, by the computation rule. The recursor goes through the recursor of the inductive proposition, which is
neither compiled nor unfolded by the kernel, so `#guard` and `rfl` do not apply to `fibAt` itself. -/
example : fibAt 10 = 55 := (fibAt_fib 10).1

end AccTest

end Sheaf
