/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Sheaf.PresheafProposition

/-!
# Indexed W-types in presheaves of setoids

Over a context `Γ`: indices `I`, shapes `A` at an index, positions `B` of a shape, and the index `src` of the child at a
position. `Ty.W I A B src : Ty (ext Γ I)` is the indexed W-type. A mutual block is the case in which the index contains the
member of the block; an inductive family with a computed index has as shapes the arguments with a proof of `Ty.id` of the
index equation.

* An element at a stage is a tree whose branching is a Kripke function (`WV.sup`): a child for every later stage, every
  restriction of the shape and every position there. The equality is a relation along the edges of the context (`WR`), so
  transport along the relation of the index is the restriction `resW`, which keeps the children. The elements of the type
  are the natural trees (`WNat`).
* `supHom`: the constructor. `Tm.fold`: the recursor into a family over the indices, with `Tm.fold_sup` by `rfl`.
* `Tm.elim`: the recursor with a motive over the trees. Its graph `ElimG` is an inductive relation, `ElimG.resp` shows by
  induction that it respects the relations, and `elimAux` computes a value with a proof that it is in the graph. The motive
  is any type of the model: a type of proofs `Ty.prf P`, a decoded code, a universe (the universe of codes is a type of
  the model over a preorder one level up).
* `Tm.elim_sup`: the computation rule, up to the relation of the motive. The induction hypotheses are a Kripke function on
  the restrictions of the arguments, and the hypothesis at a restriction of the children is the value at the children
  transported along that restriction.
* `Ty.W.induction`: induction for a predicate of the metatheory on the elements.
-/

set_option autoImplicit false

universe u

namespace Sheaf

variable {K : BasePreorder.{u}} {Γ : Ctx K}

section W

variable (I : Ty Γ) (A : Ty (ext Γ I)) (B : Ty (ext (ext Γ I) A))
  (src : Tm (ext (ext (ext Γ I) A) B) (I.sub ((wk I).comp ((wk A).comp (wk B)))))

/-- Trees with Kripke branching, indexed by the stage and the element of `ext Γ I`. -/
inductive WV : (p : K.P) → (ext Γ I).V p → Type u where
  | sup {p : K.P} {x : (ext Γ I).V p} (a : A.V p x)
      (f : ∀ (q : K.P) (h : K.le q p) (y : (ext Γ I).V q) (r : (ext Γ I).R h x y) (a' : A.V q y)
        (_ : A.R r a a') (b : B.V q ⟨y, a'⟩), WV q ⟨y.1, src.V q ⟨⟨y, a'⟩, b⟩⟩) : WV p x

/-- The restriction relation: related shapes, and children that agree at every common later stage. -/
inductive WR : {p q : K.P} → {x : (ext Γ I).V p} → {y : (ext Γ I).V q} → K.le q p →
    WV I A B src p x → WV I A B src q y → Prop where
  | mk {p q : K.P} {x : (ext Γ I).V p} {y : (ext Γ I).V q} {h : K.le q p} (e : (ext Γ I).R h x y)
      {a : A.V p x} {a' : A.V q y} {f f'} (ra : A.R e a a')
      (hf : ∀ s (k : K.le s q) (z : (ext Γ I).V s) (r' : (ext Γ I).R k y z) (a'' : A.V s z)
        (ra' : A.R r' a' a'') (b : B.V s ⟨z, a''⟩),
        WR (K.refl s) (f s (K.trans k h) z ((ext Γ I).R_trans e r') a'' (A.R_trans ra ra') b)
          (f' s k z r' a'' ra' b)) :
      WR h (.sup a f) (.sup a' f')

/-- Natural trees: the children are natural, and the branching respects the relations. -/
inductive WNat : {p : K.P} → {x : (ext Γ I).V p} → WV I A B src p x → Prop where
  | mk {p : K.P} {x : (ext Γ I).V p} {a : A.V p x} {f}
      (hc : ∀ q h y r a' ra b, WNat (f q h y r a' ra b))
      (hn : ∀ q s (h : K.le q p) (h' : K.le s q) (y : (ext Γ I).V q) (z : (ext Γ I).V s)
        (r : (ext Γ I).R h x y) (r' : (ext Γ I).R h' y z) (a₁ : A.V q y) (a₂ : A.V s z)
        (ra₁ : A.R r a a₁) (ra₂ : A.R r' a₁ a₂) (b₁ : B.V q ⟨y, a₁⟩) (b₂ : B.V s ⟨z, a₂⟩)
        (_ : B.R (edge r' ra₂) b₁ b₂),
        WR I A B src h' (f q h y r a₁ ra₁ b₁)
          (f s (K.trans h' h) z ((ext Γ I).R_trans r r') a₂ (A.R_trans ra₁ ra₂) b₂)) :
      WNat (.sup a f)

variable {I A B src}

theorem WR.inv {p q : K.P} {x : (ext Γ I).V p} {y : (ext Γ I).V q} {h : K.le q p}
    {a : A.V p x} {a' : A.V q y} {f f'} (H : WR I A B src h (.sup a f) (.sup a' f')) :
    ∃ (e : (ext Γ I).R h x y) (ra : A.R e a a'),
      ∀ s (k : K.le s q) (z : (ext Γ I).V s) (r' : (ext Γ I).R k y z) (a'' : A.V s z)
        (ra' : A.R r' a' a'') (b : B.V s ⟨z, a''⟩),
        WR I A B src (K.refl s) (f s (K.trans k h) z ((ext Γ I).R_trans e r') a'' (A.R_trans ra ra') b)
          (f' s k z r' a'' ra' b) := by
  cases H with
  | mk e ra hf => exact ⟨e, ra, hf⟩

theorem WR.edge_of {p q : K.P} {x : (ext Γ I).V p} {y : (ext Γ I).V q} {h : K.le q p}
    {w : WV I A B src p x} {w' : WV I A B src q y} (H : WR I A B src h w w') : (ext Γ I).R h x y := by
  cases H with
  | mk e ra hf => exact e

theorem WNat.child {p : K.P} {x : (ext Γ I).V p} {a : A.V p x} {f}
    (H : WNat I A B src (.sup a f)) : ∀ q h y r a' ra b, WNat I A B src (f q h y r a' ra b) := by
  cases H with
  | mk hc hn => exact hc

theorem WNat.nat {p : K.P} {x : (ext Γ I).V p} {a : A.V p x} {f}
    (H : WNat I A B src (.sup a f)) :
    ∀ q s (h : K.le q p) (h' : K.le s q) (y : (ext Γ I).V q) (z : (ext Γ I).V s)
        (r : (ext Γ I).R h x y) (r' : (ext Γ I).R h' y z) (a₁ : A.V q y) (a₂ : A.V s z)
        (ra₁ : A.R r a a₁) (ra₂ : A.R r' a₁ a₂) (b₁ : B.V q ⟨y, a₁⟩) (b₂ : B.V s ⟨z, a₂⟩)
        (_ : B.R (edge r' ra₂) b₁ b₂),
        WR I A B src h' (f q h y r a₁ ra₁ b₁)
          (f s (K.trans h' h) z ((ext Γ I).R_trans r r') a₂ (A.R_trans ra₁ ra₂) b₂) := by
  cases H with
  | mk hc hn => exact hn

/-- Reflexivity on natural trees. -/
theorem WR.refl {p : K.P} {x : (ext Γ I).V p} {w : WV I A B src p x} (H : WNat I A B src w) :
    WR I A B src (K.refl p) w w := by
  induction H with
  | mk hc hn ih =>
    exact WR.mk ((ext Γ I).R_refl _ _) (A.R_refl _ _ _) (fun s k z r' a'' ra' b => ih s k z r' a'' ra' b)

/-- Symmetry at a stage. -/
theorem WR.symm {p : K.P} {x : (ext Γ I).V p} (w : WV I A B src p x) :
    ∀ {y : (ext Γ I).V p} (w' : WV I A B src p y), WR I A B src (K.refl p) w w' →
      WR I A B src (K.refl p) w' w := by
  induction w with
  | sup a f ih =>
    intro y w' H
    cases w' with
    | sup a' f' =>
      obtain ⟨e, ra, hf⟩ := H.inv
      refine WR.mk ((ext Γ I).R_symm e) (A.R_symm ra) (fun s k z r' a'' ra' b => ?_)
      exact ih s k z r' a'' ra' b _
        (hf s k z ((ext Γ I).R_trans ((ext Γ I).R_symm e) r') a''
          (A.R_trans (A.R_symm ra) ra') b)

/-- Transitivity along composites. -/
theorem WR.trans {p : K.P} {x : (ext Γ I).V p} (w₁ : WV I A B src p x) :
    ∀ {q s : K.P} {y : (ext Γ I).V q} {z : (ext Γ I).V s} {h : K.le q p} {h' : K.le s q}
      (w₂ : WV I A B src q y) (w₃ : WV I A B src s z), WR I A B src h w₁ w₂ → WR I A B src h' w₂ w₃ →
      WR I A B src (K.trans h' h) w₁ w₃ := by
  induction w₁ with
  | sup a f ih =>
    intro q s y z h h' w₂ w₃ H H'
    cases w₂ with
    | sup a₂ f₂ =>
      cases w₃ with
      | sup a₃ f₃ =>
        obtain ⟨e, ra, hf⟩ := H.inv
        obtain ⟨e', ra', hf'⟩ := H'.inv
        refine WR.mk ((ext Γ I).R_trans e e') (A.R_trans ra ra') (fun t k z' r' a'' ra'' b => ?_)
        exact ih t _ z' _ a'' _ b _ _
          (hf t (K.trans k h') z' ((ext Γ I).R_trans e' r') a'' (A.R_trans ra' ra'') b)
          (hf' t k z' r' a'' ra'' b)

/-- The restriction of a tree: the restricted shape, the same children. -/
def resW {p q : K.P} {x : (ext Γ I).V p} {y : (ext Γ I).V q} {h : K.le q p} (e : (ext Γ I).R h x y) :
    WV I A B src p x → WV I A B src q y
  | .sup a f => .sup (A.res e a) (fun s k z r' a'' ra' b =>
      f s (K.trans k h) z ((ext Γ I).R_trans e r') a'' (A.R_trans (A.res_R e a) ra') b)

theorem resW_nat {p q : K.P} {x : (ext Γ I).V p} {y : (ext Γ I).V q} {h : K.le q p}
    (e : (ext Γ I).R h x y) {w : WV I A B src p x} (H : WNat I A B src w) :
    WNat I A B src (resW e w) := by
  cases w with
  | sup a f =>
    refine WNat.mk (fun s k z r' a'' ra' b => H.child _ _ _ _ _ _ _) ?_
    intro s t k k' z z' r r' a₁ a₂ ra₁ ra₂ b₁ b₂ rb
    exact H.nat s t (K.trans k h) k' z z' ((ext Γ I).R_trans e r) r' a₁ a₂
      (A.R_trans (A.res_R e a) ra₁) ra₂ b₁ b₂ rb

theorem resW_R {p q : K.P} {x : (ext Γ I).V p} {y : (ext Γ I).V q} {h : K.le q p}
    (e : (ext Γ I).R h x y) {w : WV I A B src p x} (H : WNat I A B src w) :
    WR I A B src h w (resW e w) := by
  cases w with
  | sup a f =>
    exact WR.mk e (A.res_R e a) (fun s k z r' a'' ra' b => WR.refl (H.child _ _ _ _ _ _ _))

theorem WR.func {p q : K.P} {x : (ext Γ I).V p} {y₁ y₂ : (ext Γ I).V q} {h : K.le q p}
    {w : WV I A B src p x} {w₁ : WV I A B src q y₁} {w₂ : WV I A B src q y₂}
    (H₁ : WR I A B src h w w₁) (H₂ : WR I A B src h w w₂) : WR I A B src (K.refl q) w₁ w₂ := by
  cases w with
  | sup a f =>
    cases w₁ with
    | sup a₁ f₁ =>
      cases w₂ with
      | sup a₂ f₂ =>
        obtain ⟨e₁, ra₁, hf₁⟩ := H₁.inv
        obtain ⟨e₂, ra₂, hf₂⟩ := H₂.inv
        refine WR.mk ((ext Γ I).R_func e₁ e₂) (A.R_func ra₁ ra₂) (fun s k z r' a'' ra' b => ?_)
        have h₁ := hf₁ s k z ((ext Γ I).R_trans ((ext Γ I).R_func e₁ e₂) r') a''
          (A.R_trans (A.R_func ra₁ ra₂) ra') b
        have h₂ := hf₂ s k z r' a'' ra' b
        exact WR.trans _ _ _ (WR.symm _ _ h₁) h₂

variable (I A B src)

/-- **The indexed W-type of the presheaf model**, a type over the indices, in the universe of its data. -/
def Ty.W : Ty (ext Γ I) where
  V := fun p x => {w : WV I A B src p x // WNat I A B src w}
  R := fun {_ _ h _ _} _ w w' => WR I A B src h w.1 w'.1
  R_refl := fun _ _ w => WR.refl w.2
  R_symm := fun e => WR.symm _ _ e
  R_trans := fun e e' => WR.trans _ _ _ e e'
  res := fun r w => ⟨resW r w.1, resW_nat r w.2⟩
  res_R := fun r w => resW_R r w.2
  R_func := fun e e' => WR.func e e'

/-- The index of the child at a position, as a substitution. -/
def childIdx : Hom (ext (ext (ext Γ I) A) B) (ext Γ I) :=
  extend ((wk I).comp ((wk A).comp (wk B))) src

/-- The children at a shape, for a family `X`: `Π (b : B), X (src b)`. -/
abbrev childrenTy (X : Ty (ext Γ I)) : Ty (ext (ext Γ I) A) := Ty.pi B (X.sub (childIdx I A B src))

/-- The context of the arguments of the constructor. -/
abbrev argCtx (X : Ty (ext Γ I)) : Ctx K := ext (ext (ext Γ I) A) (childrenTy I A B src X)

/-- The projection of the arguments to the index. -/
abbrev argIdx (X : Ty (ext Γ I)) : Hom (argCtx I A B src X) (ext Γ I) :=
  (wk A).comp (wk (childrenTy I A B src X))

/-- **The constructor**, a substitution over the indices. -/
def supHom : Hom (argCtx I A B src (Ty.W I A B src)) (ext (ext Γ I) (Ty.W I A B src)) where
  map := fun _ g => ⟨g.1.1, ⟨.sup g.1.2 (fun q h y r a' ra b => (g.2.1 q h ⟨y, a'⟩ ⟨r, ra⟩ b).1),
    WNat.mk (fun q h y r a' ra b => (g.2.1 q h ⟨y, a'⟩ ⟨r, ra⟩ b).2)
      (fun q s h h' y z r r' a₁ a₂ ra₁ ra₂ b₁ b₂ rb =>
        g.2.2 q s h h' ⟨y, a₁⟩ ⟨z, a₂⟩ ⟨r, ra₁⟩ ⟨r', ra₂⟩ b₁ b₂ rb)⟩⟩
  rel := fun e => ⟨e.fst.fst, WR.mk e.fst.fst e.fst.snd
    (fun s k z r' a'' ra' b => e.snd s k ⟨z, a''⟩ ⟨r', ra'⟩ b)⟩

/-- The arguments of the constructor at a node of a natural tree. -/
abbrev nodeArgs {I : Ty Γ} {A : Ty (ext Γ I)} {B : Ty (ext (ext Γ I) A)}
    {src : Tm (ext (ext (ext Γ I) A) B) (I.sub ((wk I).comp ((wk A).comp (wk B))))}
    {p : K.P} {x : (ext Γ I).V p} (a : A.V p x)
    (f : ∀ (q : K.P) (h : K.le q p) (y : (ext Γ I).V q) (r : (ext Γ I).R h x y) (a' : A.V q y)
      (_ : A.R r a a') (b : B.V q ⟨y, a'⟩), WV I A B src q ⟨y.1, src.V q ⟨⟨y, a'⟩, b⟩⟩)
    (H : WNat I A B src (.sup a f)) : (argCtx I A B src (Ty.W I A B src)).V p :=
  ⟨⟨x, a⟩, ⟨fun q h γ' r b => ⟨f q h γ'.1 r.fst γ'.2 r.snd b, H.child _ _ _ _ _ _ _⟩,
    fun q s h h' γ' γ'' r r' b b' rb =>
      H.nat q s h h' γ'.1 γ''.1 r.fst r'.fst γ'.2 γ''.2 r.snd r'.snd b b' rb⟩⟩

section Fold

variable {I A B src}
variable (X : Ty (ext Γ I)) (alg : Tm (argCtx I A B src X) (X.sub (argIdx I A B src X)))

/-- The graph of the recursor. -/
inductive FoldG : {p : K.P} → {x : (ext Γ I).V p} → WV I A B src p x → X.V p x → Prop where
  | mk {p : K.P} {x : (ext Γ I).V p} (a : A.V p x) (f)
      (φ : (childrenTy I A B src X).V p ⟨x, a⟩)
      (hφ : ∀ q h y r a' ra b, FoldG (f q h y r a' ra b) (φ.1 q h ⟨y, a'⟩ ⟨r, ra⟩ b)) :
      FoldG (.sup a f) (alg.V p ⟨⟨x, a⟩, φ⟩)

variable {X alg}

/-- The graph respects the relations: related trees have related values. -/
theorem FoldG.resp {p : K.P} {x : (ext Γ I).V p} {w : WV I A B src p x} {v : X.V p x}
    (G : FoldG X alg w v) :
    ∀ {q : K.P} {y : (ext Γ I).V q} {h : K.le q p} {w' : WV I A B src q y} {v' : X.V q y}
      (e : (ext Γ I).R h x y), FoldG X alg w' v' → WR I A B src h w w' → X.R e v v' := by
  induction G with
  | mk a f φ hφ ih =>
    intro q y h w' v' e G' H
    cases G' with
    | mk a' f' φ' hφ' =>
      obtain ⟨e₀, ra, hf⟩ := H.inv
      refine alg.R (h := h) (γ := ⟨⟨_, a⟩, φ⟩) (γ' := ⟨⟨_, a'⟩, φ'⟩) ⟨⟨e, ra⟩, ?_⟩
      intro s k γ'' r' b
      exact ih s _ γ''.1 _ γ''.2 _ b _ (hφ' s k γ''.1 r'.fst γ''.2 r'.snd b)
        (hf s k γ''.1 r'.fst γ''.2 r'.snd b)

/-- The recursor on trees: a value with a proof that it is in the graph. Structural recursion; the
naturality of the function of the recursive values is `FoldG.resp`. -/
def foldAux : {p : K.P} → {x : (ext Γ I).V p} → (w : WV I A B src p x) → WNat I A B src w →
    {v : X.V p x // FoldG X alg w v}
  | p, x, .sup a f, H =>
    ⟨alg.V p ⟨⟨x, a⟩, ⟨fun q h γ' r b =>
        (foldAux (f q h γ'.1 r.fst γ'.2 r.snd b) (H.child _ _ _ _ _ _ _)).1,
      fun q s h h' γ' γ'' r r' b b' rb =>
        (foldAux (f q h γ'.1 r.fst γ'.2 r.snd b) (H.child _ _ _ _ _ _ _)).2.resp _
          (foldAux (f s (K.trans h' h) γ''.1 _ γ''.2 _ b') (H.child _ _ _ _ _ _ _)).2
          (H.nat q s h h' γ'.1 γ''.1 r.fst r'.fst γ'.2 γ''.2 r.snd r'.snd b b' rb)⟩⟩,
      FoldG.mk a f _ (fun q h y r a' ra b =>
        (foldAux (f q h y r a' ra b) (H.child _ _ _ _ _ _ _)).2)⟩

variable (X alg)

/-- **The recursor** into a family over the indices. -/
def Tm.fold : Tm (ext (ext Γ I) (Ty.W I A B src)) (X.sub (wk (Ty.W I A B src))) where
  V := fun _ g => (foldAux (X := X) (alg := alg) g.2.1 g.2.2).1
  R := fun {_ _ _ g g'} e =>
    (foldAux (X := X) (alg := alg) g.2.1 g.2.2).2.resp e.fst (foldAux g'.2.1 g'.2.2).2 e.snd

/-- The recursive values at the children of the generic node, as an element of `Π (b : B), X (src b)`. -/
def foldChildren (p : K.P) (g : (argCtx I A B src (Ty.W I A B src)).V p) :
    (childrenTy I A B src X).V p g.1 :=
  ⟨fun q h γ' r b => (Tm.fold X alg).V q ⟨_, g.2.1 q h γ' r b⟩,
    fun q s h h' γ' γ'' r r' b b' rb =>
      (Tm.fold X alg).R (h := h') (γ := ⟨_, g.2.1 q h γ' r b⟩)
        (γ' := ⟨_, g.2.1 s (K.trans h' h) γ'' ((ext (ext Γ I) A).R_trans r r') b'⟩)
        ⟨(childIdx I A B src).rel (edge r' rb), g.2.2 q s h h' γ' γ'' r r' b b' rb⟩⟩

/-- **The computation rule holds by `rfl`** at every stage and every argument of the constructor:
the recursor at a node is the algebra at the recursive values of the children. -/
theorem Tm.fold_sup (p : K.P) (g : (argCtx I A B src (Ty.W I A B src)).V p) :
    (Tm.fold X alg).V p ((supHom I A B src).map p g) = alg.V p ⟨g.1, foldChildren X alg p g⟩ :=
  rfl

end Fold

/-! ## The recursor with a motive over the trees -/

section Elim

/-- The child at a position of the generic node, with its index: `(i, a, f, b) ↦ (src b, f b)`. -/
def evalHom : Hom (ext (argCtx I A B src (Ty.W I A B src))
      (B.sub (wk (childrenTy I A B src (Ty.W I A B src)))))
    (ext (ext Γ I) (Ty.W I A B src)) where
  map := fun p g => ⟨⟨g.1.1.1.1, src.V p ⟨g.1.1, g.2⟩⟩,
    g.1.2.1 p (K.refl p) g.1.1 ((ext (ext Γ I) A).R_refl p g.1.1) g.2⟩
  rel := fun {p q h g g'} e =>
    have e₁ : (ext Γ I).R h ⟨g.1.1.1.1, src.V p ⟨g.1.1, g.2⟩⟩ ⟨g'.1.1.1.1, src.V q ⟨g'.1.1, g'.2⟩⟩ :=
      (childIdx I A B src).rel (edge e.fst.fst e.snd)
    ⟨e₁, WR.trans _ _ _
        (g.1.2.2 p q (K.refl p) h g.1.1 g'.1.1 ((ext (ext Γ I) A).R_refl p g.1.1) e.fst.fst g.2 g'.2
          e.snd)
        (e.fst.snd q (K.refl q) g'.1.1 ((ext (ext Γ I) A).R_refl q g'.1.1) g'.2)⟩

/-- The type of the induction hypotheses: `Π (b : B), X (src b, f b)`. -/
abbrev ihTy (X : Ty (ext (ext Γ I) (Ty.W I A B src))) : Ty (argCtx I A B src (Ty.W I A B src)) :=
  Ty.pi (B.sub (wk (childrenTy I A B src (Ty.W I A B src)))) (X.sub (evalHom I A B src))

/-- The context of the eliminator: the arguments of the constructor and the induction hypotheses. -/
abbrev elimCtx (X : Ty (ext (ext Γ I) (Ty.W I A B src))) : Ctx K :=
  ext (argCtx I A B src (Ty.W I A B src)) (ihTy I A B src X)

variable {I A B src}
variable (X : Ty (ext (ext Γ I) (Ty.W I A B src)))
  (alg : Tm (elimCtx I A B src X) (X.sub ((supHom I A B src).comp (wk (ihTy I A B src X)))))

/-- The graph of the recursor. A node has the recursive values `ψ` at its children, and induction hypotheses `φ`
that are related to them. -/
inductive ElimG : {p : K.P} → {x : (ext Γ I).V p} → (w : (Ty.W I A B src).V p x) → X.V p ⟨x, w⟩ →
    Prop where
  | mk {p : K.P} (g : (argCtx I A B src (Ty.W I A B src)).V p) (φ : (ihTy I A B src X).V p g)
      (ψ : ∀ q (h : K.le q p) (γ' : (ext (ext Γ I) A).V q) (r : (ext (ext Γ I) A).R h g.1 γ')
        (b : B.V q γ'), X.V q ⟨⟨γ'.1.1, src.V q ⟨γ', b⟩⟩, g.2.1 q h γ' r b⟩)
      (hψ : ∀ q h γ' r b, ElimG (g.2.1 q h γ' r b) (ψ q h γ' r b))
      (hφ : ∀ q (h : K.le q p) (γ' : (argCtx I A B src (Ty.W I A B src)).V q)
        (r : (argCtx I A B src (Ty.W I A B src)).R h g γ') (b : B.V q γ'.1),
        X.R (h := K.refl q) (γ := ⟨⟨γ'.1.1.1, src.V q ⟨γ'.1, b⟩⟩, g.2.1 q h γ'.1 r.fst b⟩)
          (γ' := (evalHom I A B src).map q ⟨γ', b⟩)
          ⟨(ext Γ I).R_refl q _, r.snd q (K.refl q) γ'.1 ((ext (ext Γ I) A).R_refl q γ'.1) b⟩
          (ψ q h γ'.1 r.fst b) (φ.1 q h γ' r b)) :
      ElimG ((supHom I A B src).map p g).2 (alg.V p ⟨g, φ⟩)

variable {X alg}

/-- The graph respects the relations: related trees have related values. -/
theorem ElimG.resp {p : K.P} {x : (ext Γ I).V p} {w : (Ty.W I A B src).V p x} {v : X.V p ⟨x, w⟩}
    (G : ElimG X alg w v) :
    ∀ {q : K.P} {y : (ext Γ I).V q} {h : K.le q p} {w' : (Ty.W I A B src).V q y} {v' : X.V q ⟨y, w'⟩}
      (e : (ext (ext Γ I) (Ty.W I A B src)).R h ⟨x, w⟩ ⟨y, w'⟩), ElimG X alg w' v' → X.R e v v' := by
  induction G with
  | mk g φ ψ hψ hφ ih =>
    intro q y h w' v' e G'
    cases G' with
    | mk g' φ' ψ' hψ' hφ' =>
      obtain ⟨e₀, ra, hf⟩ := WR.inv e.snd
      have eg : (argCtx I A B src (Ty.W I A B src)).R h g g' :=
        ⟨⟨e₀, ra⟩, fun s k γ'' r' b => hf s k γ''.1 r'.fst γ''.2 r'.snd b⟩
      refine alg.R (h := h) (γ := ⟨g, φ⟩) (γ' := ⟨g', φ'⟩) ⟨eg, ?_⟩
      intro s k γ'' r' b
      have em : (ext (ext Γ I) (Ty.W I A B src)).R (K.refl s)
          ⟨⟨γ''.1.1.1, src.V s ⟨γ''.1, b⟩⟩,
            g.2.1 s (K.trans k h) γ''.1 ((ext (ext Γ I) A).R_trans eg.fst r'.fst) b⟩
          ⟨⟨γ''.1.1.1, src.V s ⟨γ''.1, b⟩⟩, g'.2.1 s k γ''.1 r'.fst b⟩ :=
        ⟨(ext Γ I).R_refl s _, hf s k γ''.1.1 r'.fst.fst γ''.1.2 r'.fst.snd b⟩
      have m := ih s (K.trans k h) γ''.1 ((ext (ext Γ I) A).R_trans eg.fst r'.fst) b em
        (hψ' s k γ''.1 r'.fst b)
      exact X.R_trans (X.R_trans
        (X.R_symm (hφ s (K.trans k h) γ'' ((argCtx I A B src (Ty.W I A B src)).R_trans eg r') b)) m)
        (hφ' s k γ'' r' b)

variable (X alg)

/-- The induction hypotheses at a node, from the recursive values at its children: the hypothesis at a restriction
of the children is the recursive value, transported along that restriction. -/
def elimIH {p : K.P} (g : (argCtx I A B src (Ty.W I A B src)).V p)
    (ψ : ∀ q (h : K.le q p) (γ' : (ext (ext Γ I) A).V q) (r : (ext (ext Γ I) A).R h g.1 γ')
      (b : B.V q γ'), {v : X.V q ⟨⟨γ'.1.1, src.V q ⟨γ', b⟩⟩, g.2.1 q h γ' r b⟩ //
        ElimG X alg (g.2.1 q h γ' r b) v}) : (ihTy I A B src X).V p g :=
  ⟨fun q h γ' r b => X.res (h := K.refl q)
      (γ := ⟨⟨γ'.1.1.1, src.V q ⟨γ'.1, b⟩⟩, g.2.1 q h γ'.1 r.fst b⟩)
      (γ' := (evalHom I A B src).map q ⟨γ', b⟩)
      ⟨(ext Γ I).R_refl q _, r.snd q (K.refl q) γ'.1 ((ext (ext Γ I) A).R_refl q γ'.1) b⟩
      (ψ q h γ'.1 r.fst b).1,
    fun q s h h' γ' γ'' r r' b b' rb =>
      X.R_trans (X.R_trans (X.R_symm (X.res_R _ _))
        ((ψ q h γ'.1 r.fst b).2.resp (h := h')
          (y := ⟨γ''.1.1.1, src.V s ⟨γ''.1, b'⟩⟩)
          (w' := g.2.1 s (K.trans h' h) γ''.1 ((ext (ext Γ I) A).R_trans r.fst r'.fst) b')
          ⟨(childIdx I A B src).rel (edge r'.fst rb), g.2.2 q s h h' γ'.1 γ''.1 r.fst r'.fst b b' rb⟩
          (ψ s (K.trans h' h) γ''.1 ((ext (ext Γ I) A).R_trans r.fst r'.fst) b').2))
        (X.res_R _ _)⟩

/-- The recursor on trees: a value with a proof that it is in the graph. Structural recursion. -/
def elimAux : {p : K.P} → {x : (ext Γ I).V p} → (w : WV I A B src p x) → (H : WNat I A B src w) →
    {v : X.V p ⟨x, ⟨w, H⟩⟩ // ElimG X alg ⟨w, H⟩ v}
  | p, _, .sup a f, H =>
    ⟨alg.V p ⟨nodeArgs a f H, elimIH X alg (nodeArgs a f H) (fun q h γ' r b =>
        elimAux (f q h γ'.1 r.fst γ'.2 r.snd b) (H.child _ _ _ _ _ _ _))⟩,
      ElimG.mk (nodeArgs a f H) _
        (fun q h γ' r b => (elimAux (f q h γ'.1 r.fst γ'.2 r.snd b) (H.child _ _ _ _ _ _ _)).1)
        (fun q h γ' r b => (elimAux (f q h γ'.1 r.fst γ'.2 r.snd b) (H.child _ _ _ _ _ _ _)).2)
        (fun _ _ _ _ _ => X.res_R _ _)⟩

/-- **The recursor with a motive over the trees.** -/
def Tm.elim : Tm (ext (ext Γ I) (Ty.W I A B src)) X where
  V := fun _ g => (elimAux X alg g.2.1 g.2.2).1
  R := fun {_ _ _ g g'} e => (elimAux X alg g.2.1 g.2.2).2.resp e (elimAux X alg g'.2.1 g'.2.2).2

/-- The recursive values at the children of the generic node: `fun b => elim (src b, f b)`. -/
def ihTm : Tm (argCtx I A B src (Ty.W I A B src)) (ihTy I A B src X) :=
  Tm.lam ((Tm.elim X alg).sub (evalHom I A B src))

/-- **The computation rule**, up to the relation of the motive: the recursor at a node is the algebra at the
arguments and the recursive values of the children. -/
theorem Tm.elim_sup (p : K.P) (g : (argCtx I A B src (Ty.W I A B src)).V p) :
    X.R ((ext (ext Γ I) (Ty.W I A B src)).R_refl p ((supHom I A B src).map p g))
      ((Tm.elim X alg).V p ((supHom I A B src).map p g)) (alg.V p ⟨g, (ihTm X alg).V p g⟩) := by
  refine alg.R (h := K.refl p)
    (γ := ⟨g, elimIH X alg g (fun q h γ' r b =>
      elimAux X alg (g.2.1 q h γ' r b).1 (g.2.1 q h γ' r b).2)⟩)
    (γ' := ⟨g, (ihTm X alg).V p g⟩) ?_
  refine ⟨(argCtx I A B src (Ty.W I A B src)).R_refl p g, ?_⟩
  intro s k γ'' r' b
  exact X.R_trans (X.R_symm (X.res_R _ _))
    ((elimAux X alg (g.2.1 s k γ''.1 r'.fst b).1 (g.2.1 s k γ''.1 r'.fst b).2).2.resp (h := K.refl s)
      (y := ⟨γ''.1.1.1, src.V s ⟨γ''.1, b⟩⟩)
      (w' := γ''.2.1 s (K.refl s) γ''.1 ((ext (ext Γ I) A).R_refl s γ''.1) b)
      ⟨(ext Γ I).R_refl s _, r'.snd s (K.refl s) γ''.1 ((ext (ext Γ I) A).R_refl s γ''.1) b⟩
      (elimAux X alg (γ''.2.1 s (K.refl s) γ''.1 ((ext (ext Γ I) A).R_refl s γ''.1) b).1
        (γ''.2.1 s (K.refl s) γ''.1 ((ext (ext Γ I) A).R_refl s γ''.1) b).2).2)

/-- The computation rule as an identity of the model. -/
def Tm.elim_sup_id : Tm (argCtx I A B src (Ty.W I A B src))
    (Ty.id (A := X.sub (supHom I A B src)) ((Tm.elim X alg).sub (supHom I A B src))
      (alg.sub (inst (ihTm X alg)))) where
  V := fun p g => ⟨⟨Tm.elim_sup X alg p g⟩⟩
  R := fun _ => trivial

end Elim

/-! ## Induction for predicates of the metatheory -/

/-- Induction on the elements: a predicate that holds at a node when it holds at the children holds everywhere. -/
theorem Ty.W.induction {I : Ty Γ} {A : Ty (ext Γ I)} {B : Ty (ext (ext Γ I) A)}
    {src : Tm (ext (ext (ext Γ I) A) B) (I.sub ((wk I).comp ((wk A).comp (wk B))))}
    (P : ∀ p (x : (ext Γ I).V p), (Ty.W I A B src).V p x → Prop)
    (step : ∀ p (g : (argCtx I A B src (Ty.W I A B src)).V p),
      (∀ q h γ' r b, P q _ (g.2.1 q h γ' r b)) → P p _ ((supHom I A B src).map p g).2) :
    ∀ p x w, P p x w := by
  intro p x w
  obtain ⟨w, H⟩ := w
  induction w with
  | sup a f ih =>
    exact step _ (nodeArgs a f H) (fun q h γ' r b => ih q h γ'.1 r.fst γ'.2 r.snd b _)

end W

end Sheaf
