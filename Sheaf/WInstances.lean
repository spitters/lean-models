/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Sheaf.W

/-!
# Instances of the indexed W-type, as property tests

Over the one-point preorder `K1` a presheaf of setoids is a setoid. A container of Lean types (`Cont`: indices,
shapes at an index, positions of a shape, the index of the child at a position) gives the data `I, A, B, src` of
`Ty.W`, with the equality of Lean as relations. The shapes are any type of the model whose relation implies
heterogeneous equality (`Cont.disc`), so that they can be a discrete family (`Cont.ofFam`) or a `Ty.sigma` of
arguments and a `Ty.id`.

* `Cont.Tree`: the Lean inductive family of the container. `Cont.enc` encodes it into the trees `WV`, `Cont.enc_nat`
  shows that the encoding is natural, and `Cont.encW` is the element of `Ty.W`.
* `Cont.foldAlg`, `Cont.foldAt`: an algebra of Lean functions as an algebra of the model, and `Tm.fold` at an
  encoded tree. The algebra respects pointwise equality of the recursive values (`resp`); this replaces function
  extensionality.
* `refTy`, `Cont.elimAlg`, `Cont.elimAt`: a motive over the trees `{v : X // Q w v}`, an algebra for it, and
  `Tm.elim` at an encoded tree.

The instances, each with `#guard` tests of the recursors against the Lean functions:

1. `natC`: the natural numbers. `Tm.elim` with a motive that depends on the tree (`natCountdown`), an instance of
   `Tm.elim_sup` (`natCountdown_sup`) and a use of `Ty.W.induction` (`natDouble_eq`).
2. `listC`: lists of natural numbers.
3. `vecC`: vectors, an inductive family with a computed index. The shapes at the index `n` are a `Ty.sigma` of the
   arguments of the constructor and a `Ty.id` of the index of the constructor and `n`. `Tm.fold` into a family that
   depends on the index (`vecMap`), `Tm.elim` with a motive that depends on the index (`vecToList`).
4. `tfC`: the mutual pair of trees and forests, with the index `Bool` for the member.
5. `funC β`: a type with a function field `node : (β → T) → T`, tested at `β := Bool` and at `β := Nat`.
-/

set_option autoImplicit false

namespace Sheaf.WInstances

open Sheaf.Setoid (SmallSetoid Proof)

/-! ## Discrete types over the one-point preorder -/

/-- The one-point preorder: presheaves on it are setoids. -/
@[reducible] def K1 : BasePreorder.{0} := ⟨Unit, fun _ _ => True, fun _ => trivial, fun _ _ => trivial⟩

/-- The type of a family of Lean types over a context, with heterogeneous equality as relation. The restriction is a
`cast`. -/
def famTy {Γ : Ctx K1} (F : ∀ p, Γ.V p → Type)
    (hF : ∀ {p q : K1.P} {h : K1.le q p} {x : Γ.V p} {y : Γ.V q}, Γ.R h x y → F p x = F q y) : Ty Γ where
  V := F
  R := fun _ a b => HEq a b
  R_refl := fun _ _ a => HEq.refl a
  R_symm := fun h => h.symm
  R_trans := fun h h' => h.trans h'
  res := fun r a => cast (hF r) a
  res_R := fun r a => (cast_heq (hF r) a).symm
  R_func := fun h h' => h.symm.trans h'

/-- The type of the elements `v` of a Lean type with a property `Q x v` that depends on the context, with equality of
the elements as relation. -/
def refTy {Γ : Ctx K1} (X : Type) (Q : ∀ p, Γ.V p → X → Prop)
    (hQ : ∀ {p q : K1.P} {h : K1.le q p} {x : Γ.V p} {y : Γ.V q}, Γ.R h x y → ∀ v, Q p x v → Q q y v) : Ty Γ where
  V := fun p x => {v : X // Q p x v}
  R := fun _ a b => a.1 = b.1
  R_refl := fun _ _ _ => rfl
  R_symm := fun h => h.symm
  R_trans := fun h h' => h.trans h'
  res := fun r a => ⟨a.1, hQ r a.1 a.2⟩
  res_R := fun _ _ => rfl
  R_func := fun h h' => h.symm.trans h'

/-- The type of indices: a Lean type with equality. -/
abbrev idxTy (I : Type) : Ty (unit K1) := Ty.const _ (SmallSetoid.ofEq I)

/-- The context of one index. -/
abbrev Idx (I : Type) : Ctx K1 := ext (unit K1) (idxTy I)

/-- An index as an element of the context. -/
abbrev pt {I : Type} (i : I) : (Idx I).V () := ⟨PUnit.unit, i⟩

/-! ## Containers -/

/-- A container over the one-point preorder: a Lean type of indices, a type of the model of shapes whose relation
implies heterogeneous equality, Lean types of positions, and the index of the child at a position. -/
structure Cont : Type 1 where
  /-- The indices. -/
  I : Type
  /-- The shapes at an index. -/
  A : Ty (Idx I)
  /-- Related shapes are equal. -/
  disc : ∀ {p q : K1.P} {h : K1.le q p} {x : (Idx I).V p} {y : (Idx I).V q} (r : (Idx I).R h x y)
    {a : A.V p x} {a' : A.V q y}, A.R r a a' → HEq a a'
  /-- The positions of a shape. -/
  P : ∀ i, A.V () (pt i) → Type
  /-- The index of the child at a position. -/
  nx : ∀ i (s : A.V () (pt i)), P i s → I

namespace Cont

/-- The container of a family of Lean types of shapes. -/
def ofFam (I : Type) (S : I → Type) (P : ∀ i, S i → Type) (nx : ∀ i s, P i s → I) : Cont where
  I := I
  A := famTy (fun _ x => S x.2) (fun r => congrArg S r.snd)
  disc := @fun _ _ _ _ _ _ _ _ ra => ra
  P := P
  nx := nx

variable (C : Cont)

/-- The Lean type of the shapes at an index. -/
abbrev S (i : C.I) : Type := C.A.V () (pt i)

theorem P_congr {i j : C.I} (e : i = j) {a : C.S i} {a' : C.S j} (ha : HEq a a') : C.P i a = C.P j a' := by
  cases e; cases ha; rfl

theorem nx_congr {i j : C.I} (e : i = j) {a : C.S i} {a' : C.S j} (ha : HEq a a') {b : C.P i a} {b' : C.P j a'}
    (hb : HEq b b') : C.nx i a b = C.nx j a' b' := by
  cases e; cases ha; cases hb; rfl

/-- The positions, as a type of the model. -/
def B : Ty (ext (Idx C.I) C.A) :=
  famTy (fun _ x => C.P x.1.2 x.2) (fun r => C.P_congr r.fst.snd (C.disc r.fst r.snd))

/-- The index of the child, as a term of the model. -/
def src : Tm (ext (ext (Idx C.I) C.A) C.B) ((idxTy C.I).sub ((wk (idxTy C.I)).comp ((wk C.A).comp (wk C.B)))) where
  V := fun _ x => C.nx x.1.1.2 x.1.2 x.2
  R := fun r => C.nx_congr r.fst.fst.snd (C.disc r.fst.fst r.fst.snd) r.snd

/-- The W-type of the container. -/
abbrev W : Ty (Idx C.I) := Ty.W (idxTy C.I) C.A C.B C.src

/-- The trees of the model at an index. -/
abbrev WTree (i : C.I) : Type := WV (idxTy C.I) C.A C.B C.src () (pt i)

/-- The Lean inductive family of the container. A child at a position `b` has the index `nx i s b`: a tree with a child
of another index is not well typed. -/
inductive Tree : C.I → Type where
  | sup {i : C.I} (s : C.S i) (f : (b : C.P i s) → Tree (C.nx i s b)) : Tree i

/-- The child at a position of an equal shape: the position and the result are transported along the equalities. -/
def child (T : C.I → Type) {i : C.I} (s : C.S i) (f : (b : C.P i s) → T (C.nx i s b)) {j : C.I} (e : i = j)
    (a' : C.S j) (ha : HEq s a') (b : C.P j a') : T (C.nx j a' b) :=
  cast (congrArg T (C.nx_congr e ha (cast_heq (C.P_congr e ha).symm b))) (f (cast (C.P_congr e ha).symm b))

theorem child_all (T : C.I → Type) (Q : ∀ j, T j → Prop) {i : C.I} (s : C.S i)
    (f : (b : C.P i s) → T (C.nx i s b)) (hf : ∀ b, Q _ (f b)) {j : C.I} (e : i = j) (a' : C.S j) (ha : HEq s a')
    (b : C.P j a') : Q _ (C.child T s f e a' ha b) := by
  cases e; cases ha; exact hf b

theorem child_rel (T : C.I → Type) (Rl : ∀ j k, T j → T k → Prop) {i : C.I} (s : C.S i)
    (f : (b : C.P i s) → T (C.nx i s b)) (hf : ∀ b, Rl _ _ (f b) (f b)) {j k : C.I} (e : i = j) (e' : i = k)
    (a₁ : C.S j) (a₂ : C.S k) (h₁ : HEq s a₁) (h₂ : HEq s a₂) (b₁ : C.P j a₁) (b₂ : C.P k a₂) (hb : HEq b₁ b₂) :
    Rl _ _ (C.child T s f e a₁ h₁ b₁) (C.child T s f e' a₂ h₂ b₂) := by
  cases e; cases e'; cases h₁; cases h₂; cases hb; exact hf b₁

/-- The encoding of a Lean tree. -/
def enc : {i : C.I} → C.Tree i → C.WTree i
  | _, .sup s f => .sup s (fun _ _ _ r a' ra b =>
      C.child C.WTree s (fun b => enc (f b)) r.snd a' (C.disc r ra) b)

/-- The encoding is natural. -/
theorem enc_nat : ∀ {i : C.I} (t : C.Tree i), WNat (idxTy C.I) C.A C.B C.src (C.enc t)
  | _, .sup s f => WNat.mk
      (fun _ _ _ r a' ra b => C.child_all C.WTree (fun _ w => WNat (idxTy C.I) C.A C.B C.src w) s
        (fun b => C.enc (f b)) (fun b => enc_nat (f b)) r.snd a' (C.disc r ra) b)
      (fun _ _ _ _ _ _ r r' a₁ a₂ ra₁ ra₂ b₁ b₂ rb =>
        C.child_rel C.WTree (fun _ _ w w' => WR (idxTy C.I) C.A C.B C.src (K1.refl ()) w w') s
          (fun b => C.enc (f b)) (fun b => WR.refl (enc_nat (f b))) r.snd ((Idx C.I).R_trans r r').snd a₁ a₂
          (C.disc r ra₁) (C.disc ((Idx C.I).R_trans r r') (C.A.R_trans ra₁ ra₂)) b₁ b₂ rb)

/-- The element of the W-type of a Lean tree. -/
def encW {i : C.I} (t : C.Tree i) : C.W.V () (pt i) := ⟨C.enc t, C.enc_nat t⟩

/-! ### The recursor into a family of Lean types -/

/-- A family of Lean types over the indices, as a type of the model. -/
abbrev fam (X : C.I → Type) : Ty (Idx C.I) := famTy (fun _ x => X x.2) (fun r => congrArg X r.snd)

section Fold

variable (X : C.I → Type) (step : ∀ i (s : C.S i), ((b : C.P i s) → X (C.nx i s b)) → X i)
  (resp : ∀ i (s : C.S i) (φ φ' : (b : C.P i s) → X (C.nx i s b)), (∀ b, φ b = φ' b) → step i s φ = step i s φ')

include resp in
theorem step_congr {i j : C.I} (e : i = j) {a : C.S i} {a' : C.S j} (ha : HEq a a')
    (φ : (b : C.P i a) → X (C.nx i a b)) (φ' : (b : C.P j a') → X (C.nx j a' b))
    (hφ : ∀ b b', HEq b b' → HEq (φ b) (φ' b')) : HEq (step i a φ) (step j a' φ') := by
  cases e; cases ha
  exact heq_of_eq (resp _ _ _ _ (fun b => eq_of_heq (hφ b b HEq.rfl)))

/-- An algebra of Lean functions as an algebra of the model. -/
def foldAlg : Tm (argCtx (idxTy C.I) C.A C.B C.src (C.fam X))
    ((C.fam X).sub (argIdx (idxTy C.I) C.A C.B C.src (C.fam X))) where
  V := fun p g => step g.1.1.2 g.1.2 (fun b => g.2.1 p (K1.refl p) g.1 ((ext (Idx C.I) C.A).R_refl p g.1) b)
  R := fun {p q h g g'} e => C.step_congr X step resp e.fst.fst.snd (C.disc e.fst.fst e.fst.snd) _ _
    (fun b b' hb => HEq.trans
      (g.2.2 p q (K1.refl p) h g.1 g'.1 ((ext (Idx C.I) C.A).R_refl p g.1) e.fst b b' hb)
      (e.snd q (K1.refl q) g'.1 ((ext (Idx C.I) C.A).R_refl q g'.1) b'))

/-- The recursor of the model, as a term. -/
abbrev foldTm : Tm (ext (Idx C.I) C.W) ((C.fam X).sub (wk C.W)) := Tm.fold (C.fam X) (C.foldAlg X step resp)

/-- The recursor of the model at the encoding of a Lean tree. -/
def foldAt {i : C.I} (t : C.Tree i) : X i := (C.foldTm X step resp).V () ⟨pt i, C.encW t⟩

end Fold

/-! ### The recursor with a motive over the trees -/

section Elim

variable (X : Type) (Q : ∀ p, (ext (Idx C.I) C.W).V p → X → Prop)
  (hQ : ∀ {p q : K1.P} {h : K1.le q p} {x : (ext (Idx C.I) C.W).V p} {y : (ext (Idx C.I) C.W).V q},
    (ext (Idx C.I) C.W).R h x y → ∀ v, Q p x v → Q q y v)
  (step : ∀ i (s : C.S i), (C.P i s → X) → X)
  (resp : ∀ i (s : C.S i) (φ φ' : C.P i s → X), (∀ b, φ b = φ' b) → step i s φ = step i s φ')
  (hstep : ∀ p (g : (argCtx (idxTy C.I) C.A C.B C.src C.W).V p) (φ : C.P g.1.1.2 g.1.2 → X),
    (∀ b, Q p ((evalHom (idxTy C.I) C.A C.B C.src).map p ⟨g, b⟩) (φ b)) →
      Q p ((supHom (idxTy C.I) C.A C.B C.src).map p g) (step g.1.1.2 g.1.2 φ))

include resp in
theorem stepE_congr {i j : C.I} (e : i = j) {a : C.S i} {a' : C.S j} (ha : HEq a a')
    (φ : C.P i a → X) (φ' : C.P j a' → X) (hφ : ∀ b b', HEq b b' → φ b = φ' b') : step i a φ = step j a' φ' := by
  cases e; cases ha
  exact resp _ _ _ _ (fun b => hφ b b HEq.rfl)

/-- The motive: the elements of `X` with the property `Q` at the tree. -/
abbrev motive : Ty (ext (Idx C.I) C.W) := refTy X Q hQ

/-- An algebra of Lean functions with a proof of the property, as an algebra of the model for the motive. -/
def elimAlg : Tm (elimCtx (idxTy C.I) C.A C.B C.src (C.motive X Q hQ))
    ((C.motive X Q hQ).sub ((supHom (idxTy C.I) C.A C.B C.src).comp
      (wk (ihTy (idxTy C.I) C.A C.B C.src (C.motive X Q hQ))))) where
  V := fun p g =>
    ⟨step g.1.1.1.2 g.1.1.2 (fun b =>
        (g.2.1 p (K1.refl p) g.1 ((argCtx (idxTy C.I) C.A C.B C.src C.W).R_refl p g.1) b).1),
      hstep p g.1 _ (fun b =>
        (g.2.1 p (K1.refl p) g.1 ((argCtx (idxTy C.I) C.A C.B C.src C.W).R_refl p g.1) b).2)⟩
  R := fun {p q h g g'} e => C.stepE_congr X step resp e.fst.fst.fst.snd (C.disc e.fst.fst.fst e.fst.fst.snd) _ _
    (fun b b' hb => Eq.trans
      (g.2.2 p q (K1.refl p) h g.1 g'.1 ((argCtx (idxTy C.I) C.A C.B C.src C.W).R_refl p g.1) e.fst b b' hb)
      (e.snd q (K1.refl q) g'.1 ((argCtx (idxTy C.I) C.A C.B C.src C.W).R_refl q g'.1) b'))

/-- The recursor with a motive over the trees, as a term. -/
abbrev elimTm : Tm (ext (Idx C.I) C.W) (C.motive X Q hQ) :=
  Tm.elim (C.motive X Q hQ) (C.elimAlg X Q hQ step resp hstep)

/-- The recursor with a motive over the trees at the encoding of a Lean tree. -/
def elimAt {i : C.I} (t : C.Tree i) : {v : X // Q () ⟨pt i, C.encW t⟩ v} :=
  (C.elimTm X Q hQ step resp hstep).V () ⟨pt i, C.encW t⟩

end Elim

end Cont

/-! ## 1. The natural numbers -/

section NatInstance

/-- The positions: one at `true`, none at `false`. -/
def natPos : Bool → Type
  | true => PUnit
  | false => PEmpty

/-- One index, the shapes `Bool`, one position at `true`. -/
def natC : Cont := Cont.ofFam Unit (fun _ => Bool) (fun _ s => natPos s) (fun _ _ _ => ())

/-- The tree of a numeral. -/
def natTree : Nat → natC.Tree ()
  | 0 => .sup false (fun b => nomatch (b : PEmpty))
  | n + 1 => .sup true (fun _ => natTree n)

/-- The algebra of a value at zero and a function at a successor. -/
def natStep {β : Type} (z : β) (f : β → β) : (s : Bool) → (natPos s → β) → β
  | true, φ => f (φ PUnit.unit)
  | false, _ => z

theorem natStep_resp {β : Type} (z : β) (f : β → β) :
    ∀ (s : Bool) (φ φ' : natPos s → β), (∀ b, φ b = φ' b) → natStep z f s φ = natStep z f s φ'
  | true, _, _, h => congrArg f (h PUnit.unit)
  | false, _, _, _ => rfl

/-- The recursor of the model at a numeral. -/
def natRec {β : Type} (z : β) (f : β → β) (n : Nat) : β :=
  natC.foldAt (fun _ => β) (fun _ => natStep z f) (fun _ => natStep_resp z f) (natTree n)

#guard natRec 0 (· + 2) 0 = 0
#guard natRec 0 (· + 2) 3 = 6
#guard (List.range 12).all fun n => natRec 0 (· + 2) n = 2 * n
#guard (List.range 10).all fun n => natRec 1 (2 * ·) n = 2 ^ n
#guard (List.range 8).all fun n => natRec [] (fun l => l.length :: l) n = (List.range n).reverse
#guard (List.range 8).all fun n => natRec 5 (· + 1) n = n + 5

/-- The value of a tree of the model as a numeral. -/
abbrev natVal : Tm (ext (Idx Unit) natC.W) ((natC.fam (fun _ => Nat)).sub (wk natC.W)) :=
  natC.foldTm (fun _ => Nat) (fun _ => natStep 0 (· + 1)) (fun _ => natStep_resp 0 (· + 1))

/-- The double of a tree of the model. -/
abbrev natDouble : Tm (ext (Idx Unit) natC.W) ((natC.fam (fun _ => Nat)).sub (wk natC.W)) :=
  natC.foldTm (fun _ => Nat) (fun _ => natStep 0 (· + 2)) (fun _ => natStep_resp 0 (· + 2))

/-- The value of an element of the W-type, as a natural number. -/
abbrev natValAt (p : K1.P) (x : (ext (Idx Unit) natC.W).V p) : Nat := natVal.V p x

/-- The double of an element of the W-type, as a natural number. -/
abbrev natDoubleAt (p : K1.P) (x : (ext (Idx Unit) natC.W).V p) : Nat := natDouble.V p x

/-- A use of `Ty.W.induction`: on every element of the W-type, encoded or not, the recursor for the double computes
twice the value. -/
theorem natDouble_eq : ∀ p x (w : natC.W.V p x), natDoubleAt p ⟨x, w⟩ = 2 * natValAt p ⟨x, w⟩ :=
  Ty.W.induction (fun p x w => natDoubleAt p ⟨x, w⟩ = 2 * natValAt p ⟨x, w⟩) (fun p g ih => by
    obtain ⟨⟨x, s⟩, k⟩ := g
    cases s with
    | false => rfl
    | true =>
      exact congrArg (fun n : Nat => n + 2)
        (ih p (K1.refl p) ⟨x, true⟩ ((ext (Idx Unit) natC.A).R_refl p ⟨x, true⟩) PUnit.unit))

/-- A motive that depends on the tree: the lists whose length is the value of the tree. -/
def natQ (p : K1.P) (x : (ext (Idx Unit) natC.W).V p) (v : List Nat) : Prop := v.length = natVal.V p x

theorem natQ_res {p q : K1.P} {h : K1.le q p} {x : (ext (Idx Unit) natC.W).V p} {y : (ext (Idx Unit) natC.W).V q}
    (r : (ext (Idx Unit) natC.W).R h x y) (v : List Nat) (hv : natQ p x v) : natQ q y v :=
  Eq.trans hv (eq_of_heq (natVal.R r))

/-- The algebra of the countdown: at a successor, the length of the list of the predecessor is put in front. -/
def natCountStep : (s : Bool) → (natPos s → List Nat) → List Nat :=
  natStep [] (fun l => l.length :: l)

theorem natCount_step (p : K1.P) (g : (argCtx (idxTy Unit) natC.A natC.B natC.src natC.W).V p)
    (φ : natPos g.1.2 → List Nat)
    (hφ : ∀ b, natQ p ((evalHom (idxTy Unit) natC.A natC.B natC.src).map p ⟨g, b⟩) (φ b)) :
    natQ p ((supHom (idxTy Unit) natC.A natC.B natC.src).map p g) (natCountStep g.1.2 φ) := by
  obtain ⟨⟨x, s⟩, k⟩ := g
  cases s with
  | false => rfl
  | true => exact congrArg (· + 1) (hφ PUnit.unit)

/-- The motive of the countdown, as a type of the model. -/
abbrev natMotive : Ty (ext (Idx Unit) natC.W) := natC.motive (List Nat) natQ natQ_res

/-- The algebra of the countdown, as a term of the model. -/
abbrev natCountAlg : Tm (elimCtx (idxTy Unit) natC.A natC.B natC.src natMotive)
    (natMotive.sub ((supHom (idxTy Unit) natC.A natC.B natC.src).comp
      (wk (ihTy (idxTy Unit) natC.A natC.B natC.src natMotive)))) :=
  natC.elimAlg (List Nat) natQ natQ_res (fun _ => natCountStep) (fun _ => natStep_resp _ _) natCount_step

/-- `Tm.elim` at a numeral `n`: the list `[n - 1, …, 0]` with the proof that its length is the value of the tree. -/
def natCountdown (n : Nat) : {v : List Nat // natQ () ⟨pt (), natC.encW (natTree n)⟩ v} :=
  natC.elimAt (List Nat) natQ natQ_res (fun _ => natCountStep) (fun _ => natStep_resp _ _) natCount_step (natTree n)

#guard (natCountdown 0).1 = []
#guard (natCountdown 4).1 = [3, 2, 1, 0]
#guard (List.range 9).all fun n => (natCountdown n).1 = (List.range n).reverse

/-- The instance of `Tm.elim_sup` at the countdown: at a node the recursor is the algebra at the arguments and the
recursive values, up to the relation of the motive, which is the equality of the lists. -/
theorem natCountdown_sup (g : (argCtx (idxTy Unit) natC.A natC.B natC.src natC.W).V ()) :
    ((Tm.elim natMotive natCountAlg).V () ((supHom (idxTy Unit) natC.A natC.B natC.src).map () g)).1 =
      (natCountAlg.V () ⟨g, (ihTm natMotive natCountAlg).V () g⟩).1 :=
  Tm.elim_sup natMotive natCountAlg () g

end NatInstance

/-! ## 2. Lists of natural numbers -/

section ListInstance

/-- The positions: one at `some a`, the tail; none at `none`. -/
def listPos : Option Nat → Type
  | some _ => PUnit
  | none => PEmpty

/-- One index, the shapes `Option Nat` (`none` for `nil`, `some a` for `cons a`), one position at `some a`. -/
def listC : Cont := Cont.ofFam Unit (fun _ => Option Nat) (fun _ s => listPos s) (fun _ _ _ => ())

/-- The tree of a list. -/
def listTree : List Nat → listC.Tree ()
  | [] => .sup none (fun b => nomatch (b : PEmpty))
  | a :: l => .sup (some a) (fun _ => listTree l)

/-- The algebra of a value at `nil` and a function at `cons`. -/
def listStep {β : Type} (z : β) (f : Nat → β → β) : (s : Option Nat) → (listPos s → β) → β
  | some a, φ => f a (φ PUnit.unit)
  | none, _ => z

theorem listStep_resp {β : Type} (z : β) (f : Nat → β → β) :
    ∀ (s : Option Nat) (φ φ' : listPos s → β), (∀ b, φ b = φ' b) → listStep z f s φ = listStep z f s φ'
  | some a, _, _, h => congrArg (f a) (h PUnit.unit)
  | none, _, _, _ => rfl

/-- The recursor of the model at a list. -/
def listRec {β : Type} (z : β) (f : Nat → β → β) (l : List Nat) : β :=
  listC.foldAt (fun _ => β) (fun _ => listStep z f) (fun _ => listStep_resp z f) (listTree l)

/-- The lists of the tests. -/
def listSamples : List (List Nat) := [[], [7], [1, 2, 3], [5, 0, 5, 2], List.range 9, [3, 1, 4, 1, 5, 9, 2, 6]]

#guard listRec 0 (· + ·) [1, 2, 3] = 6
#guard listSamples.all fun l => listRec 0 (· + ·) l = l.sum
#guard listSamples.all fun l => listRec 0 (fun _ n => n + 1) l = l.length
#guard listSamples.all fun l => listRec [] (fun a r => r ++ [a]) l = l.reverse
#guard listSamples.all fun l => listRec [] (fun a r => (a + 1) :: r) l = l.map (· + 1)
#guard listSamples.all fun l => listRec [] (fun a r => if a % 2 = 0 then a :: r else r) l = l.filter (· % 2 = 0)

end ListInstance

/-! ## 3. Vectors: an inductive family with a computed index -/

section VecInstance

/-- Vectors of natural numbers, as a Lean inductive family. -/
inductive Vec : Nat → Type where
  | nil : Vec 0
  | cons {m : Nat} (a : Nat) (v : Vec m) : Vec (m + 1)

/-- The list of a vector. -/
def Vec.toList : {n : Nat} → Vec n → List Nat
  | _, .nil => []
  | _, .cons a v => a :: v.toList

/-- The arguments of a constructor: `none` for `nil`, `some (a, m)` for `cons a` on a vector of length `m`. -/
abbrev VecArg : Type := Option (Nat × Nat)

/-- The index of a constructor: `0` for `nil`, `m + 1` for `cons`. -/
def vecIdx : VecArg → Nat
  | none => 0
  | some (_, m) => m + 1

/-- The arguments, as a type of the model over the index. -/
abbrev vecArgTy : Ty (Idx Nat) := Ty.const _ (SmallSetoid.ofEq VecArg)

/-- The index of the constructor, as a term over the index and the arguments. -/
def vecIdxTm : Tm (ext (Idx Nat) vecArgTy) (Ty.const _ (SmallSetoid.ofEq Nat)) where
  V := fun _ x => vecIdx x.2
  R := fun r => congrArg vecIdx r.snd

/-- The index of the context, as a term over the index and the arguments. -/
def vecVarTm : Tm (ext (Idx Nat) vecArgTy) (Ty.const _ (SmallSetoid.ofEq Nat)) where
  V := fun _ x => x.1.2
  R := fun r => r.fst.snd

/-- The shapes at the index `n`: the arguments `c` of a constructor with an element of the identity type of the model
`Ty.id` of the index of the constructor and `n`. -/
abbrev vecShapeTy : Ty (Idx Nat) := Ty.sigma vecArgTy (Ty.id vecIdxTm vecVarTm)

theorem vecShape_disc {p q : K1.P} {h : K1.le q p} {x : (Idx Nat).V p} {y : (Idx Nat).V q} (r : (Idx Nat).R h x y)
    {a : vecShapeTy.V p x} {a' : vecShapeTy.V q y} (ra : vecShapeTy.R r a a') : HEq a a' := by
  obtain ⟨⟨⟩, n⟩ := x
  obtain ⟨⟨⟩, n'⟩ := y
  obtain ⟨c, ⟨⟨e⟩⟩⟩ := a
  obtain ⟨c', ⟨⟨e'⟩⟩⟩ := a'
  obtain ⟨rc, _⟩ := ra
  cases r.snd
  cases rc
  exact HEq.rfl

/-- The positions: one at `cons`, the tail; none at `nil`. -/
def vecPos : VecArg → Type
  | some _ => PUnit
  | none => PEmpty

/-- The index of the tail: the length `m` in the arguments of `cons`. -/
def vecNx : (c : VecArg) → vecPos c → Nat
  | some (_, m), _ => m
  | none, b => nomatch b

/-- Vectors as a W-type: the index `Nat`, the shapes with the proof of the index equation, the index of the child read
from the arguments. -/
abbrev vecC : Cont where
  I := Nat
  A := vecShapeTy
  disc := vecShape_disc
  P := fun _ s => vecPos s.1
  nx := fun _ s b => vecNx s.1 b

/-- The shape of `nil`, at the index `0`. -/
abbrev vecNilShape : vecC.S 0 := ⟨none, ⟨⟨rfl⟩⟩⟩

/-- The shape of `cons a` on a vector of length `m`, at the index `m + 1`. -/
abbrev vecConsShape (a m : Nat) : vecC.S (m + 1) := ⟨some (a, m), ⟨⟨rfl⟩⟩⟩

/-- The tree of a vector. -/
def vecTree : {n : Nat} → Vec n → vecC.Tree n
  | _, .nil => .sup vecNilShape (fun b => nomatch (b : PEmpty))
  | _, .cons (m := m) a v => .sup (vecConsShape a m) (fun _ => vecTree v)

/-- The index of the child is forced by the shape: at the index `n` the child has the index `n - 1`. -/
theorem vecNx_succ : ∀ (n : Nat) (s : vecC.S n) (b : vecC.P n s), vecC.nx n s b + 1 = n
  | _, ⟨some (_, _), ⟨⟨e⟩⟩⟩, _ => e
  | _, ⟨none, _⟩, b => nomatch (b : PEmpty)

/-- There is no shape of `nil` at a successor index. -/
theorem vecNil_index (n : Nat) (e : (Ty.id vecIdxTm vecVarTm).V () ⟨pt (n + 1), none⟩) : False :=
  Nat.noConfusion e.down.down

/- A tree with a wrong child index cannot be built, and this is a type error by construction. A node at the index `n`
has a shape `⟨c, e⟩` with `e` a proof that the index of `c` is `n`, and its child is a tree at the index `vecNx c b`.
So a `cons` node at the index `2` needs a proof of `m + 1 = 2`, and its child is a tree at the index `m`: a child at
the index `0` is rejected by the type checker, in the proof of the shape or in the type of the child. The two
`fail_if_success` steps are these two errors; the steps without it are the well-typed variants. -/
example : True := by
  have _s : vecC.S 1 := ⟨some (7, 0), ⟨⟨rfl⟩⟩⟩
  fail_if_success (have _s : vecC.S 2 := ⟨some (7, 0), ⟨⟨rfl⟩⟩⟩)
  fail_if_success
    (have _t : vecC.Tree 2 := .sup (vecConsShape 7 1) (fun _ => .sup vecNilShape (fun b => nomatch (b : PEmpty))))
  have _t : vecC.Tree 1 := .sup (vecConsShape 7 0) (fun _ => .sup vecNilShape (fun b => nomatch (b : PEmpty)))
  trivial

/-- The algebra of a value at `nil` and a function at `cons`, into a type that does not depend on the index. -/
def vecStep {β : Type} (z : β) (f : Nat → β → β) : (n : Nat) → (s : vecC.S n) → (vecC.P n s → β) → β
  | _, ⟨some (a, _), _⟩, φ => f a (φ PUnit.unit)
  | _, ⟨none, _⟩, _ => z

theorem vecStep_resp {β : Type} (z : β) (f : Nat → β → β) :
    ∀ (n : Nat) (s : vecC.S n) (φ φ' : vecC.P n s → β), (∀ b, φ b = φ' b) → vecStep z f n s φ = vecStep z f n s φ'
  | _, ⟨some (a, _), _⟩, _, _, h => congrArg (f a) (h PUnit.unit)
  | _, ⟨none, _⟩, _, _, _ => rfl

/-- The recursor of the model at a vector, into a type that does not depend on the index. -/
def vecRec {β : Type} (z : β) (f : Nat → β → β) {n : Nat} (v : Vec n) : β :=
  vecC.foldAt (fun _ => β) (vecStep z f) (vecStep_resp z f) (vecTree v)

/-- The vector of a list. -/
def Vec.ofList : (l : List Nat) → Vec l.length
  | [] => .nil
  | a :: l => .cons a (Vec.ofList l)

#guard listSamples.all fun l => vecRec 0 (fun _ n => n + 1) (Vec.ofList l) = l.length
#guard listSamples.all fun l => vecRec 0 (· + ·) (Vec.ofList l) = l.sum
#guard listSamples.all fun l => vecRec [] (fun a r => r ++ [a]) (Vec.ofList l) = l.reverse
#guard vecRec 0 (· + ·) (Vec.cons 4 (Vec.cons 5 (Vec.cons 6 Vec.nil))) = 15

/-- An algebra into the family `Vec`, which depends on the index: the successor of every entry. The proof in the shape
gives the index of the result. -/
def vecMapStep : (n : Nat) → (s : vecC.S n) → ((b : vecC.P n s) → Vec (vecC.nx n s b)) → Vec n
  | _, ⟨some (a, _), ⟨⟨rfl⟩⟩⟩, φ => .cons (a + 1) (φ PUnit.unit)
  | _, ⟨none, ⟨⟨rfl⟩⟩⟩, _ => .nil

theorem vecMapStep_resp : ∀ (n : Nat) (s : vecC.S n) (φ φ' : (b : vecC.P n s) → Vec (vecC.nx n s b)),
    (∀ b, φ b = φ' b) → vecMapStep n s φ = vecMapStep n s φ'
  | _, ⟨some (a, _), ⟨⟨rfl⟩⟩⟩, _, _, h => congrArg (Vec.cons (a + 1)) (h PUnit.unit)
  | _, ⟨none, ⟨⟨rfl⟩⟩⟩, _, _, _ => rfl

/-- `Tm.fold` into the family `Vec` over the indices. -/
def vecMap {n : Nat} (v : Vec n) : Vec n := vecC.foldAt Vec vecMapStep vecMapStep_resp (vecTree v)

#guard listSamples.all fun l => (vecMap (Vec.ofList l)).toList = l.map (· + 1)

/-- A motive that depends on the index: the lists whose length is the index. -/
def vecQ (p : K1.P) (x : (ext (Idx Nat) vecC.W).V p) (v : List Nat) : Prop := v.length = x.1.2

theorem vecQ_res {p q : K1.P} {h : K1.le q p} {x : (ext (Idx Nat) vecC.W).V p} {y : (ext (Idx Nat) vecC.W).V q}
    (r : (ext (Idx Nat) vecC.W).R h x y) (v : List Nat) (hv : vecQ p x v) : vecQ q y v :=
  Eq.trans hv r.fst.snd

theorem vecToList_step (p : K1.P) (g : (argCtx (idxTy Nat) vecC.A vecC.B vecC.src vecC.W).V p)
    (φ : vecC.P g.1.1.2 g.1.2 → List Nat)
    (hφ : ∀ b, vecQ p ((evalHom (idxTy Nat) vecC.A vecC.B vecC.src).map p ⟨g, b⟩) (φ b)) :
    vecQ p ((supHom (idxTy Nat) vecC.A vecC.B vecC.src).map p g) (vecStep [] List.cons g.1.1.2 g.1.2 φ) := by
  obtain ⟨⟨⟨u, n⟩, ⟨c, ⟨⟨e⟩⟩⟩⟩, k⟩ := g
  cases c with
  | none => exact e
  | some am => exact Eq.trans (congrArg (· + 1) (hφ PUnit.unit)) e

/-- `Tm.elim` at a vector of length `n`: its list, with the proof that the length of the list is `n`. -/
def vecToList {n : Nat} (v : Vec n) : {l : List Nat // vecQ () ⟨pt n, vecC.encW (vecTree v)⟩ l} :=
  vecC.elimAt (List Nat) vecQ vecQ_res (vecStep [] List.cons) (vecStep_resp [] List.cons) vecToList_step (vecTree v)

/-- The property of the motive at the encoding of a vector is the length of the list. -/
theorem vecToList_length {n : Nat} (v : Vec n) : (vecToList v).1.length = n := (vecToList v).2

#guard listSamples.all fun l => (vecToList (Vec.ofList l)).1 = l
#guard (vecToList (Vec.cons 4 (Vec.cons 5 Vec.nil))).1 = [4, 5]

end VecInstance

/-! ## 4. Trees and forests: a mutual pair through the index -/

section MutualInstance

mutual
  /-- Trees: a node on a forest. -/
  inductive RTree : Type where
    | node : RForest → RTree
  /-- Forests: lists of trees. -/
  inductive RForest : Type where
    | nil : RForest
    | cons : RTree → RForest → RForest
end

mutual
  /-- The number of nodes of a tree. -/
  def RTree.size : RTree → Nat
    | .node f => f.size + 1
  /-- The number of nodes of a forest. -/
  def RForest.size : RForest → Nat
    | .nil => 0
    | .cons t f => t.size + f.size
end

/-- The sizes of the trees of a forest. -/
def RForest.sizes : RForest → List Nat
  | .nil => []
  | .cons t f => t.size :: f.sizes

/-- The shapes: at `true`, the member of the trees, one shape `node`; at `false`, the member of the forests, `false` for
`nil` and `true` for `cons`. -/
def tfS : Bool → Type
  | true => Unit
  | false => Bool

/-- The positions: one at `node`, none at `nil`, two at `cons` (`false` for the head, `true` for the tail). -/
def tfP : (i : Bool) → tfS i → Type
  | true, _ => PUnit
  | false, false => PEmpty
  | false, true => Bool

/-- The member of the child: the child of `node` is a forest, the head of `cons` is a tree and its tail is a forest. -/
def tfNx : (i : Bool) → (s : tfS i) → tfP i s → Bool
  | true, _, _ => false
  | false, true, b => !b
  | false, false, b => nomatch b

/-- The mutual pair as one W-type: the index `Bool` selects the member, and `tfNx` gives the member of each child. -/
def tfC : Cont := Cont.ofFam Bool tfS tfP tfNx

/-- The children of a `cons` node. -/
def tfConsChildren (t : tfC.Tree true) (f : tfC.Tree false) : (b : Bool) → tfC.Tree (!b)
  | false => t
  | true => f

mutual
  /-- The tree of the model of a tree. -/
  def rtreeTree : RTree → tfC.Tree true
    | .node f => .sup () (fun _ => rforestTree f)
  /-- The tree of the model of a forest. -/
  def rforestTree : RForest → tfC.Tree false
    | .nil => .sup false (fun b => nomatch (b : PEmpty))
    | .cons t f => .sup true (tfConsChildren (rtreeTree t) (rforestTree f))
end

/-- The algebra of the size. -/
def tfSizeStep : (i : Bool) → (s : tfS i) → (tfP i s → Nat) → Nat
  | true, _, φ => φ PUnit.unit + 1
  | false, false, _ => 0
  | false, true, φ => φ false + φ true

theorem tfSizeStep_resp : ∀ (i : Bool) (s : tfS i) (φ φ' : tfP i s → Nat), (∀ b, φ b = φ' b) →
    tfSizeStep i s φ = tfSizeStep i s φ'
  | true, _, _, _, h => congrArg (· + 1) (h PUnit.unit)
  | false, false, _, _, _ => rfl
  | false, true, _, _, h => (congrArg (· + _) (h false)).trans (congrArg (_ + ·) (h true))

/-- The recursor of the model for the size, at either member. -/
def tfSize {i : Bool} (t : tfC.Tree i) : Nat := tfC.foldAt (fun _ => Nat) tfSizeStep tfSizeStep_resp t

/-- A family that depends on the member: a number at the trees, a list of numbers at the forests. -/
def tfX : Bool → Type
  | true => Nat
  | false => List Nat

/-- The algebra of the size of a tree and of the sizes of the trees of a forest. -/
def tfSizesStep : (i : Bool) → (s : tfS i) → ((b : tfP i s) → tfX (tfNx i s b)) → tfX i
  | true, _, φ => List.sum (φ PUnit.unit) + 1
  | false, false, _ => []
  | false, true, φ => List.cons (φ false) (φ true)

theorem tfSizesStep_resp : ∀ (i : Bool) (s : tfS i) (φ φ' : (b : tfP i s) → tfX (tfNx i s b)), (∀ b, φ b = φ' b) →
    tfSizesStep i s φ = tfSizesStep i s φ'
  | true, _, _, _, h => congrArg (fun l : List Nat => List.sum l + 1) (h PUnit.unit)
  | false, false, _, _, _ => rfl
  | false, true, _, _, h =>
    (congrArg (fun a : Nat => List.cons a _) (h false)).trans (congrArg (List.cons _) (h true))

/-- The recursor of the model into the family `tfX`. -/
def tfSizes {i : Bool} (t : tfC.Tree i) : tfX i := tfC.foldAt tfX tfSizesStep tfSizesStep_resp t

/-- The tree with `n` children that are leaves. -/
def rstar (n : Nat) : RTree := .node (n.repeat (RForest.cons (.node .nil)) .nil)

/-- The path of `n + 1` nodes. -/
def rpath : Nat → RTree
  | 0 => .node .nil
  | n + 1 => .node (.cons (rpath n) .nil)

/-- The complete tree of branching `2` and depth `n`. -/
def rbin : Nat → RTree
  | 0 => .node .nil
  | n + 1 => .node (.cons (rbin n) (.cons (rbin n) .nil))

/-- The trees of the tests. -/
def rtreeSamples : List RTree :=
  [.node .nil, rstar 3, rpath 4, rbin 3, .node (.cons (rstar 2) (.cons (rpath 3) (.cons (rbin 2) .nil)))]

/-- The forests of the tests. -/
def rforestSamples : List RForest :=
  [.nil, .cons (rstar 3) .nil, .cons (rpath 2) (.cons (rbin 2) (.cons (rstar 0) .nil))]

#guard tfSize (rtreeTree (rbin 3)) = 15
#guard rtreeSamples.all fun t => tfSize (rtreeTree t) = t.size
#guard rforestSamples.all fun f => tfSize (rforestTree f) = f.size
/-- The recursor into `tfX` at a tree: a number. -/
def tfTreeSize (t : RTree) : Nat := tfSizes (rtreeTree t)

/-- The recursor into `tfX` at a forest: a list of numbers. -/
def tfForestSizes (f : RForest) : List Nat := tfSizes (rforestTree f)

#guard rtreeSamples.all fun t => tfTreeSize t = t.size
#guard rforestSamples.all fun f => tfForestSizes f = f.sizes

end MutualInstance

/-! ## 5. A type with a function field -/

section FunInstance

/-- Trees with leaves in `Nat` and nodes with a function field on `β`. -/
inductive FT (β : Type) : Type where
  | leaf : Nat → FT β
  | node : (β → FT β) → FT β

/-- The positions: none at a leaf `some n`, the type `β` at the node `none`. -/
def funPos (β : Type) : Option Nat → Type
  | some _ => PEmpty
  | none => β

/-- One index, the shapes `Option Nat` (`some n` for `leaf n`, `none` for `node`), the positions `β` at the node. -/
def funC (β : Type) : Cont := Cont.ofFam Unit (fun _ => Option Nat) (fun _ s => funPos β s) (fun _ _ _ => ())

/-- The tree of the model: the branching of a node is the function field. -/
def funTree {β : Type} : FT β → (funC β).Tree ()
  | .leaf n => .sup (some n) (fun b => nomatch (b : PEmpty))
  | .node f => .sup none (fun b => funTree (f b))

/-- The algebra of a function at the leaves and a function of the recursive values at a node. -/
def funStep {β γ : Type} (lf : Nat → γ) (nd : (β → γ) → γ) : (s : Option Nat) → (funPos β s → γ) → γ
  | some n, _ => lf n
  | none, φ => nd φ

theorem funStep_resp {β γ : Type} (lf : Nat → γ) (nd : (β → γ) → γ)
    (hnd : ∀ φ φ' : β → γ, (∀ b, φ b = φ' b) → nd φ = nd φ') :
    ∀ (s : Option Nat) (φ φ' : funPos β s → γ), (∀ b, φ b = φ' b) → funStep lf nd s φ = funStep lf nd s φ'
  | some _, _, _, _ => rfl
  | none, φ, φ', h => hnd φ φ' h

/-- The recursor of the model at a tree with a function field. The function at a node respects pointwise equality. -/
def funRec {β γ : Type} (lf : Nat → γ) (nd : (β → γ) → γ)
    (hnd : ∀ φ φ' : β → γ, (∀ b, φ b = φ' b) → nd φ = nd φ') (t : FT β) : γ :=
  (funC β).foldAt (fun _ => γ) (fun _ => funStep lf nd) (fun _ => funStep_resp lf nd hnd) (funTree t)

/-- The sum of the leaves of a binary tree. -/
def FT.sum : FT Bool → Nat
  | .leaf n => n
  | .node f => (f false).sum + (f true).sum

/-- The recursor for the sum over `Bool`. -/
def ftSum : FT Bool → Nat :=
  funRec (fun n => n) (fun φ => φ false + φ true)
    (fun _ _ h => (congrArg (· + _) (h false)).trans (congrArg (_ + ·) (h true)))

/-- The complete binary tree of depth `d` whose leaves are numbered from `k`. -/
def ftBin : Nat → Nat → FT Bool
  | 0, k => .leaf k
  | d + 1, k => .node (fun b => ftBin d (2 * k + b.toNat))

/-- A binary tree that is not balanced. -/
def ftComb : Nat → FT Bool
  | 0 => .leaf 1
  | n + 1 => .node (fun b => if b then ftComb n else .leaf (n + 2))

#guard ftSum (.leaf 5) = 5
#guard ftSum (.node fun b => .leaf b.toNat) = 1
#guard (List.range 6).all fun d => ftSum (ftBin d 1) = (ftBin d 1).sum
#guard (List.range 8).all fun n => ftSum (ftComb n) = (ftComb n).sum
#guard ftSum (ftBin 3 1) = 92

/-- The value along the path that takes the child `2` at every node, with the number of nodes on the path. -/
def FT.along : FT Nat → Nat × Nat
  | .leaf n => (n, 0)
  | .node f => ((f 2).along.1, (f 2).along.2 + 1)

/-- The recursor for the value along the path, on infinitely branching trees. -/
def ftAlong : FT Nat → Nat × Nat :=
  funRec (fun n => (n, 0)) (fun φ => ((φ 2).1, (φ 2).2 + 1))
    (fun _ _ h => congrArg (fun x : Nat × Nat => (x.1, x.2 + 1)) (h 2))

/-- The sum of the values at the children `0, …, 3` of every node. -/
def FT.sum4 : FT Nat → Nat
  | .leaf n => n
  | .node f => (f 0).sum4 + (f 1).sum4 + (f 2).sum4 + (f 3).sum4

/-- The recursor for the sum over the first four children, on infinitely branching trees. -/
def ftSum4 : FT Nat → Nat :=
  funRec (fun n => n) (fun φ => φ 0 + φ 1 + φ 2 + φ 3)
    (fun _ _ h => (congrArg (· + _ + _ + _) (h 0)).trans ((congrArg (_ + · + _ + _) (h 1)).trans
      ((congrArg (_ + _ + · + _) (h 2)).trans (congrArg (_ + _ + _ + ·) (h 3)))))

/-- An infinitely branching tree of depth `d`: the child `n` of a node at the depth `d + 1` with the label `k` has the
label `k * (n + 1) + d`. -/
def ftFan : Nat → Nat → FT Nat
  | 0, k => .leaf k
  | d + 1, k => .node (fun n => ftFan d (k * (n + 1) + d))

/-- An infinitely branching tree whose depth depends on the child. -/
def ftMixed : FT Nat := .node (fun n => ftFan (n % 3) (n + 1))

#guard ftAlong (.leaf 7) = (7, 0)
#guard ftAlong (.node fun n => .leaf (10 * n)) = (20, 1)
#guard (List.range 5).all fun d => ftAlong (ftFan d 1) = (ftFan d 1).along
#guard ftAlong ftMixed = ftMixed.along
#guard (List.range 5).all fun d => ftSum4 (ftFan d 1) = (ftFan d 1).sum4
#guard ftSum4 ftMixed = ftMixed.sum4

end FunInstance

end Sheaf.WInstances
