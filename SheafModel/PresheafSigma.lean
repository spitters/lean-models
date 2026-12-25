/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.PresheafFamily
import Sheaf.PresheafUniverseSigma
import Sheaf.PresheafUniversePi

/-!
# Dependent sums in the presheaf model

The presheaf model has dependent sums from every two levels, in the positive level `max 1 (max ℓ ℓ')`: the structure
`FullSig` of `SheafModel.FullModel` for the core `presheafCore K`.

A code `A` with a Kripke family `B` at a stage is an element of the context `famCtx`; the code of the sum is the value
of `Tm.codeSigma (famDom K ℓ ℓ') (famCod K ℓ ℓ')` there (`sigCode`). The pairing and the projections are the two maps
of the isomorphism `ElCode.codeSigmaIso` between the decoding of this code and the dependent sum of the decodings.
The clauses along an arrow of stages are the naturality of the code and of the two maps, and the computation rules
and `η` are the two laws of the isomorphism.

* `presheafSigK K : FullSig (presheafCore K)`, for every preorder `K`;
* `presheafSig K₀ : FullSig (presheafCore (BasePreorder.lift K₀))`.
-/

set_option autoImplicit false

universe u

namespace SheafModel

open Sheaf Sheaf.Code
open Sheaf.Setoid (CodedSetoid CodedSetoid.carrier CodedSetoid.code)

namespace PresheafModel

variable {K : BasePreorder.{u + 1}}

/-! ## The code -/

/-- `1 ≤ max 1 m`, by cases on `m`. -/
theorem one_le_max_one : ∀ m : Nat, 1 ≤ max 1 m
  | 0 => Nat.le_refl 1
  | m + 1 => Nat.succ_le_succ (Nat.zero_le m)

/-- The level of a dependent sum is not `0`. -/
theorem sigLevel_pos {ℓ ℓ' : Nat} (e : 0 = max 1 (max ℓ ℓ')) : False :=
  Nat.not_succ_le_zero 0 (Eq.subst (motive := fun n => 1 ≤ n) e.symm (one_le_max_one (max ℓ ℓ')))

/-- A code with a family, as an element of the context of the codes with a family. -/
abbrev famPt {p : K.P} {ℓ ℓ' : Nat} (A : PU K p ℓ) (B : KripkeFamily (presheafCore K) A ℓ') :
    (famCtx (presheafCore K) ℓ ℓ').V p :=
  ⟨A, B⟩

/-- The edge of the context of the codes with a family, from the relations of the code and of the family. -/
theorem famEdge {p q : K.P} (h : K.le q p) {ℓ ℓ' : Nat} {A : PU K p ℓ} {A₁ : PU K q ℓ}
    {B : KripkeFamily (presheafCore K) A ℓ'} {B₁ : KripkeFamily (presheafCore K) A₁ ℓ'}
    (hA : CodeAlong (presheafCore K) h A A₁) (hB : FamilyAlong (presheafCore K) h B B₁) :
    (famCtx (presheafCore K) ℓ ℓ').R h (famPt A B) (famPt A₁ B₁) :=
  ⟨hA, hB⟩

/-- The presheaf of codes of the dependent sum of a code and a family. -/
noncomputable abbrev sigPresheaf {p : K.P} {ℓ ℓ' : Nat} (A : PU K p ℓ) (B : KripkeFamily (presheafCore K) A ℓ') :
    CodePresheaf K p :=
  (Tm.codeSigma (famDom K ℓ ℓ') (famCod K ℓ ℓ')).V p (famPt A B)

/-- **The code of the dependent sum**, of the level `max 1 (max ℓ ℓ')`. -/
noncomputable def sigCode {p : K.P} {ℓ ℓ' : Nat} : {ℓ'' : Nat} → ℓ'' = max 1 (max ℓ ℓ') → (A : PU K p ℓ) →
    KripkeFamily (presheafCore K) A ℓ' → PU K p ℓ''
  | 0, e, _, _ => (sigLevel_pos e).elim
  | _ + 1, _, A, B => sigPresheaf A B

/-- The dependent sum of the decodings, at a code with a family: the pairs of an element of the code and an element
of the value of the family. -/
abbrev SigPair {p : K.P} {ℓ ℓ' : Nat} (A : PU K p ℓ) (B : KripkeFamily (presheafCore K) A ℓ') : Type (u + 1) :=
  (Ty.sigma (ElCode (famDom K ℓ ℓ')) (ElCode (famCod K ℓ ℓ'))).V p (famPt A B)

/-- The pair of an element of the sum. -/
noncomputable def sigTo {p : K.P} {ℓ ℓ' : Nat} : {ℓ'' : Nat} → (e : ℓ'' = max 1 (max ℓ ℓ')) → {A : PU K p ℓ} →
    {B : KripkeFamily (presheafCore K) A ℓ'} → El₁ (PresheafModel.up (sigCode e A B)) → SigPair A B
  | 0, e, _, _, _ => (sigLevel_pos e).elim
  | _ + 1, _, A, B, x => (ElCode.codeSigmaIso (famDom K ℓ ℓ') (famCod K ℓ ℓ')).to p (famPt A B) x

/-- The element of the sum of a pair. -/
noncomputable def sigInv {p : K.P} {ℓ ℓ' : Nat} : {ℓ'' : Nat} → (e : ℓ'' = max 1 (max ℓ ℓ')) → {A : PU K p ℓ} →
    {B : KripkeFamily (presheafCore K) A ℓ'} → SigPair A B → El₁ (PresheafModel.up (sigCode e A B))
  | 0, e, _, _, _ => (sigLevel_pos e).elim
  | _ + 1, _, A, B, P => (ElCode.codeSigmaIso (famDom K ℓ ℓ') (famCod K ℓ ℓ')).inv p (famPt A B) P

/-! ## Naturality and the laws -/

/-- The code of the sum is natural. -/
theorem sigCode_along {p q : K.P} (h : K.le q p) {ℓ ℓ' ℓ'' : Nat} (e : ℓ'' = max 1 (max ℓ ℓ')) {A : PU K p ℓ}
    {A₁ : PU K q ℓ} {B : KripkeFamily (presheafCore K) A ℓ'} {B₁ : KripkeFamily (presheafCore K) A₁ ℓ'}
    (hA : CodeAlong (presheafCore K) h A A₁) (hB : FamilyAlong (presheafCore K) h B B₁) :
    CodeAlong (presheafCore K) h (sigCode e A B) (sigCode e A₁ B₁) := by
  cases ℓ'' with
  | zero => exact (sigLevel_pos e).elim
  | succ n => exact (Tm.codeSigma (famDom K ℓ ℓ') (famCod K ℓ ℓ')).R (famEdge h hA hB)

/-- The relation of two pairs along an arrow of stages gives the relation of the elements of the sums. -/
theorem sigInv_along {p q : K.P} (h : K.le q p) {ℓ ℓ' ℓ'' : Nat} (e : ℓ'' = max 1 (max ℓ ℓ')) {A : PU K p ℓ}
    {A₁ : PU K q ℓ} {B : KripkeFamily (presheafCore K) A ℓ'} {B₁ : KripkeFamily (presheafCore K) A₁ ℓ'}
    (hA : CodeAlong (presheafCore K) h A A₁) (hB : FamilyAlong (presheafCore K) h B B₁) (P : SigPair A B)
    (P₁ : SigPair A₁ B₁)
    (H : (Ty.sigma (ElCode (famDom K ℓ ℓ')) (ElCode (famCod K ℓ ℓ'))).R (famEdge h hA hB) P P₁) :
    ElAlong (presheafCore K) h (sigInv e P) (sigInv e P₁) := by
  cases ℓ'' with
  | zero => exact (sigLevel_pos e).elim
  | succ n =>
    exact (elAlong_iff h (A := sigCode e A B) (A₁ := sigCode e A₁ B₁) _ _).mpr
      ⟨(Tm.codeSigma (famDom K ℓ ℓ') (famCod K ℓ ℓ')).R (famEdge h hA hB),
        (ElCode.codeSigmaIso (famDom K ℓ ℓ') (famCod K ℓ ℓ')).inv_R (famEdge h hA hB) H⟩

/-- The relation of two elements of the sums along an arrow of stages gives the relation of their pairs. -/
theorem sigTo_along {p q : K.P} (h : K.le q p) {ℓ ℓ' ℓ'' : Nat} (e : ℓ'' = max 1 (max ℓ ℓ')) {A : PU K p ℓ}
    {A₁ : PU K q ℓ} {B : KripkeFamily (presheafCore K) A ℓ'} {B₁ : KripkeFamily (presheafCore K) A₁ ℓ'}
    (hA : CodeAlong (presheafCore K) h A A₁) (hB : FamilyAlong (presheafCore K) h B B₁)
    (x : El₁ (PresheafModel.up (sigCode e A B))) (x₁ : El₁ (PresheafModel.up (sigCode e A₁ B₁)))
    (H : ElAlong (presheafCore K) h (A := sigCode e A B) (A₁ := sigCode e A₁ B₁) x x₁) :
    (Ty.sigma (ElCode (famDom K ℓ ℓ')) (ElCode (famCod K ℓ ℓ'))).R (famEdge h hA hB) (sigTo e x) (sigTo e x₁) := by
  cases ℓ'' with
  | zero => exact (sigLevel_pos e).elim
  | succ n =>
    exact (ElCode.codeSigmaIso (famDom K ℓ ℓ') (famCod K ℓ ℓ')).to_R (famEdge h hA hB)
      ((elAlong_iff h (A := sigCode e A B) (A₁ := sigCode e A₁ B₁) x x₁).mp H).2

/-- The pair of the element of a pair is the pair, up to the relation of the sum of the decodings. -/
theorem sigTo_inv {p : K.P} {ℓ ℓ' ℓ'' : Nat} (e : ℓ'' = max 1 (max ℓ ℓ')) {A : PU K p ℓ}
    {B : KripkeFamily (presheafCore K) A ℓ'} (P : SigPair A B) :
    (Ty.sigma (ElCode (famDom K ℓ ℓ')) (ElCode (famCod K ℓ ℓ'))).R
      ((famCtx (presheafCore K) ℓ ℓ').R_refl p (famPt A B)) (sigTo e (sigInv e P)) P := by
  cases ℓ'' with
  | zero => exact (sigLevel_pos e).elim
  | succ n => exact (ElCode.codeSigmaIso (famDom K ℓ ℓ') (famCod K ℓ ℓ')).to_inv p (famPt A B) P

/-- The element of the pair of an element of the sum is the element, up to the relation. -/
theorem sigInv_to {p : K.P} {ℓ ℓ' ℓ'' : Nat} (e : ℓ'' = max 1 (max ℓ ℓ')) {A : PU K p ℓ}
    {B : KripkeFamily (presheafCore K) A ℓ'} (x : El₁ (PresheafModel.up (sigCode e A B))) :
    Eqv₁ (PresheafModel.up (sigCode e A B)) (sigInv e (sigTo e x)) x := by
  cases ℓ'' with
  | zero => exact (sigLevel_pos e).elim
  | succ n =>
    exact ElCode.rel_of_R (Tm.codeSigma (famDom K ℓ ℓ') (famCod K ℓ ℓ'))
      ((famCtx (presheafCore K) ℓ ℓ').R_refl p (famPt A B))
      ((ElCode.codeSigmaIso (famDom K ℓ ℓ') (famCod K ℓ ℓ')).inv_to p (famPt A B) x)

end PresheafModel

open PresheafModel

/-! ## The structure -/

/-- **Dependent sums of the presheaf model** over any preorder: the code of the sum of a code and a Kripke family,
with the pairing, the two projections, their naturality, the two computation rules and `η`. -/
noncomputable def presheafSigK (K : BasePreorder.{u + 1}) : FullSig (presheafCore K) where
  sig := fun {_ _ _ _} e A B => sigCode e A B
  pair := fun {_ _ _ _} e {_ _} a b => sigInv e ⟨a, b⟩
  fst := fun {_ _ _ _} e {_ _} x => (sigTo e x).1
  snd := fun {_ _ _ _} e {_ _} x => (sigTo e x).2
  sig_along := fun {_ _} h {_ _ _} e {_ _ _ _} hA hB => sigCode_along h e hA hB
  pair_along := fun {_ _} h {_ _ _} e {_ _ B B₁} hA hB a b a₁ b₁ ra rb =>
    sigInv_along h e hA hB ⟨a, b⟩ ⟨a₁, b₁⟩
      ⟨((elAlong_iff h a a₁).mp ra).2,
        ((elAlong_iff h (A := B.at (C := presheafCore K) a) (A₁ := B₁.at (C := presheafCore K) a₁) b b₁).mp rb).2⟩
  fst_along := fun {_ _} h {_ _ _} e {A A₁ _ _} hA hB x x₁ r =>
    (elAlong_iff h _ _).mpr ⟨(codeAlong_iff h A A₁).mp hA, (sigTo_along h e hA hB x x₁ r).fst⟩
  snd_along := fun {_ _} h {ℓ ℓ' _} e {_ _ B B₁} hA hB x x₁ r =>
    (elAlong_iff h (A := B.at (C := presheafCore K) (sigTo e x).1)
        (A₁ := B₁.at (C := presheafCore K) (sigTo e x₁).1) _ _).mpr
      ⟨(famCod K ℓ ℓ').R (edge (A := ElCode (famDom K ℓ ℓ')) (famEdge h hA hB) (sigTo_along h e hA hB x x₁ r).fst),
        (sigTo_along h e hA hB x x₁ r).snd⟩
  fst_pair := fun {p ℓ ℓ' _} e {A B} a b =>
    ElCode.rel_of_R (famDom K ℓ ℓ') ((famCtx (presheafCore K) ℓ ℓ').R_refl p (famPt A B))
      (sigTo_inv e (A := A) (B := B) ⟨a, b⟩).fst
  snd_pair := fun {p ℓ ℓ' _} e {A B} a b =>
    (related_iff (A := B.at (C := presheafCore K) (sigTo e (sigInv e (A := A) (B := B) ⟨a, b⟩)).1)
        (B := B.at (C := presheafCore K) a) _ _).mpr
      ⟨(famCod K ℓ ℓ').R (edge (A := ElCode (famDom K ℓ ℓ'))
          ((famCtx (presheafCore K) ℓ ℓ').R_refl p (famPt A B)) (sigTo_inv e (A := A) (B := B) ⟨a, b⟩).fst),
        ElCode.rel_of_R (famCod K ℓ ℓ')
          (edge (A := ElCode (famDom K ℓ ℓ')) ((famCtx (presheafCore K) ℓ ℓ').R_refl p (famPt A B))
            (sigTo_inv e (A := A) (B := B) ⟨a, b⟩).fst)
          (sigTo_inv e (A := A) (B := B) ⟨a, b⟩).snd⟩
  pair_eta := fun {_ _ _ _} e {_ _} x => sigInv_to e x

/-- **Dependent sums of the presheaf model** over a small preorder. -/
noncomputable def presheafSig (K₀ : BasePreorder.{u}) : FullSig (presheafCore (BasePreorder.lift K₀)) :=
  presheafSigK (BasePreorder.lift K₀)

end SheafModel
