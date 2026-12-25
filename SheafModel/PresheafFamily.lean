/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.PresheafCore
import SheafModel.FullModel

/-!
# Codes with a family, as a context of presheaves

The relations of `SheafModel.FullModel` along an arrow of stages, in the presheaf model, are the relations of the
presheaves of codes:

* `codeAlong_iff`: `CodeAlong` is `CodePresheaf.Rel`;
* `related_iff`, `elAlong_iff`: `Related` and `ElAlong` are the heterogeneous relation of the codes.

A code with a Kripke family over it, at a stage, is an element of a context `famCtx` of presheaves; the code is a term
`famDom` of the universe over this context and the family is a term `famCod` of the universe over its extension. A
construction of the universe of presheaves, applied to these two terms, gives an operation on codes with families that
respects the relations along the arrows of stages.
-/

set_option autoImplicit false

universe u v

namespace SheafModel

open Sheaf Sheaf.Code
open Sheaf.Setoid (CodedSetoid CodedSetoid.carrier CodedSetoid.code)

/-! ## The context of the codes with a family, over any Kripke core -/

section Generic

variable {K : BasePreorder.{v}} (C : KripkeCore.{v, v} K)

/-- **The context of the codes of level `ℓ` with a Kripke family of level `ℓ'`.** -/
def famCtx (ℓ ℓ' : Nat) : Ctx K where
  V := fun p => (A : (C.S p).U ℓ) × KripkeFamily C A ℓ'
  R := fun h X Y => CodeAlong C h X.1 Y.1 ∧ FamilyAlong C h X.2 Y.2
  R_refl := fun _ X => ⟨C.resU_refl X.1, fun _ _ _ r => X.2.resp_related _ _ r⟩
  R_symm := fun {p X Y} H =>
    ⟨(C.S p).codeEq_equiv ℓ |>.trans (C.resU_refl Y.1)
        ((C.S p).codeEq_equiv ℓ |>.symm
          ((C.S p).codeEq_equiv ℓ |>.trans ((C.S p).codeEq_equiv ℓ |>.symm (C.resU_refl X.1)) H.1)),
      fun {s} h' y y₁ r => (C.S s).codeEq_equiv ℓ' |>.symm (H.2 h' y₁ y (Related.symm r))⟩
  R_trans := fun {p q s h h' X Y Z} H₁ H₂ =>
    ⟨(C.S s).codeEq_equiv ℓ |>.trans ((C.S s).codeEq_equiv ℓ |>.symm (C.resU_trans h h' X.1))
        ((C.S s).codeEq_equiv ℓ |>.trans (C.resU_congr h' H₁.1) H₂.1),
      fun {t} h'' y z r => by
        have e : (C.S t).CodeEq (C.resU (K.trans h'' h') Y.1) (C.resU h'' Z.1) :=
          (C.S t).codeEq_equiv ℓ |>.trans ((C.S t).codeEq_equiv ℓ |>.symm (C.resU_trans h' h'' Y.1))
            (C.resU_congr h'' H₂.1)
        have e' := (C.S t).codeEq_equiv ℓ |>.symm e
        exact (C.S t).codeEq_equiv ℓ' |>.trans
          (H₁.2 (K.trans h'' h') y ((C.S t).cast e' z) (Related.trans r (Related.cast e' z)))
          (H₂.2 h'' ((C.S t).cast e' z) z (Related.symm (Related.cast e' z)))⟩
  res := fun h X => ⟨C.resU h X.1, X.2.res h⟩
  res_R := fun {_ q} h X =>
    ⟨(C.S q).codeEq_refl _, fun _ _ _ r => X.2.resp_related _ _ (Related.trans r (Related.cast _ _))⟩
  R_func := fun {p q h X Y Y'} H H' =>
    ⟨(C.S q).codeEq_equiv ℓ |>.trans (C.resU_refl Y.1)
        ((C.S q).codeEq_equiv ℓ |>.trans ((C.S q).codeEq_equiv ℓ |>.symm H.1) H'.1),
      fun {s} h' y y₁ r => by
        have e : (C.S s).CodeEq (C.resU (K.trans h' h) X.1) (C.resU h' Y.1) :=
          (C.S s).codeEq_equiv ℓ |>.trans ((C.S s).codeEq_equiv ℓ |>.symm (C.resU_trans h h' X.1))
            (C.resU_congr h' H.1)
        have e' := (C.S s).codeEq_equiv ℓ |>.symm e
        exact (C.S s).codeEq_equiv ℓ' |>.trans
          ((C.S s).codeEq_equiv ℓ' |>.symm
            (H.2 h' ((C.S s).cast e' y) y (Related.symm (Related.cast e' y))))
          (H'.2 h' ((C.S s).cast e' y) y₁ (Related.trans (Related.symm (Related.cast e' y)) r))⟩

/-- The value of a family at an element is natural along an arrow of stages. -/
theorem FamilyAlong.at {p q : K.P} {h : K.le q p} {ℓ ℓ' : Nat} {A : (C.S p).U ℓ} {A₁ : (C.S q).U ℓ}
    {B : KripkeFamily C A ℓ'} {B₁ : KripkeFamily C A₁ ℓ'} (H : FamilyAlong C h B B₁) {x : (C.S p).El A}
    {x₁ : (C.S q).El A₁} (r : ElAlong C h x x₁) : CodeAlong C h (B.at x) (B₁.at x₁) :=
  (C.S q).codeEq_equiv ℓ' |>.trans (B.nat (K.refl p) h (atR C x))
    (H (K.refl q) (resR C (K.refl p) h (atR C x)) (atR C x₁)
      (Related.trans (Related.symm (Related.cast _ _))
        (Related.trans (C.resEl_related h (Related.symm (Related.cast _ x)))
          (Related.trans r (Related.cast _ x₁)))))

end Generic

/-! ## The relations of the presheaf model -/

namespace PresheafModel

variable {K : BasePreorder.{u + 1}}

/-- The relation of two codes along an arrow of stages is the relation of their presheaves of codes. -/
theorem codeAlong_iff {p q : K.P} (h : K.le q p) {ℓ : Nat} (A : PU K p ℓ) (A₁ : PU K q ℓ) :
    CodeAlong (presheafCore K) h A A₁ ↔ CodePresheaf.Rel h (up A) (up A₁) := by
  cases ℓ <;> exact Iff.rfl

/-- Two elements of two codes at a stage are related: the codes are equal and the heterogeneous relation holds. -/
theorem related_iff {p : K.P} {ℓ : Nat} {A B : PU K p ℓ} (x : El₁ (up A)) (y : El₁ (up B)) :
    Related (stage K p) (A := A) (B := B) x y ↔
      CodePresheaf.Rel (K.refl p) (up A) (up B) ∧
        CodeRel ((up A).c p (K.refl p)) ((up B).c p (K.refl p)) x.down.1 y.down.1 :=
  ⟨fun r => r.elim fun c r => ⟨c, (rel_of_cast₁ c (x := x) (y := y)).mp r⟩,
    fun r => ⟨r.1, (rel_of_cast₁ r.1 (x := x) (y := y)).mpr r.2⟩⟩

/-- The relation of two elements along an arrow of stages. -/
theorem elAlong_iff {p q : K.P} (h : K.le q p) {ℓ : Nat} {A : PU K p ℓ} {A₁ : PU K q ℓ} (x : El₁ (up A))
    (x₁ : El₁ (up A₁)) :
    ElAlong (presheafCore K) h (A := A) (A₁ := A₁) x x₁ ↔
      CodePresheaf.Rel h (up A) (up A₁) ∧
        CodeRel ((up A).c q h) ((up A₁).c q (K.refl q)) ((up A).ρ p q (K.refl p) h x.down.1) x₁.down.1 := by
  cases ℓ <;> exact related_iff _ _

/-- The code of a code with a family, as a term of the universe. -/
def famDom (K : BasePreorder.{u + 1}) (ℓ ℓ' : Nat) :
    Tm (famCtx (presheafCore K) ℓ ℓ') (Ty.U (famCtx (presheafCore K) ℓ ℓ')) where
  V := fun _ X => up X.1
  R := fun {_ _ h _ _} r => (codeAlong_iff h _ _).mp r.1

/-- The family of a code with a family, as a term of the universe over the elements of the code. -/
noncomputable def famCod (K : BasePreorder.{u + 1}) (ℓ ℓ' : Nat) :
    Tm (ext (famCtx (presheafCore K) ℓ ℓ') (ElCode (famDom K ℓ ℓ')))
      (Ty.U (ext (famCtx (presheafCore K) ℓ ℓ') (ElCode (famDom K ℓ ℓ')))) where
  V := fun _ X => up (X.1.2.at (C := presheafCore K) X.2)
  R := fun {_ _ h X Y} r => (codeAlong_iff h _ _).mp
    (FamilyAlong.at (presheafCore K) r.1.2 ((elAlong_iff h X.2 Y.2).mpr ⟨(codeAlong_iff h _ _).mp r.1.1, r.2⟩))

end PresheafModel

end SheafModel
