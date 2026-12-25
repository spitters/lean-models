/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.PresheafFamily

/-!
# The natural numbers of the presheaf model

The natural numbers of the presheaf model over a preorder are the constant presheaf of codes at the code of the setoid
of the natural numbers with equality (`natP`). Its elements at every stage, and the elements of each of its
restrictions, are the natural numbers (`val`, `ofNat`), and two of them are related exactly when they have the same
value (`natRelated_iff`).

The recursor `natRec` is defined at a later stage by recursion on the value (`recAux`): the value at zero is the
restriction of the given element, and the value at a successor is the step. It commutes with restriction
(`recAux_res`) and respects the relations along an arrow of stages (`recAux_along`), by induction on the value.

`presheafNat` is the resulting structure `FullNat` over `presheafCore K`. Related numerals have equal values, so the
structure exists for every proposition `Goal`.
-/

set_option autoImplicit false

universe u

namespace SheafModel

open Sheaf Sheaf.Code
open Sheaf.Setoid (SmallSetoid CodedSetoid CodedSetoid.carrier CodedSetoid.code)

namespace PresheafModel

variable {K : BasePreorder.{u + 1}}

/-! ## The code of the natural numbers -/

/-- The code of the natural numbers: the setoid of the natural numbers with equality. -/
def natCode : CodedSetoid.{u} :=
  ⟨ULift.{u} Nat, Code.embed (SmallSetoid.ofEq (ULift.{u} Nat)), rfl⟩

/-- The relation of the code of the natural numbers is equality. -/
theorem natRel_iff (x y : ULift.{u} Nat) : CodeRel natCode.{u} natCode.{u} x y ↔ x = y :=
  ⟨fun r => r.elim fun _ e => e, fun e => ⟨rfl, e⟩⟩

/-- **The presheaf of codes of the natural numbers**: constant, with the identity as restriction. -/
def natP (p : K.P) : CodePresheaf K p where
  c := fun _ _ => natCode
  ρ := fun _ _ _ _ x => x
  ρ_rel := fun _ _ _ _ {_ _} r => r
  ρ_refl := fun _ _ {_} r => r
  ρ_trans := fun _ _ _ _ _ _ {_} r => r

/-- The code of the natural numbers at a stage, in level `1`. -/
def natC (p : K.P) : ((presheafCore K).S p).U 1 := natP p

/-- The elements of the natural numbers at a stage. The elements of a restriction of `natC` to this stage are the
same, by unfolding. -/
abbrev NatEl (K : BasePreorder.{u + 1}) (s : K.P) : Type (u + 1) := El₁ (natP s)

/-- The value of an element of the natural numbers. -/
def val {s : K.P} (x : NatEl K s) : Nat := x.down.1.down

/-- The element of the natural numbers with a given value. -/
def ofNat (s : K.P) (k : Nat) : NatEl K s := ⟨⟨⟨k⟩, (natRel_iff _ _).mpr rfl⟩⟩

/-- Two elements of the natural numbers are related exactly when they have the same value. -/
theorem natRelated_iff {s : K.P} (x y : NatEl K s) :
    Related (stage K s) (A := natC s) (B := natC s) x y ↔ val x = val y :=
  ⟨fun r => congrArg ULift.down ((natRel_iff _ _).mp ((related_iff (K := K) (p := s) (ℓ := 1) (A := natP s) (B := natP s) x y).mp r).2),
    fun e => (related_iff (K := K) (p := s) (ℓ := 1) (A := natP s) (B := natP s) x y).mpr
      ⟨CodePresheaf.Rel_refl _, (natRel_iff _ _).mpr (congrArg ULift.up e)⟩⟩

/-- An element of the natural numbers is related to itself seen in the restriction along the identity. -/
theorem atR_related {p : K.P} (x : NatEl K p) :
    Related (stage K p) (A := natC p) (B := (presheafCore K).resU (K.refl p) (natC p)) x
      (atR (presheafCore K) (A := natC p) x) :=
  Related.cast _ _

/-- The relation of two elements of the natural numbers gives the equality of their values. -/
theorem natEqv_val {s : K.P} {x y : NatEl K s} (r : (stage K s).Eqv (natC s) x y) : val x = val y :=
  congrArg ULift.down ((natRel_iff _ _).mp r)

/-! ## The recursor -/

section Rec

variable {p : K.P} {ℓ' : Nat} (M : KripkeFamily (presheafCore K) (natC p) ℓ')

/-- The successor: one more than the value, at every later stage. -/
noncomputable def succN (p : K.P) :
    KripkeFunction (presheafCore K) (natC p) (constFamily (presheafCore K) (natC p) (natC p)) where
  f := fun {q} _ y => ofNat q (val (s := q) y + 1)
  resp := fun {q} _ {_ _} r =>
    Related.hEqv ((natRelated_iff (s := q) _ _).mpr (congrArg (· + 1) (natEqv_val (s := q) r))) _
  nat := fun {_ s} h h' y =>
    Related.hEqv ((natRelated_iff (s := s) _ _).mpr (congrArg (· + 1)
      ((natRelated_iff (s := s) _ _).mp (Related.cast ((presheafCore K).resU_trans h h' (natC p))
        ((presheafCore K).resEl h' y))))) _

/-- The restriction of zero is zero, up to the cast of the restricted codes. -/
theorem zero_related {q : K.P} (h : K.le q p) :
    Related (stage K q) (A := (presheafCore K).resU (K.trans h (K.refl p)) (natC p))
      (B := (presheafCore K).resU h (natC p))
      ((stage K q).cast ((presheafCore K).resU_trans (K.refl p) h (natC p))
        ((presheafCore K).resEl h (atR (presheafCore K) (ofNat p 0)))) (ofNat q 0) :=
  Related.trans (Related.symm (Related.cast _ _))
    (Related.trans ((presheafCore K).resEl_related h (Related.symm (Related.cast _ _)))
      ((natRelated_iff (s := q) _ _).mpr rfl))

/-- The code of the restriction of the value at zero is the value of the family at zero. -/
theorem zero_codeEq {q : K.P} (h : K.le q p) :
    (stage K q).CodeEq ((presheafCore K).resU h (M.at (ofNat p 0))) (M.fam h (ofNat q 0)) :=
  (stage K q).codeEq_equiv ℓ' |>.trans (M.nat (K.refl p) h (atR (presheafCore K) (ofNat p 0)))
    (M.resp_related _ _ (zero_related h))

variable (z : (stage K p).El (M.at (ofNat p 0))) (t : StepSection (presheafCore K) M (succN p))

/-- The recursor at a later stage, by recursion on the value. -/
noncomputable def recAux {q : K.P} (h : K.le q p) : (k : Nat) → (stage K q).El (M.fam h (ofNat q k))
  | 0 => (stage K q).cast (zero_codeEq M h) ((presheafCore K).resEl h z)
  | k + 1 => t.f h (ofNat q k) (recAux h k)

/-- The recursor at equal values. -/
theorem recAux_congr {q : K.P} (h : K.le q p) {k k' : Nat} (e : k = k') :
    Related (stage K q) (recAux M z t h k) (recAux M z t h k') := by
  cases e
  exact Related.refl _

/-- The recursor commutes with restriction. -/
theorem recAux_res {q s : K.P} (h : K.le q p) (h' : K.le s q) : ∀ k : Nat,
    Related (stage K s) ((presheafCore K).resEl h' (recAux M z t h k)) (recAux M z t (K.trans h' h) k)
  | 0 =>
    Related.trans ((presheafCore K).resEl_related h' (Related.symm (Related.cast _ _)))
      (Related.trans ((presheafCore K).resEl_trans_related h h' z) (Related.cast _ _))
  | k + 1 =>
    t.coh h h' (ofNat q k) (recAux M z t h k) (ofNat s k) (recAux M z t (K.trans h' h) k)
      ((natRelated_iff (s := s) _ _).mpr rfl) (recAux_res h h' k)

/-- **The recursor of the natural numbers.** -/
noncomputable def natRecN : KripkeFunction (presheafCore K) (natC p) M where
  f := fun {q} h y => recAux M z t h (val (s := q) y)
  resp := fun {q} h {_ _} r => Related.hEqv (recAux_congr M z t h (natEqv_val (s := q) r)) _
  nat := fun {q s} h h' y =>
    Related.hEqv (Related.trans (recAux_res M z t h h' (val (s := q) y))
      (recAux_congr M z t (K.trans h' h) ((natRelated_iff (s := s) _ _).mp
        (Related.cast ((presheafCore K).resU_trans h h' (natC p)) ((presheafCore K).resEl h' y))))) _

end Rec

/-- The recursors over two families related along an arrow of stages are related at every value. -/
theorem recAux_along {p q : K.P} (h : K.le q p) {ℓ' : Nat} {M : KripkeFamily (presheafCore K) (natC p) ℓ'}
    {M₁ : KripkeFamily (presheafCore K) (natC q) ℓ'} {z : (stage K p).El (M.at (ofNat p 0))}
    {z₁ : (stage K q).El (M₁.at (ofNat q 0))} {t : StepSection (presheafCore K) M (succN p)}
    {t₁ : StepSection (presheafCore K) M₁ (succN q)} (hz : ElAlong (presheafCore K) h z z₁)
    (ht : StepAlong (presheafCore K) h t t₁) {s : K.P} (h' : K.le s q) : ∀ k : Nat,
    Related (stage K s) (recAux M z t (K.trans h' h) k) (recAux M₁ z₁ t₁ h' k)
  | 0 =>
    Related.trans (Related.symm (Related.cast _ _))
      (Related.trans (Related.symm ((presheafCore K).resEl_trans_related h h' z))
        (Related.trans ((presheafCore K).resEl_related h' hz) (Related.cast _ _)))
  | k + 1 =>
    ht h' (ofNat s k) (recAux M z t (K.trans h' h) k) (ofNat s k) (recAux M₁ z₁ t₁ h' k)
      ((natRelated_iff (s := s) _ _).mpr rfl) (recAux_along h hz ht h' k)

end PresheafModel

open PresheafModel

/-- **The natural numbers of the presheaf model**: the constant presheaf of codes of the natural numbers, with zero,
successor, the numerals and the recursor into every level. Related numerals have equal values. -/
noncomputable def presheafNat (Goal : Prop) (K : BasePreorder.{u + 1}) : FullNat Goal (presheafCore K) where
  natC := natC
  zero := fun p => ofNat p 0
  succ := succN
  nat_along := fun {_ q} _ => CodePresheaf.Rel_refl (natP q)
  zero_along := fun {_ q} _ => (natRelated_iff (s := q) _ _).mpr rfl
  succ_along := fun {_ _} _ {s} _ _ _ r =>
    (natRelated_iff (s := s) _ _).mpr (congrArg (· + 1) ((natRelated_iff (s := s) _ _).mp r))
  natRec := fun M z t => natRecN M z t
  natRec_zero := fun {_ _} M _ _ {_} h => Related.symm (Related.cast (zero_codeEq M h) _)
  natRec_succ := fun {_ _} _ _ _ {q} _ _ => (stage K q).eqv_refl _ _
  natRec_along := fun {_ _} h {_ _ M₁ _ z₁ _ t₁} _ hz ht {s} h' y _ r =>
    Related.trans (recAux_along h hz ht h' (val (s := s) y))
      (recAux_congr M₁ z₁ t₁ h' ((natRelated_iff (s := s) _ _).mp r))
  num := ofNat
  num_zero := fun p => (stage K p).eqv_refl _ _
  num_succ := fun p k =>
    (natRelated_iff (s := p) _ _).mpr (congrArg (· + 1)
      ((natRelated_iff (s := p) (ofNat p k) _).mp (atR_related (ofNat p k))))
  num_inj := fun p _ _ r hk => hk (natEqv_val (s := p) r)

end SheafModel
