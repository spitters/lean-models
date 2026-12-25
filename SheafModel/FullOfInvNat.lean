/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.FullFormers
import SheafModel.FullPull

/-!
# The recursor of the natural numbers from the number of an element

`fullNatOf N I` is the `FullNat False` of a former of the natural numbers `N` with an inversion `I`: the value of the
recursor at an element is the iteration of the step, as many times as the number of the element (`I.toNat`), from the
zero case, at the numerals (`natIter`), transported along the motive to the element (`natF`). Related numerals have
equal numbers because `Goal` is `False` (`NatInv.toNat_of`). The clauses follow from `natF_of`: an element related
to the numeral of `k` has the value of the `k`-th iteration.
-/

set_option autoImplicit false

namespace SheafModel

universe v w

open TypeTheory Sheaf

variable {K : BasePreorder.{v}} {C : KripkeCore.{v, w} K}

/-! ## Numerals -/

/-- The restriction of a numeral is the numeral. -/
theorem NatFormer.num_along {Goal : Prop} (N : NatFormer Goal C) {p q : K.P} (h : K.le q p) (k : Nat) :
    Related (C.S q) (C.resEl h (N.num p k)) (N.num q k) := by
  induction k with
  | zero =>
    exact Related.trans (C.resEl_related h (Related.of_eqv (N.num_zero p)))
      (Related.trans (N.zero_along h) (Related.symm (Related.of_eqv (N.num_zero q))))
  | succ k ih =>
    exact Related.trans (C.resEl_related h (N.num_succ p k))
      (Related.trans ⟨_, (N.succ p).nat (K.refl p) h (atR C (N.num p k))⟩
        (Related.trans (N.succ_along h (K.refl q) _ (atR C (N.num q k)) (resR_atR_related C h _ _ ih))
          (Related.symm (N.num_succ q k))))

/-- An element related to the numeral of `k` has the number `k`: related numerals have equal numbers. -/
theorem NatInv.toNat_of {N : NatFormer False C} (I : NatInv C N) {p : K.P} (x : (C.S p).El (N.natC p)) (k : Nat)
    (r : Related (C.S p) x (N.num p k)) : I.toNat x = k :=
  match Nat.decEq (I.toNat x) k with
  | isTrue e => e
  | isFalse ne =>
    (N.num_inj p _ _ (Related.eqv (Related.trans (Related.symm (Related.of_eqv (I.spec x))) r)) ne).elim

/-! ## The recursor -/

section Rec

variable (N : NatFormer False C) (I : NatInv C N) {p : K.P}

/-- An element of the restriction of the natural numbers as an element of the natural numbers of the stage. -/
def natAt {q : K.P} (h : K.le q p) (x : (C.S q).El (C.resU h (N.natC p))) : (C.S q).El (N.natC q) :=
  (C.S q).cast (N.nat_along h) x

/-- The numeral of a stage as an element of the restriction of the natural numbers. -/
def numeralAt {q : K.P} (h : K.le q p) (k : Nat) : (C.S q).El (C.resU h (N.natC p)) :=
  (C.S q).cast (((C.S q).codeEq_equiv _).symm (N.nat_along h)) (N.num q k)

theorem numeralAt_related {q : K.P} (h : K.le q p) (k : Nat) : Related (C.S q) (numeralAt N h k) (N.num q k) :=
  Related.symm (Related.cast _ _)

/-- The restriction of a numeral is the numeral. -/
theorem numeralAt_res {q s : K.P} (h : K.le q p) (h' : K.le s q) (k : Nat) :
    Related (C.S s) (C.resEl h' (numeralAt N h k)) (numeralAt N (K.trans h' h) k) :=
  Related.trans (C.resEl_related h' (numeralAt_related N h k))
    (Related.trans (N.num_along h' k) (Related.symm (numeralAt_related N (K.trans h' h) k)))

/-- The restriction of zero is the numeral of `0`. -/
theorem zero_numeralAt {q : K.P} (h : K.le q p) : Related (C.S q) (C.resEl h (N.zero p)) (numeralAt N h 0) :=
  Related.trans (N.zero_along h)
    (Related.trans (Related.symm (Related.of_eqv (N.num_zero q))) (Related.symm (numeralAt_related N h 0)))

/-- The successor of the numeral of `k` is the numeral of `k + 1`. -/
theorem succ_numeralAt {q : K.P} (h : K.le q p) (k : Nat) :
    Related (C.S q) ((N.succ p).f h (numeralAt N h k)) (numeralAt N h (k + 1)) :=
  Related.trans
    (N.succ_along h (K.refl q) (numeralAt N h k) (atR C (N.num q k))
      (Related.trans (numeralAt_related N h k) (Related.cast _ _)))
    (Related.trans (Related.symm (N.num_succ q k)) (Related.symm (numeralAt_related N h (k + 1))))

/-- Every element is related to the numeral of its number. -/
theorem numeralAt_toNat {q : K.P} (h : K.le q p) (x : (C.S q).El (C.resU h (N.natC p))) :
    Related (C.S q) x (numeralAt N h (I.toNat (natAt N h x))) :=
  Related.trans (Related.cast _ _)
    (Related.trans (Related.of_eqv (I.spec (natAt N h x))) (Related.symm (numeralAt_related N h _)))

include I in
/-- An element related to the numeral of `k` has the number `k`. -/
theorem toNat_natAt {q : K.P} (h : K.le q p) (x : (C.S q).El (C.resU h (N.natC p))) (k : Nat)
    (r : Related (C.S q) x (numeralAt N h k)) : I.toNat (natAt N h x) = k :=
  I.toNat_of _ k (Related.trans (Related.symm (Related.cast _ _)) (Related.trans r (numeralAt_related N h k)))

variable {ℓ' : Nat} (M : KripkeFamily C (N.natC p) ℓ') (z : (C.S p).El (M.at (N.zero p)))
  (t : StepSection C M (N.succ p))

/-- **The iteration of the step** from the zero case, at the numerals of a stage. -/
def natIter {q : K.P} (h : K.le q p) : (k : Nat) → (C.S q).El (M.fam h (numeralAt N h k))
  | 0 => (C.S q).cast (M.res_related (K.refl p) h (atR C (N.zero p)) (numeralAt N h 0)
      (Related.trans (C.resEl_related h (Related.symm (Related.cast _ _))) (zero_numeralAt N h))) (C.resEl h z)
  | k + 1 => (C.S q).cast (M.resp h (Related.eqv (succ_numeralAt N h k))) (t.f h (numeralAt N h k) (natIter h k))

/-- The iteration is natural along restriction. -/
theorem natIter_res {q s : K.P} (h : K.le q p) (h' : K.le s q) (k : Nat) :
    Related (C.S s) (C.resEl h' (natIter N M z t h k)) (natIter N M z t (K.trans h' h) k) := by
  induction k with
  | zero =>
    exact Related.trans (C.resEl_related h' (Related.symm (Related.cast _ _)))
      (Related.trans (C.resEl_trans_related h h' z) (Related.cast _ _))
  | succ k ih =>
    exact Related.trans (C.resEl_related h' (Related.symm (Related.cast _ _)))
      (Related.trans (t.coh h h' _ _ _ _ (numeralAt_res N h h' k) ih) (Related.cast _ _))

theorem natIter_eq {q : K.P} (h : K.le q p) {k k' : Nat} (e : k = k') :
    Related (C.S q) (natIter N M z t h k) (natIter N M z t h k') := by
  cases e
  exact Related.refl _

/-- **The value of the recursor**: the iteration at the number of the element, transported to the element. -/
def natF {q : K.P} (h : K.le q p) (x : (C.S q).El (C.resU h (N.natC p))) : (C.S q).El (M.fam h x) :=
  (C.S q).cast (M.resp h (Related.eqv (Related.symm (numeralAt_toNat N I h x))))
    (natIter N M z t h (I.toNat (natAt N h x)))

/-- An element related to the numeral of `k` has the value of the `k`-th iteration. -/
theorem natF_of {q : K.P} (h : K.le q p) (x : (C.S q).El (C.resU h (N.natC p))) (k : Nat)
    (r : Related (C.S q) x (numeralAt N h k)) : Related (C.S q) (natF N I M z t h x) (natIter N M z t h k) :=
  Related.trans (Related.symm (Related.cast _ _)) (natIter_eq N M z t h (toNat_natAt N I h x k r))

/-- The recursor respects the relation. -/
theorem natF_related {q : K.P} (h : K.le q p) (y y' : (C.S q).El (C.resU h (N.natC p)))
    (ry : Related (C.S q) y y') : Related (C.S q) (natF N I M z t h y) (natF N I M z t h y') :=
  Related.trans (natF_of N I M z t h y _ (numeralAt_toNat N I h y))
    (Related.symm (natF_of N I M z t h y' _ (Related.trans (Related.symm ry) (numeralAt_toNat N I h y))))

/-- The recursor is natural along restriction. -/
theorem natF_nat {q s : K.P} (h : K.le q p) (h' : K.le s q) (y : (C.S q).El (C.resU h (N.natC p))) :
    Related (C.S s) (C.resEl h' (natF N I M z t h y)) (natF N I M z t (K.trans h' h) (resR C h h' y)) :=
  Related.trans (C.resEl_related h' (natF_of N I M z t h y _ (numeralAt_toNat N I h y)))
    (Related.trans (natIter_res N M z t h h' _)
      (Related.symm (natF_of N I M z t (K.trans h' h) (resR C h h' y) _
        (Related.trans (Related.symm (Related.cast _ _))
          (Related.trans (C.resEl_related h' (numeralAt_toNat N I h y)) (numeralAt_res N h h' _))))))

/-- **The recursor of the natural numbers from the number of an element.** -/
def natRecOf : KripkeFunction C (N.natC p) M where
  f := fun {_} h x => natF N I M z t h x
  resp := fun {_} h {y y'} e => Related.hEqv (natF_related N I M z t h y y' (Related.of_eqv e)) _
  nat := fun {_ _} h h' y => Related.hEqv (natF_nat N I M z t h h' y) _

theorem natRecOf_zero {q : K.P} (h : K.le q p) :
    Related (C.S q) ((natRecOf N I M z t).f h (C.resEl h (N.zero p))) (C.resEl h z) :=
  Related.trans (natF_of N I M z t h _ 0 (zero_numeralAt N h)) (Related.symm (Related.cast _ _))

theorem natRecOf_succ {q : K.P} (h : K.le q p) (n : (C.S q).El (C.resU h (N.natC p))) :
    (C.S q).Eqv _ ((natRecOf N I M z t).f h ((N.succ p).f h n)) (t.f h n ((natRecOf N I M z t).f h n)) :=
  Related.eqv (Related.trans
    (natF_of N I M z t h ((N.succ p).f h n) (I.toNat (natAt N h n) + 1)
      (Related.trans ⟨_, (N.succ p).resp h (Related.eqv (numeralAt_toNat N I h n))⟩ (succ_numeralAt N h _)))
    (Related.trans (Related.symm (Related.cast _ _))
      (t.related h _ n _ _ (Related.symm (numeralAt_toNat N I h n))
        (Related.symm (natF_of N I M z t h n _ (numeralAt_toNat N I h n))))))

end Rec

/-- The iteration is natural along an arrow of stages. -/
theorem natIter_along (N : NatFormer False C) {p q : K.P} (h : K.le q p) {ℓ' : Nat}
    {M : KripkeFamily C (N.natC p) ℓ'} {M₁ : KripkeFamily C (N.natC q) ℓ'} {z : (C.S p).El (M.at (N.zero p))}
    {z₁ : (C.S q).El (M₁.at (N.zero q))} {t : StepSection C M (N.succ p)} {t₁ : StepSection C M₁ (N.succ q)}
    (hz : ElAlong C h z z₁) (ht : StepAlong C h t t₁) {s : K.P} (h' : K.le s q) (k : Nat) :
    Related (C.S s) (natIter N M z t (K.trans h' h) k) (natIter N M₁ z₁ t₁ h' k) := by
  induction k with
  | zero =>
    exact Related.trans (Related.symm (Related.cast _ _))
      (Related.trans (Related.symm (C.resEl_trans_related h h' z))
        (Related.trans (C.resEl_related h' hz) (Related.cast _ _)))
  | succ k ih =>
    exact Related.trans (Related.symm (Related.cast _ _))
      (Related.trans
        (ht h' _ _ _ _ (Related.trans (numeralAt_related N (K.trans h' h) k) (Related.symm (numeralAt_related N h' k))) ih)
        (Related.cast _ _))

/-- The recursor is natural along an arrow of stages. -/
theorem natRecOf_along (N : NatFormer False C) (I : NatInv C N) {p q : K.P} (h : K.le q p) {ℓ' : Nat}
    {M : KripkeFamily C (N.natC p) ℓ'} {M₁ : KripkeFamily C (N.natC q) ℓ'} {z : (C.S p).El (M.at (N.zero p))}
    {z₁ : (C.S q).El (M₁.at (N.zero q))} {t : StepSection C M (N.succ p)} {t₁ : StepSection C M₁ (N.succ q)}
    (hz : ElAlong C h z z₁) (ht : StepAlong C h t t₁) :
    FunctionAlong C h (natRecOf N I M z t) (natRecOf N I M₁ z₁ t₁) := by
  intro s h' y y₁ ry
  exact Related.trans (natF_of N I M z t (K.trans h' h) y _ (numeralAt_toNat N I (K.trans h' h) y))
    (Related.trans (natIter_along N h hz ht h' _)
      (Related.symm (natF_of N I M₁ z₁ t₁ h' y₁ _
        (Related.trans (Related.symm ry) (Related.trans (numeralAt_toNat N I (K.trans h' h) y)
          (Related.trans (numeralAt_related N (K.trans h' h) _) (Related.symm (numeralAt_related N h' _))))))))

/-- **The natural numbers of a former with an inversion**: the recursor is the iteration of the step, as many
times as the number of the element. Related numerals have equal numbers because `Goal` is `False`. -/
noncomputable def fullNatOf {C : KripkeCore.{v, w} K} (N : NatFormer False C) (I : NatInv C N) :
    FullNat False C where
  natC := N.natC
  zero := N.zero
  succ := N.succ
  nat_along := N.nat_along
  zero_along := N.zero_along
  succ_along := N.succ_along
  natRec := fun {_ _} M z t => natRecOf N I M z t
  natRec_zero := fun {_ _} M z t {_} h => natRecOf_zero N I M z t h
  natRec_succ := fun {_ _} M z t {_} h n => natRecOf_succ N I M z t h n
  natRec_along := fun {_ _} h {_ _ _ _ _ _ _} _ hz ht => natRecOf_along N I h hz ht
  num := N.num
  num_zero := N.num_zero
  num_succ := N.num_succ
  num_inj := N.num_inj

/-- The formers of `fullNatOf N I` are those of `N`. -/
theorem fullNatOf_toFormer {C : KripkeCore.{v, w} K} (N : NatFormer False C) (I : NatInv C N) :
    (fullNatOf N I).toFormer = N :=
  rfl

end SheafModel
