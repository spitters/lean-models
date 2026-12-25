/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.GlueTowerSound

/-!
# Tests of the towers of universes of the sheaf model

Property tests of the towers of `SheafModel/GlueTower.lean`, `SheafModel/GlueTowerStep.lean` and
`SheafModel/GlueTowerSound.lean`, on the definitions themselves. The comparison of the W-types of two levels is a
hypothesis of every test (`cw`, `c₁`, `c₂`, `c₃`), so no test depends on its proof. Each statement fails for a
degenerate universe or former, or for a universe of the wrong level.

The first part states consequences of the clauses of the class of full models (`SheafModel/FullModel.lean`) for an
arbitrary model `M`; the later parts instantiate them at the model `stepModel tw cw` of the step of a tower `tw`, and
state what is particular to the step.

0. Consequences of the class: `nat_ne_unit`, `univIn_eqv_iff`, `univIn_univOut`, `univIn_nat_ne_unit`,
   `univ_in_univ`, `decode_encode`, `encode_decode`, `encode_nat_ne_unit`, `beta_id`, `id_univ_separates`,
   `elFam`, `fst_typedNum`, `snd_typedNum`, `typedNum_inj`, `eq_true`, `eq_false`, `prop_true_ne_false`.
1. The universes of the step: `step_top_univ`, `step_top_univ_fst`, `step_univIn_top`, `step_univOut_top`,
   `step_univOut_top_fst`, `step_top_univ_faithful`, `step_top_univ_full`, `step_nat_in_univ`,
   `step_nat_ne_unit_in_univ`, `step_univ_in_top_univ`, `step_decode_encode`, `step_encode_decode`,
   `step_low_univ`, `step_low_univ_codeT`, and for the towers with two and three universes `tower2_univ_one`,
   `tower2_univ_zero`, `tower3_univ_one_two`, `tower3_univ_chain`, `tower3_univ_one_in_two`.
2. Numerals: `step_num_inj`, `step_zero_ne_one`, `tower4_zero_ne_one`, and for the double-negation topology with
   `Goal := False`: `nn_tower_zero_ne_one`, `nn_step_zero_ne_one`, `nn_step_nat_ne_unit`.
3. The levels up to `m + 1` of the step are those of the tower below: `step_codeT_lo`, `step_elT_lo`,
   `step_ofCodeT_fst`, `step_toElT_ofElT`, `step_ofElT_toElT`, `step_elT_related_iff`, `step_ofElT_related_iff`,
   `step_nat_codeT`.
4. `Π` and `Σ`: `step_beta_id_univ`, `step_id_univ_separates`, `step_fst_typedNum`, `step_snd_typedNum`,
   `step_typedNum_inj`.
5. Propositions: `step_prop_ext`, `step_prop_codeT`, `step_prop_true_ne_false`, `step_univ_zero_codeT`.
6. Soundness at derivations that need two universes: `dSortOne`, `dIdTypeNat` with `dSortOne_within`,
   `dSortOne_not_within`, `dIdTypeNat_within`, `dIdTypeNat_not_within`, and `tower2_sound_sortOne`,
   `tower2_sound_idTypeNat`.
-/

set_option autoImplicit false

universe v u w

namespace SheafModel.TowerTests

open Sheaf Sheaf.Glue TypeTheory Full SheafModel.Full

/-! ## 0. Consequences of the clauses of the class -/

section Class

variable {Goal : Prop} {K : BasePreorder.{v}} {n : Nat} (M : FullModelCore.{v, w} Goal K n)

/-- **The natural numbers are not the unit type**, up to `Goal`: along an equality of the two codes the numerals `0`
and `1` are related. -/
theorem nat_ne_unit (p : K.P) (c : (M.C.S p).CodeEq (M.nat.natC p) (M.unit.unit p (Nat.le_refl 1))) : Goal :=
  M.nat.num_inj p 0 1
    (Related.eqv (Related.trans (Related.cast c (M.nat.num p 0))
      (Related.trans (Related.of_eqv (M.unit.unit_eqv (Nat.le_refl 1) _ _))
        (Related.symm (Related.cast c (M.nat.num p 1))))))
    (fun e => Nat.noConfusion e)

/-- **Two codes are related as elements of a universe exactly when they are equal codes.** -/
theorem univIn_eqv_iff {p : K.P} {ℓ : Nat} (h : ℓ < n) (A B : (M.C.S p).U ℓ) :
    (M.C.S p).Eqv _ (M.univ.univIn h A) (M.univ.univIn h B) ↔ (M.C.S p).CodeEq A B :=
  ⟨fun r => ((M.C.S p).codeEq_equiv ℓ).trans (((M.C.S p).codeEq_equiv ℓ).symm (M.univ.univOut_in h A))
      (((M.C.S p).codeEq_equiv ℓ).trans ((M.univ.univ_eqv h _ _).mp r) (M.univ.univOut_in h B)),
    fun c => (M.univ.univ_eqv h _ _).mpr (((M.C.S p).codeEq_equiv ℓ).trans (M.univ.univOut_in h A)
      (((M.C.S p).codeEq_equiv ℓ).trans c (((M.C.S p).codeEq_equiv ℓ).symm (M.univ.univOut_in h B))))⟩

/-- **Every element of a universe is the element of a code**: that of its code. -/
theorem univIn_univOut {p : K.P} {ℓ : Nat} (h : ℓ < n) (x : (M.C.S p).El (M.univ.univ p ℓ h)) :
    (M.C.S p).Eqv _ (M.univ.univIn h (M.univ.univOut h x)) x :=
  (M.univ.univ_eqv h _ _).mpr (M.univ.univOut_in h (M.univ.univOut h x))

/-- **The universe of level `1` is not degenerate**: the natural numbers and the unit type are two elements that are
not related, up to `Goal`. -/
theorem univIn_nat_ne_unit (h : 1 < n) (p : K.P)
    (r : (M.C.S p).Eqv _ (M.univ.univIn h (M.nat.natC p)) (M.univ.univIn h (M.unit.unit p (Nat.le_refl 1)))) :
    Goal :=
  nat_ne_unit M p ((univIn_eqv_iff M h _ _).mp r)

/-- **A universe is an element of the next universe**, and the code of that element is the universe. -/
theorem univ_in_univ {p : K.P} {ℓ : Nat} (h : ℓ < n) (h' : ℓ + 1 < n) :
    (M.C.S p).CodeEq (M.univ.univOut h' (M.univ.univIn h' (M.univ.univ p ℓ h))) (M.univ.univ p ℓ h) :=
  M.univ.univOut_in h' _

/-- The code of level `ℓ` of an element of the code of the universe of level `ℓ` as an element of the next
universe. -/
def decodeEl {p : K.P} {ℓ : Nat} (h : ℓ < n) (h' : ℓ + 1 < n)
    (y : (M.C.S p).El (M.univ.univOut h' (M.univ.univIn h' (M.univ.univ p ℓ h)))) : (M.C.S p).U ℓ :=
  M.univ.univOut h ((M.C.S p).cast (univ_in_univ M h h') y)

/-- A code of level `ℓ` as an element of the code of the universe of level `ℓ` as an element of the next
universe. -/
def encodeEl {p : K.P} {ℓ : Nat} (h : ℓ < n) (h' : ℓ + 1 < n) (A : (M.C.S p).U ℓ) :
    (M.C.S p).El (M.univ.univOut h' (M.univ.univIn h' (M.univ.univ p ℓ h))) :=
  (M.C.S p).cast (((M.C.S p).codeEq_equiv (ℓ + 1)).symm (univ_in_univ M h h')) (M.univ.univIn h A)

/-- **The elements of the code of a universe in the next universe are the codes of the level**: one round trip. -/
theorem decode_encode {p : K.P} {ℓ : Nat} (h : ℓ < n) (h' : ℓ + 1 < n) (A : (M.C.S p).U ℓ) :
    (M.C.S p).CodeEq (decodeEl M h h' (encodeEl M h h' A)) A :=
  ((M.C.S p).codeEq_equiv ℓ).trans
    ((M.univ.univ_eqv h _ _).mp (Related.eqv (Related.trans (Related.symm (Related.cast _ _))
      (Related.symm (Related.cast _ _)))))
    (M.univ.univOut_in h A)

/-- The other round trip. -/
theorem encode_decode {p : K.P} {ℓ : Nat} (h : ℓ < n) (h' : ℓ + 1 < n)
    (y : (M.C.S p).El (M.univ.univOut h' (M.univ.univIn h' (M.univ.univ p ℓ h)))) :
    (M.C.S p).Eqv _ (encodeEl M h h' (decodeEl M h h' y)) y :=
  Related.eqv (Related.trans (Related.symm (Related.cast _ _))
    (Related.trans (Related.of_eqv (univIn_univOut M h _)) (Related.symm (Related.cast _ y))))

/-- **The code of the universe of level `1` in the universe of level `2` is not degenerate**: the natural numbers
and the unit type are two of its elements that are not related, up to `Goal`. -/
theorem encode_nat_ne_unit (h : 1 < n) (h' : 2 < n) (p : K.P)
    (r : (M.C.S p).Eqv _ (encodeEl M h h' (M.nat.natC p)) (encodeEl M h h' (M.unit.unit p (Nat.le_refl 1)))) :
    Goal :=
  univIn_nat_ne_unit M h p (Related.eqv (Related.trans (Related.cast _ _)
    (Related.trans (Related.of_eqv r) (Related.symm (Related.cast _ _)))))

/-! ### `Π` -/

/-- The identity function of a code. -/
def idFun (C : KripkeCore.{v, w} K) {p : K.P} {ℓ : Nat} (A : (C.S p).U ℓ) :
    KripkeFunction C A (constFamily C A A) where
  f := fun {_} _ y => y
  resp := fun {q} _ {y y'} r => ((C.S q).hEqv_refl_iff _ y y').mpr r
  nat := fun {_ s} _ _ _ => (C.S s).eqv_refl _ _

/-- **`β` at the identity function**: the application of its abstraction to an element is the element. -/
theorem beta_id {p : K.P} {ℓ ℓ'' : Nat} (e : ℓ'' = TypeTheory.imax ℓ ℓ) (A : (M.C.S p).U ℓ) {q : K.P}
    (h : K.le q p) (y : (M.C.S q).El (M.C.resU h A)) :
    (M.C.S q).Eqv (M.C.resU h A) ((M.pi.app e (M.pi.lam e (idFun M.C A))).f h y) y :=
  M.pi.beta e (idFun M.C A) h y

/-- **The identity function of the universe of level `1`, a function of level `2`, separates the natural numbers
from the unit type**, up to `Goal`. -/
theorem id_univ_separates (h : 1 < n) (p : K.P)
    (r : Related (M.C.S p)
      ((M.pi.app (ℓ'' := 2) rfl (M.pi.lam rfl (idFun M.C (M.univ.univ p 1 h)))).f (K.refl p)
        (atR M.C (M.univ.univIn h (M.nat.natC p))))
      ((M.pi.app (ℓ'' := 2) rfl (M.pi.lam rfl (idFun M.C (M.univ.univ p 1 h)))).f (K.refl p)
        (atR M.C (M.univ.univIn h (M.unit.unit p (Nat.le_refl 1)))))) : Goal :=
  univIn_nat_ne_unit M h p (Related.eqv (Related.trans (Related.cast _ _)
    (Related.trans (Related.symm (Related.of_eqv (beta_id M rfl _ (K.refl p) _)))
      (Related.trans r (Related.trans (Related.of_eqv (beta_id M rfl _ (K.refl p) _))
        (Related.symm (Related.cast _ _)))))))

/-! ### `Σ` -/

/-- **The family of the elements of the codes of a universe**: at an element of the universe, its code. -/
def elFam {ℓ : Nat} (h : ℓ < n) (p : K.P) : KripkeFamily M.C (M.univ.univ p ℓ h) ℓ where
  fam := fun {q} hq y => M.univ.univOut h ((M.C.S q).cast (M.univ.univ_along hq h) y)
  resp := fun {q} _ {_ _} r => (M.univ.univ_eqv h _ _).mp ((M.C.S q).cast_eqv _ r)
  nat := fun {_ _} _ h' x => M.univ.univOut_along h' h _ _
    (Related.trans (M.C.resEl_related h' (Related.symm (Related.cast _ x)))
      (Related.trans (Related.cast _ _) (Related.cast _ _)))

/-- The value of the family of the elements at a code is the code. -/
theorem elFam_at {ℓ : Nat} (h : ℓ < n) {p : K.P} (A : (M.C.S p).U ℓ) :
    (M.C.S p).CodeEq ((elFam M h p).at (M.univ.univIn h A)) A :=
  ((M.C.S p).codeEq_equiv ℓ).trans
    ((M.univ.univ_eqv h _ _).mp (Related.eqv (Related.trans (Related.symm (Related.cast _ _))
      (Related.symm (Related.cast _ _)))))
    (M.univ.univOut_in h A)

/-- The numeral `k` as an element of the value of the family of the elements at the natural numbers. -/
def numAt (h : 1 < n) (p : K.P) (k : Nat) : (M.C.S p).El ((elFam M h p).at (M.univ.univIn h (M.nat.natC p))) :=
  (M.C.S p).cast (((M.C.S p).codeEq_equiv 1).symm (elFam_at M h (M.nat.natC p))) (M.nat.num p k)

/-- **The pair of the natural numbers and a numeral**, an element of `Σ X : Sort 1, X`, a code of level `2`. -/
def typedNum (h : 1 < n) (p : K.P) (k : Nat) :
    (M.C.S p).El (M.sig.sig (ℓ'' := 2) rfl (M.univ.univ p 1 h) (elFam M h p)) :=
  M.sig.pair rfl (M.univ.univIn h (M.nat.natC p)) (numAt M h p k)

/-- **The first projection computes**: the code of the first component of the pair is the natural numbers. -/
theorem fst_typedNum (h : 1 < n) (p : K.P) (k : Nat) :
    (M.C.S p).CodeEq (M.univ.univOut h (M.sig.fst rfl (typedNum M h p k))) (M.nat.natC p) :=
  ((M.C.S p).codeEq_equiv 1).trans ((M.univ.univ_eqv h _ _).mp (M.sig.fst_pair rfl _ _))
    (M.univ.univOut_in h _)

/-- **The second projection computes**: the second component of the pair is the numeral. -/
theorem snd_typedNum (h : 1 < n) (p : K.P) (k : Nat) :
    Related (M.C.S p) (M.sig.snd rfl (typedNum M h p k)) (M.nat.num p k) :=
  Related.trans (M.sig.snd_pair rfl _ _) (Related.symm (Related.cast _ _))

/-- **Pairs with different numerals are not related**, up to `Goal`: the second projection respects the relation. -/
theorem typedNum_inj (h : 1 < n) (p : K.P) (k k' : Nat)
    (r : (M.C.S p).Eqv _ (typedNum M h p k) (typedNum M h p k')) (hk : k = k' → Goal) : Goal :=
  M.nat.num_inj p k k'
    (Related.eqv (Related.trans (Related.symm (snd_typedNum M h p k))
      (Related.trans
        (Related.trans (Related.symm (M.C.resEl_refl_related _))
          (M.sig.snd_along (K.refl p) rfl (M.C.resU_refl _)
            (fun {_} h' _ _ ry => (elFam M h p).resp_related (K.trans h' (K.refl p)) h' ry) _ _
            (Related.trans (M.C.resEl_refl_related _) (Related.of_eqv r))))
        (snd_typedNum M h p k'))))
    hk

/-! ### Propositions -/

/-- **A true proposition**: the equality of the numeral `0` with itself has an element. -/
def eq_true (p : K.P) : (M.C.S p).El (M.eq.eq (M.nat.natC p) (M.nat.num p 0) (M.nat.num p 0)) :=
  M.eq.eq_intro ((M.C.S p).eqv_refl _ _)

/-- **A false proposition**, up to `Goal`: the equality of the numerals `0` and `1` has no element. -/
theorem eq_false (p : K.P) (x : (M.C.S p).El (M.eq.eq (M.nat.natC p) (M.nat.num p 0) (M.nat.num p 1))) : Goal :=
  M.nat.num_inj p 0 1 (M.eq.eq_elim x) (fun e => Nat.noConfusion e)

/-- **The universe of propositions is not degenerate**: the propositions `0 = 0` and `0 = 1` are two elements that
are not related, up to `Goal`. -/
theorem prop_true_ne_false (h : 0 < n) (p : K.P)
    (r : (M.C.S p).Eqv _ (M.univ.univIn h (M.eq.eq (M.nat.natC p) (M.nat.num p 0) (M.nat.num p 0)))
      (M.univ.univIn h (M.eq.eq (M.nat.natC p) (M.nat.num p 0) (M.nat.num p 1)))) : Goal :=
  eq_false M p ((M.C.S p).cast ((univIn_eqv_iff M h _ _).mp r) (eq_true M p))

end Class

/-! ## The universes of the general step -/

section StepGeneral

variable {Goal : Prop} {K : BasePreorder.{v}} {n : Nat} (S : StepBase.{v, w} Goal K n)

/-- **The element of the universe of level `n` of the step of a code is the element of `S.uni` of its code of the
model below.** -/
theorem stepUniv_univIn_top {p : K.P} (A : (S.core.S p).U n) :
    HEq ((stepUniv S).univIn (Nat.lt_succ_self n) A) (S.uniIn (S.codeT A (Nat.le_refl n))) := by
  show HEq ((StepUniv.univAt S n (Nat.lt_succ_self n)).univIn A) _
  rw [StepUniv.univAt_top S (Nat.lt_succ_self n)]
  exact HEq.rfl

/-- **The code of an element of the universe of level `n` of the step is the code of the step of the code of the
model below that the element of `S.uni` is.** -/
theorem stepUniv_univOut_top {p : K.P} (x : (S.core.S p).El ((stepUniv S).univ p n (Nat.lt_succ_self n)))
    (x' : (S.B.C.S p).El (S.uni p)) (hx : HEq x x') :
    (stepUniv S).univOut (Nat.lt_succ_self n) x = S.ofCodeT (S.uniOut x') (Nat.le_refl n) := by
  revert x
  show ∀ x : (S.core.S p).El ((StepUniv.univAt S n (Nat.lt_succ_self n)).univ p), HEq x x' →
    (StepUniv.univAt S n (Nat.lt_succ_self n)).univOut x = _
  rw [StepUniv.univAt_top S (Nat.lt_succ_self n)]
  intro x hx
  cases hx
  rfl

/-- **The code of the model below of a universe of the step below `n` is the universe of the model below.** -/
theorem stepUniv_lo_codeT (p : K.P) {ℓ : Nat} (h : ℓ < n + 1) (h' : ℓ < n) :
    (S.T.C.S p).CodeEq (S.codeT ((stepUniv S).univ p ℓ h) h') (S.T.univ.univ p ℓ h') := by
  rw [stepUniv_lo S p h h']
  exact S.codeT_ofCodeT _ h'

/-- The round trip from the step through the model below, on the elements of the code of the step of a code of the
model below. -/
theorem ofElT_toElT {p : K.P} {ℓ : Nat} {X : (S.T.C.S p).U ℓ} (h : ℓ ≤ n)
    (x : (S.core.S p).El (S.ofCodeT X h)) : (S.core.S p).Eqv _ (S.ofElT h (S.toElT h x)) x :=
  Related.eqv ((S.elT_related_iff h _ _).mpr (Related.trans (S.elT_ofElT h _) (S.toElT_related h x)))

/-- Two elements of codes of the model below are related exactly when their elements of the step are. -/
theorem ofElT_related_iff {p : K.P} {ℓ : Nat} {X Y : (S.T.C.S p).U ℓ} (h : ℓ ≤ n) (y : (S.T.C.S p).El X)
    (y' : (S.T.C.S p).El Y) : Related (S.core.S p) (S.ofElT h y) (S.ofElT h y') ↔ Related (S.T.C.S p) y y' :=
  ⟨fun r => Related.trans (Related.symm (S.elT_ofElT h y))
      (Related.trans ((S.elT_related_iff h _ _).mp r) (S.elT_ofElT h y')),
    fun r => (S.elT_related_iff h _ _).mpr (Related.trans (S.elT_ofElT h y)
      (Related.trans r (Related.symm (S.elT_ofElT h y'))))⟩

end StepGeneral

/-! ## The model of the step of a tower -/

section Step

variable {K : BasePreorder.{v}} [Topology K] [XE : ExtraBase.{v, u} K] {Goal : Prop}
  {hG : ∀ p : K.P, Bot p → Goal} {m : Nat}

/-- **The model under test**: the model with `m + 2` universes of the step of a tower with `m + 1` universes, from
a comparison of the W-types of the two levels. -/
abbrev stepModel (tw : SheafTower.{v, u} K Goal hG m) (cw : (rawStep.{v, u} K Goal hG).WHyp) :
    FullModelCore.{v, (max v u + 1) + 1} Goal K (m + 2) :=
  @SheafTower.model.{v, max v u + 1} K _ (nextExtra.{v, u} K) Goal hG (m + 1) (tw.stepOf cw)

variable (tw : SheafTower.{v, u} K Goal hG m) (cw : (rawStep.{v, u} K Goal hG).WHyp)

/-- The core of the model of the step is the core of the data of the step. -/
example : (stepModel tw cw).C = tw.stepBase.core := rfl

/-- The universes of the model of the step are those of the general step. -/
example : (stepModel tw cw).univ = stepUniv tw.stepBase := rfl

/-! ## 1. The universes of the step -/

/-- **The top universe of the step is the universe of sheaves of the level below**, the base code `uniU` of the
level above, with the name of a code above the levels of the tower below. -/
theorem step_top_univ (p : K.P) :
    (stepModel tw cw).univ.univ p (m + 1) (Nat.lt_succ_self (m + 1)) =
      StepBase.hiCode (S := tw.stepBase) (uniU.{v, u} K (m + 1) p) (.inr (Nat.lt_succ_self (m + 1))) :=
  stepUniv_top tw.stepBase p

/-- The code of sheaves of the top universe of the step is `uniU`. -/
theorem step_top_univ_fst (p : K.P) :
    ((stepModel tw cw).univ.univ p (m + 1) (Nat.lt_succ_self (m + 1))).1 = uniU.{v, u} K (m + 1) p :=
  congrArg Sigma.fst (step_top_univ tw cw p)

/-- **A code of level `m + 1` of the step, as an element of the top universe, is the section of the code of sheaves
of the tower below that it names.** -/
theorem step_univIn_top {p : K.P} (A : ((stepModel tw cw).C.S p).U (m + 1)) :
    HEq ((stepModel tw cw).univ.univIn (Nat.lt_succ_self (m + 1)) A)
      (uniIn (tw.stepBase.codeT A (Nat.le_refl (m + 1))).1) :=
  stepUniv_univIn_top tw.stepBase A

/-- **The code of an element of the top universe** is the code of the step of the code of sheaves of the level
below with that section, with its name of the tower below. -/
theorem step_univOut_top {p : K.P}
    (x : ((stepModel tw cw).C.S p).El ((stepModel tw cw).univ.univ p (m + 1) (Nat.lt_succ_self (m + 1))))
    (x' : ((nextCore.{v, u} K).S p).El (uniU.{v, u} K (m + 1) p)) (hx : HEq x x') :
    (stepModel tw cw).univ.univOut (Nat.lt_succ_self (m + 1)) x =
      tw.stepBase.ofCodeT ⟨uniOut x', tw.top _⟩ (Nat.le_refl (m + 1)) :=
  stepUniv_univOut_top tw.stepBase x x' hx

/-- The code of sheaves of the code of an element of the top universe is the lift to the level above of the code
of sheaves with that section. -/
theorem step_univOut_top_fst {p : K.P}
    (x : ((stepModel tw cw).C.S p).El ((stepModel tw cw).univ.univ p (m + 1) (Nat.lt_succ_self (m + 1))))
    (x' : ((nextCore.{v, u} K).S p).El (uniU.{v, u} K (m + 1) p)) (hx : HEq x x') :
    ((stepModel tw cw).univ.univOut (Nat.lt_succ_self (m + 1)) x).1 = liftU (uniOut x') :=
  congrArg Sigma.fst (step_univOut_top tw cw x x' hx)

/-- **The top universe is faithful on the codes of level `m + 1` of the tower below**: two of them are related as
elements of the top universe exactly when they are equal codes of the tower below. -/
theorem step_top_univ_faithful {p : K.P} (X Y : (tw.model.C.S p).U (m + 1)) :
    ((stepModel tw cw).C.S p).Eqv _
        ((stepModel tw cw).univ.univIn (Nat.lt_succ_self (m + 1)) (tw.stepBase.ofCodeT X (Nat.le_refl (m + 1))))
        ((stepModel tw cw).univ.univIn (Nat.lt_succ_self (m + 1)) (tw.stepBase.ofCodeT Y (Nat.le_refl (m + 1)))) ↔
      (tw.model.C.S p).CodeEq X Y :=
  (univIn_eqv_iff (stepModel tw cw) (Nat.lt_succ_self (m + 1)) _ _).trans
    (StepUniv.ofCodeT_eq_iff tw.stepBase (Nat.le_refl (m + 1)))

/-- **The top universe has no other elements**: every element is that of a code of level `m + 1` of the tower
below. -/
theorem step_top_univ_full {p : K.P}
    (x : ((stepModel tw cw).C.S p).El ((stepModel tw cw).univ.univ p (m + 1) (Nat.lt_succ_self (m + 1)))) :
    ((stepModel tw cw).C.S p).Eqv _
      ((stepModel tw cw).univ.univIn (Nat.lt_succ_self (m + 1)) (tw.stepBase.ofCodeT
        (tw.stepBase.codeT ((stepModel tw cw).univ.univOut (Nat.lt_succ_self (m + 1)) x) (Nat.le_refl (m + 1)))
        (Nat.le_refl (m + 1)))) x :=
  ((stepModel tw cw).C.S p).eqv_trans
    ((univIn_eqv_iff (stepModel tw cw) (Nat.lt_succ_self (m + 1)) _ _).mpr (tw.stepBase.ofCodeT_codeT _ _))
    (univIn_univOut (stepModel tw cw) (Nat.lt_succ_self (m + 1)) x)

/-- The level `1` is below the `m + 2` universes of the step. -/
theorem one_lt (m : Nat) : 1 < m + 2 := Nat.succ_lt_succ (Nat.succ_pos m)

/-- **The natural numbers are an element of the universe of level `1` of the step**, and the code of that element
is the natural numbers. -/
theorem step_nat_in_univ (p : K.P) :
    ((stepModel tw cw).C.S p).CodeEq
      ((stepModel tw cw).univ.univOut (one_lt m) ((stepModel tw cw).univ.univIn (one_lt m)
        ((stepModel tw cw).nat.natC p))) ((stepModel tw cw).nat.natC p) :=
  (stepModel tw cw).univ.univOut_in (one_lt m) _

/-- **The universe of level `1` of the step is not degenerate**: the natural numbers and the unit type are not
related, up to `Goal`. -/
theorem step_nat_ne_unit_in_univ (p : K.P)
    (r : ((stepModel tw cw).C.S p).Eqv _
      ((stepModel tw cw).univ.univIn (one_lt m) ((stepModel tw cw).nat.natC p))
      ((stepModel tw cw).univ.univIn (one_lt m) ((stepModel tw cw).unit.unit p (Nat.le_refl 1)))) : Goal :=
  univIn_nat_ne_unit (stepModel tw cw) (one_lt m) p r

/-- **The top universe of the tower below is an element of the top universe of the step**, and the code of that
element is the universe: a universe of sheaves is a sheaf of the level above. -/
theorem step_univ_in_top_univ (p : K.P) :
    ((stepModel tw cw).C.S p).CodeEq
      ((stepModel tw cw).univ.univOut (Nat.lt_succ_self (m + 1)) ((stepModel tw cw).univ.univIn
        (Nat.lt_succ_self (m + 1)) ((stepModel tw cw).univ.univ p m (Nat.lt_succ_of_lt (Nat.lt_succ_self m)))))
      ((stepModel tw cw).univ.univ p m (Nat.lt_succ_of_lt (Nat.lt_succ_self m))) :=
  univ_in_univ (stepModel tw cw) (Nat.lt_succ_of_lt (Nat.lt_succ_self m)) (Nat.lt_succ_self (m + 1))

/-- **The elements of the code of that element are the codes of level `m` of the step**: one round trip. -/
theorem step_decode_encode {p : K.P} (A : ((stepModel tw cw).C.S p).U m) :
    ((stepModel tw cw).C.S p).CodeEq
      (decodeEl (stepModel tw cw) (Nat.lt_succ_of_lt (Nat.lt_succ_self m)) (Nat.lt_succ_self (m + 1))
        (encodeEl (stepModel tw cw) (Nat.lt_succ_of_lt (Nat.lt_succ_self m)) (Nat.lt_succ_self (m + 1)) A)) A :=
  decode_encode (stepModel tw cw) _ _ A

/-- The other round trip. -/
theorem step_encode_decode {p : K.P}
    (y : ((stepModel tw cw).C.S p).El ((stepModel tw cw).univ.univOut (Nat.lt_succ_self (m + 1))
      ((stepModel tw cw).univ.univIn (Nat.lt_succ_self (m + 1))
        ((stepModel tw cw).univ.univ p m (Nat.lt_succ_of_lt (Nat.lt_succ_self m)))))) :
    ((stepModel tw cw).C.S p).Eqv _
      (encodeEl (stepModel tw cw) (Nat.lt_succ_of_lt (Nat.lt_succ_self m)) (Nat.lt_succ_self (m + 1))
        (decodeEl (stepModel tw cw) (Nat.lt_succ_of_lt (Nat.lt_succ_self m)) (Nat.lt_succ_self (m + 1)) y)) y :=
  encode_decode (stepModel tw cw) _ _ y

/-- **The universes of the step below the top are the codes of the step of the universes of the tower below.** -/
theorem step_low_univ (p : K.P) {ℓ : Nat} (h' : ℓ < m + 1) :
    (stepModel tw cw).univ.univ p ℓ (Nat.lt_succ_of_lt h') =
      tw.stepBase.ofCodeT (tw.model.univ.univ p ℓ h') h' :=
  stepUniv_lo tw.stepBase p (Nat.lt_succ_of_lt h') h'

/-- Their codes of the tower below are the universes of the tower below. -/
theorem step_low_univ_codeT (p : K.P) {ℓ : Nat} (h' : ℓ < m + 1) :
    (tw.model.C.S p).CodeEq (tw.stepBase.codeT ((stepModel tw cw).univ.univ p ℓ (Nat.lt_succ_of_lt h')) h')
      (tw.model.univ.univ p ℓ h') :=
  stepUniv_lo_codeT tw.stepBase p (Nat.lt_succ_of_lt h') h'

/-! ## 2. Numerals -/

/-- **Related numerals of the step have equal values**, up to `Goal`. -/
theorem step_num_inj (p : K.P) (k k' : Nat)
    (r : ((stepModel tw cw).C.S p).Eqv _ ((stepModel tw cw).nat.num p k) ((stepModel tw cw).nat.num p k'))
    (hk : k = k' → Goal) : Goal :=
  (stepModel tw cw).nat.num_inj p k k' r hk

/-- **The numerals `0` and `1` of the step are not related**, up to `Goal`. -/
theorem step_zero_ne_one (p : K.P)
    (r : ((stepModel tw cw).C.S p).Eqv _ ((stepModel tw cw).nat.num p 0) ((stepModel tw cw).nat.num p 1)) :
    Goal :=
  step_num_inj tw cw p 0 1 r (fun e => Nat.noConfusion e)

/-! ## 3. The levels up to `m + 1` of the step are those of the tower below -/

/-- **The code of the tower below of a code of the step with the name `lo X h e` is `X`.** -/
theorem step_codeT_lo {p : K.P} {ℓ : Nat} (A : (tw.stepBase.B.C.S p).U (ℓ + 1)) (X : (tw.model.C.S p).U (ℓ + 1))
    (h : ℓ + 1 ≤ m + 1) (e : (tw.stepBase.B.C.S p).CodeEq A (tw.stepBase.fib X)) :
    tw.stepBase.codeT (ℓ := ℓ + 1) ⟨A, StepBase.NameS.lo X h e⟩ h = X :=
  rfl

/-- **The element of the tower below of an element of such a code**: the element of the code of sheaves `liftU X.1`
of the level above, lowered to the level. -/
theorem step_elT_lo {p : K.P} {ℓ : Nat} (A : (tw.stepBase.B.C.S p).U (ℓ + 1)) (X : (tw.model.C.S p).U (ℓ + 1))
    (h : ℓ + 1 ≤ m + 1) (e : (tw.stepBase.B.C.S p).CodeEq A (tw.stepBase.fib X)) (x : (tw.stepBase.B.C.S p).El A) :
    tw.stepBase.elT (ℓ := ℓ + 1) ⟨A, StepBase.NameS.lo X h e⟩ h x =
      liftDownEl ((tw.stepBase.B.C.S p).cast e x) :=
  rfl

/-- The code of sheaves of the code of the step of a code of a positive level of the tower below is its lift. -/
theorem step_ofCodeT_fst {p : K.P} {ℓ : Nat} (X : (tw.model.C.S p).U (ℓ + 1)) (h : ℓ + 1 ≤ m + 1) :
    (tw.stepBase.ofCodeT X h).1 = liftU X.1 :=
  rfl

/-- **The elements of the code of the step of a code of the tower below are the elements of that code**: the round
trip through the step. -/
theorem step_toElT_ofElT {p : K.P} {ℓ : Nat} {X : (tw.model.C.S p).U ℓ} (h : ℓ ≤ m + 1)
    (y : (tw.model.C.S p).El X) : (tw.model.C.S p).Eqv X (tw.stepBase.toElT h (tw.stepBase.ofElT h y)) y :=
  tw.stepBase.toElT_ofElT h y

/-- The round trip through the tower below. -/
theorem step_ofElT_toElT {p : K.P} {ℓ : Nat} {X : (tw.model.C.S p).U ℓ} (h : ℓ ≤ m + 1)
    (x : (tw.stepBase.core.S p).El (tw.stepBase.ofCodeT X h)) :
    (tw.stepBase.core.S p).Eqv _ (tw.stepBase.ofElT h (tw.stepBase.toElT h x)) x :=
  ofElT_toElT tw.stepBase h x

/-- **The relation of the elements of the codes of the levels up to `m + 1` of the step is that of the tower
below.** -/
theorem step_elT_related_iff {p : K.P} {ℓ : Nat} {A B : ((stepModel tw cw).C.S p).U ℓ} (h : ℓ ≤ m + 1)
    (x : ((stepModel tw cw).C.S p).El A) (y : ((stepModel tw cw).C.S p).El B) :
    Related ((stepModel tw cw).C.S p) x y ↔
      Related (tw.model.C.S p) (tw.stepBase.elT A h x) (tw.stepBase.elT B h y) :=
  tw.stepBase.elT_related_iff h x y

/-- The same, from the tower below. -/
theorem step_ofElT_related_iff {p : K.P} {ℓ : Nat} {X Y : (tw.model.C.S p).U ℓ} (h : ℓ ≤ m + 1)
    (y : (tw.model.C.S p).El X) (y' : (tw.model.C.S p).El Y) :
    Related ((stepModel tw cw).C.S p) (tw.stepBase.ofElT h y) (tw.stepBase.ofElT h y') ↔
      Related (tw.model.C.S p) y y' :=
  ofElT_related_iff tw.stepBase h y y'

/-- **The natural numbers of the step are named by the natural numbers of the tower below.** -/
theorem step_nat_codeT (p : K.P) :
    tw.stepBase.codeT ((stepModel tw cw).nat.natC p) tw.stepBase.pos = tw.model.nat.natC p :=
  rfl

/-! ## 4. `Π` and `Σ` -/

/-- **`β` at the identity function of the universe of level `1` of the step**, a function of level `2`. -/
theorem step_beta_id_univ (p : K.P) {q : K.P} (h : K.le q p)
    (y : ((stepModel tw cw).C.S q).El ((stepModel tw cw).C.resU h ((stepModel tw cw).univ.univ p 1 (one_lt m)))) :
    ((stepModel tw cw).C.S q).Eqv _
      (((stepModel tw cw).pi.app (ℓ'' := 2) rfl ((stepModel tw cw).pi.lam rfl
        (idFun (stepModel tw cw).C ((stepModel tw cw).univ.univ p 1 (one_lt m))))).f h y) y :=
  beta_id (stepModel tw cw) rfl _ h y

/-- **That function separates the natural numbers from the unit type**, up to `Goal`. -/
theorem step_id_univ_separates (p : K.P)
    (r : Related ((stepModel tw cw).C.S p)
      (((stepModel tw cw).pi.app (ℓ'' := 2) rfl ((stepModel tw cw).pi.lam rfl
        (idFun (stepModel tw cw).C ((stepModel tw cw).univ.univ p 1 (one_lt m))))).f (K.refl p)
        (atR (stepModel tw cw).C ((stepModel tw cw).univ.univIn (one_lt m) ((stepModel tw cw).nat.natC p))))
      (((stepModel tw cw).pi.app (ℓ'' := 2) rfl ((stepModel tw cw).pi.lam rfl
        (idFun (stepModel tw cw).C ((stepModel tw cw).univ.univ p 1 (one_lt m))))).f (K.refl p)
        (atR (stepModel tw cw).C ((stepModel tw cw).univ.univIn (one_lt m)
          ((stepModel tw cw).unit.unit p (Nat.le_refl 1)))))) : Goal :=
  id_univ_separates (stepModel tw cw) (one_lt m) p r

/-- **The first projection of the pair `(ℕ, k) : Σ X : Sort 1, X` of the step is `ℕ`.** -/
theorem step_fst_typedNum (p : K.P) (k : Nat) :
    ((stepModel tw cw).C.S p).CodeEq
      ((stepModel tw cw).univ.univOut (one_lt m) ((stepModel tw cw).sig.fst rfl
        (typedNum (stepModel tw cw) (one_lt m) p k))) ((stepModel tw cw).nat.natC p) :=
  fst_typedNum (stepModel tw cw) (one_lt m) p k

/-- **Its second projection is the numeral `k`.** -/
theorem step_snd_typedNum (p : K.P) (k : Nat) :
    Related ((stepModel tw cw).C.S p) ((stepModel tw cw).sig.snd rfl (typedNum (stepModel tw cw) (one_lt m) p k))
      ((stepModel tw cw).nat.num p k) :=
  snd_typedNum (stepModel tw cw) (one_lt m) p k

/-- **Pairs of the step with different numerals are not related**, up to `Goal`. -/
theorem step_typedNum_inj (p : K.P) (k k' : Nat)
    (r : ((stepModel tw cw).C.S p).Eqv _ (typedNum (stepModel tw cw) (one_lt m) p k)
      (typedNum (stepModel tw cw) (one_lt m) p k')) (hk : k = k' → Goal) : Goal :=
  typedNum_inj (stepModel tw cw) (one_lt m) p k k' r hk

/-! ## 5. Propositions -/

/-- **Extensionality of the propositions of the step**: two propositions with elements at the same later stages are
equal codes. -/
theorem step_prop_ext {p : K.P} {A B : ((stepModel tw cw).C.S p).U 0}
    (f : ∀ {q : K.P} (h : K.le q p), ((stepModel tw cw).C.S q).El ((stepModel tw cw).C.resU h A) →
      ((stepModel tw cw).C.S q).El ((stepModel tw cw).C.resU h B))
    (g : ∀ {q : K.P} (h : K.le q p), ((stepModel tw cw).C.S q).El ((stepModel tw cw).C.resU h B) →
      ((stepModel tw cw).C.S q).El ((stepModel tw cw).C.resU h A)) :
    ((stepModel tw cw).C.S p).CodeEq A B :=
  (stepModel tw cw).prop_ext f g

/-- **The proposition of the tower below of a proposition of the step** is the proposition of sheaves of the level
above, lowered to the level. -/
theorem step_prop_codeT {p : K.P} (A : ((stepModel tw cw).C.S p).U 0) :
    (tw.stepBase.codeT A (Nat.zero_le (m + 1))).1 = prpDown A.1 :=
  rfl

/-- **The universe of propositions of the step is not degenerate**: `0 = 0` and `0 = 1` are not related, up to
`Goal`. -/
theorem step_prop_true_ne_false (p : K.P)
    (r : ((stepModel tw cw).C.S p).Eqv _
      ((stepModel tw cw).univ.univIn (Nat.succ_pos (m + 1)) ((stepModel tw cw).eq.eq ((stepModel tw cw).nat.natC p)
        ((stepModel tw cw).nat.num p 0) ((stepModel tw cw).nat.num p 0)))
      ((stepModel tw cw).univ.univIn (Nat.succ_pos (m + 1)) ((stepModel tw cw).eq.eq ((stepModel tw cw).nat.natC p)
        ((stepModel tw cw).nat.num p 0) ((stepModel tw cw).nat.num p 1)))) : Goal :=
  prop_true_ne_false (stepModel tw cw) (Nat.succ_pos (m + 1)) p r

/-- **The universe of propositions of the step is named by the universe of propositions of the tower below.** -/
theorem step_univ_zero_codeT (p : K.P) :
    (tw.model.C.S p).CodeEq
      (tw.stepBase.codeT ((stepModel tw cw).univ.univ p 0 (Nat.succ_pos (m + 1))) (Nat.succ_pos m))
      (tw.model.univ.univ p 0 (Nat.succ_pos m)) :=
  step_low_univ_codeT tw cw p (Nat.succ_pos m)

end Step

/-! ## The double-negation topology: `Goal := False` -/

section DoubleNegation

variable {K : BasePreorder.{v}} [XE : @ExtraBase.{v, u} K Topology.nn] {m : Nat}

/-- **For the double-negation topology the numerals `0` and `1` of a tower are not related.** -/
theorem nn_tower_zero_ne_one
    (tw : @SheafTower.{v, u} K Topology.nn XE False (fun p b => bot_nn_false p b) m) (p : K.P) :
    ¬ ((@SheafTower.model.{v, u} K Topology.nn XE False _ m tw).C.S p).Eqv _
      ((@SheafTower.model.{v, u} K Topology.nn XE False _ m tw).nat.num p 0)
      ((@SheafTower.model.{v, u} K Topology.nn XE False _ m tw).nat.num p 1) :=
  fun r => (@SheafTower.model.{v, u} K Topology.nn XE False _ m tw).nat.num_inj p 0 1 r
    (fun e => Nat.noConfusion e)

/-- **For the double-negation topology the numerals `0` and `1` of the step of a tower are not related.** -/
theorem nn_step_zero_ne_one
    (tw : @SheafTower.{v, u} K Topology.nn XE False (fun p b => bot_nn_false p b) m)
    (cw : (@rawStep.{v, u} K Topology.nn XE False (fun p b => bot_nn_false p b)).WHyp) (p : K.P) :
    ¬ ((@stepModel.{v, u} K Topology.nn XE False _ m tw cw).C.S p).Eqv _
      ((@stepModel.{v, u} K Topology.nn XE False _ m tw cw).nat.num p 0)
      ((@stepModel.{v, u} K Topology.nn XE False _ m tw cw).nat.num p 1) :=
  fun r => @step_zero_ne_one.{v, u} K Topology.nn XE False _ m tw cw p r

/-- **For the double-negation topology the natural numbers and the unit type are different elements of the universe
of level `1` of the step of a tower.** -/
theorem nn_step_nat_ne_unit
    (tw : @SheafTower.{v, u} K Topology.nn XE False (fun p b => bot_nn_false p b) m)
    (cw : (@rawStep.{v, u} K Topology.nn XE False (fun p b => bot_nn_false p b)).WHyp) (p : K.P) :
    ¬ ((@stepModel.{v, u} K Topology.nn XE False _ m tw cw).C.S p).Eqv _
      ((@stepModel.{v, u} K Topology.nn XE False _ m tw cw).univ.univIn (one_lt m)
        ((@stepModel.{v, u} K Topology.nn XE False _ m tw cw).nat.natC p))
      ((@stepModel.{v, u} K Topology.nn XE False _ m tw cw).univ.univIn (one_lt m)
        ((@stepModel.{v, u} K Topology.nn XE False _ m tw cw).unit.unit p (Nat.le_refl 1))) :=
  fun r => @step_nat_ne_unit_in_univ.{v, u} K Topology.nn XE False _ m tw cw p r

end DoubleNegation

/-! ## The towers with two, three and four universes -/

section Towers

variable {K : BasePreorder.{v}} [Topology K] {Goal : Prop} {hG : ∀ p : K.P, Bot p → Goal}

/-- The model with two universes. -/
abbrev model2 (c₁ : (@rawStep.{v, u} K _ (extra1.{v, u} K) Goal hG).WHyp) :
    FullModelCore.{v, (max v u + 1) + 1} Goal K 2 :=
  @SheafTower.model.{v, max v u + 1} K _ (extra2.{v, u} K) Goal hG 1 (tower2Of.{v, u} c₁)

/-- The model with three universes. -/
abbrev model3 (c₁ : (@rawStep.{v, u} K _ (extra1.{v, u} K) Goal hG).WHyp)
    (c₂ : (@rawStep.{v, max v u + 1} K _ (extra2.{v, u} K) Goal hG).WHyp) :
    FullModelCore.{v, ((max v u + 1) + 1) + 1} Goal K 3 :=
  @SheafTower.model.{v, (max v u + 1) + 1} K _ (extra3.{v, u} K) Goal hG 2 (tower3Of.{v, u} c₁ c₂)

/-- The model with four universes. -/
abbrev model4 (c₁ : (@rawStep.{v, u} K _ (extra1.{v, u} K) Goal hG).WHyp)
    (c₂ : (@rawStep.{v, max v u + 1} K _ (extra2.{v, u} K) Goal hG).WHyp)
    (c₃ : (@rawStep.{v, (max v u + 1) + 1} K _ (extra3.{v, u} K) Goal hG).WHyp) :
    FullModelCore.{v, (((max v u + 1) + 1) + 1) + 1} Goal K 4 :=
  @SheafTower.model.{v, ((max v u + 1) + 1) + 1} K _ (extra4.{v, u} K) Goal hG 3 (tower4Of.{v, u} c₁ c₂ c₃)

variable (c₁ : (@rawStep.{v, u} K _ (extra1.{v, u} K) Goal hG).WHyp)
  (c₂ : (@rawStep.{v, max v u + 1} K _ (extra2.{v, u} K) Goal hG).WHyp)
  (c₃ : (@rawStep.{v, (max v u + 1) + 1} K _ (extra3.{v, u} K) Goal hG).WHyp)

/-- **The universe of level `1` of the model with two universes is the universe of sheaves of the first level.** -/
theorem tower2_univ_one (p : K.P) :
    ((model2.{v, u} c₁).univ.univ p 1 (Nat.lt_succ_self 1)).1 =
      @uniU.{v, u} K _ (extra1.{v, u} K) 1 p :=
  @step_top_univ_fst.{v, u} K _ (extra1.{v, u} K) Goal hG 0 (tower1.{v, u} K Goal hG) c₁ p

/-- **The universe of level `0` of the model with two universes is named by the universe of propositions of the
sheaf model with one universe.** -/
theorem tower2_univ_zero (p : K.P) :
    (model2.{v, u} c₁).univ.univ p 0 (Nat.succ_pos 1) =
      (@SheafTower.stepBase.{v, u} K _ (extra1.{v, u} K) Goal hG 0 (tower1.{v, u} K Goal hG)).ofCodeT
        ((@SheafTower.model.{v, u} K _ (extra1.{v, u} K) Goal hG 0 (tower1.{v, u} K Goal hG)).univ.univ p 0
          (Nat.succ_pos 0)) (Nat.succ_pos 0) :=
  @step_low_univ.{v, u} K _ (extra1.{v, u} K) Goal hG 0 (tower1.{v, u} K Goal hG) c₁ p 0 (Nat.succ_pos 0)

/-- **In the model with three universes the universe of level `1` is the lift of the universe of sheaves of the
first level, and the universe of level `2` is the universe of sheaves of the second level**: the universe of sheaves
of one level is a sheaf of the next. -/
theorem tower3_univ_one_two (p : K.P) :
    ((model3.{v, u} c₁ c₂).univ.univ p 1 (Nat.lt_succ_of_lt (Nat.lt_succ_self 1))).1 =
        @liftU.{v, max v u + 1} K _ (extra2.{v, u} K) p 1 ((model2.{v, u} c₁).univ.univ p 1 (Nat.lt_succ_self 1)).1 ∧
      ((model3.{v, u} c₁ c₂).univ.univ p 2 (Nat.lt_succ_self 2)).1 =
        @uniU.{v, max v u + 1} K _ (extra2.{v, u} K) 2 p :=
  ⟨congrArg Sigma.fst (@step_low_univ.{v, max v u + 1} K _ (extra2.{v, u} K) Goal hG 1 (tower2Of.{v, u} c₁) c₂ p 1
      (Nat.lt_succ_self 1)),
    @step_top_univ_fst.{v, max v u + 1} K _ (extra2.{v, u} K) Goal hG 1 (tower2Of.{v, u} c₁) c₂ p⟩

/-- **The chain of the three universes**: the universe of level `0` is an element of the universe of level `1`,
which is an element of the universe of level `2`, and the codes of the two elements are the universes. -/
theorem tower3_univ_chain (p : K.P) :
    ((model3.{v, u} c₁ c₂).C.S p).CodeEq
        ((model3.{v, u} c₁ c₂).univ.univOut (one_lt 1) ((model3.{v, u} c₁ c₂).univ.univIn (one_lt 1)
          ((model3.{v, u} c₁ c₂).univ.univ p 0 (Nat.succ_pos 2))))
        ((model3.{v, u} c₁ c₂).univ.univ p 0 (Nat.succ_pos 2)) ∧
      ((model3.{v, u} c₁ c₂).C.S p).CodeEq
        ((model3.{v, u} c₁ c₂).univ.univOut (Nat.lt_succ_self 2) ((model3.{v, u} c₁ c₂).univ.univIn
          (Nat.lt_succ_self 2) ((model3.{v, u} c₁ c₂).univ.univ p 1 (one_lt 1))))
        ((model3.{v, u} c₁ c₂).univ.univ p 1 (one_lt 1)) :=
  ⟨univ_in_univ (model3.{v, u} c₁ c₂) (Nat.succ_pos 2) (one_lt 1),
    univ_in_univ (model3.{v, u} c₁ c₂) (one_lt 1) (Nat.lt_succ_self 2)⟩

/-- **The universe of level `1`, as an element of the universe of level `2` of the model with three universes, has
two elements that are not related**, up to `Goal`: the natural numbers and the unit type. -/
theorem tower3_univ_one_in_two (p : K.P)
    (r : ((model3.{v, u} c₁ c₂).C.S p).Eqv _
      (encodeEl (model3.{v, u} c₁ c₂) (one_lt 1) (Nat.lt_succ_self 2) ((model3.{v, u} c₁ c₂).nat.natC p))
      (encodeEl (model3.{v, u} c₁ c₂) (one_lt 1) (Nat.lt_succ_self 2)
        ((model3.{v, u} c₁ c₂).unit.unit p (Nat.le_refl 1)))) : Goal :=
  encode_nat_ne_unit (model3.{v, u} c₁ c₂) (one_lt 1) (Nat.lt_succ_self 2) p r

/-- **The numerals `0` and `1` of the model with four universes are not related**, up to `Goal`. -/
theorem tower4_zero_ne_one (p : K.P)
    (r : ((model4.{v, u} c₁ c₂ c₃).C.S p).Eqv _ ((model4.{v, u} c₁ c₂ c₃).nat.num p 0)
      ((model4.{v, u} c₁ c₂ c₃).nat.num p 1)) : Goal :=
  (model4.{v, u} c₁ c₂ c₃).nat.num_inj p 0 1 r (fun e => Nat.noConfusion e)

/-! ## 6. Soundness at derivations that need two universes -/

/-- `Sort 1 : Sort 2`. -/
def dSortOne : Der Ctx.nil (.sort 1) (.sort 1) (.sort 2) := .sortDF 1

theorem dSortOne_within : dSortOne.Within 2 := Nat.lt_succ_self 1

/-- `Sort 1 : Sort 2` is not within one universe. -/
theorem dSortOne_not_within : ¬ dSortOne.Within 1 := Nat.lt_irrefl 1

/-- `(λ X : Sort 1, X) ℕ ≡ ℕ : Sort 1`, by `β`: the identity function of the universe of level `1`, a function of
level `2`, at the natural numbers. -/
def dIdTypeNat : Der Ctx.nil (.app 2 2 (.sort 1) (.sort 1) (.lam 2 2 (.sort 1) (.sort 1) (.var fz)) .nat) .nat
    (.sort 1) :=
  .beta 2 2 (.sortDF 1) (.sortDF 1) (.var fz 2 (.sortDF 1)) .natDF

theorem dIdTypeNat_within : dIdTypeNat.Within 2 :=
  ⟨Nat.lt_succ_self 1, Nat.lt_succ_self 1, Nat.lt_succ_self 1, trivial⟩

/-- It is not within one universe. -/
theorem dIdTypeNat_not_within : ¬ dIdTypeNat.Within 1 := fun h => Nat.lt_irrefl 1 h.1

/-- **Soundness of `Sort 1 : Sort 2` in the model with two universes**: `Sort 1` denotes a code of level `2`. The
judgement is one of codes and not of elements, since `Sort 2` denotes no code in a model with two universes. -/
theorem tower2_sound_sortOne (p : K.P) :
    ∃ T₁ T₂ : ((model2.{v, u} c₁).C.S p).U 2,
      DenotesTy (model2.{v, u} c₁) (.sort 1) p (emptyValuation p) 2 T₁ ∧
      DenotesTy (model2.{v, u} c₁) (.sort 1) p (emptyValuation p) 2 T₂ ∧
      ((model2.{v, u} c₁).C.S p).CodeEq T₁ T₂ := by
  cases @SheafTower.sound.{v, max v u + 1} K _ (extra2.{v, u} K) Goal hG 1 (tower2Of.{v, u} c₁) _ _ _ _ _
    dSortOne dSortOne_within p (emptyValuation p) (valid_nil p _) with
  | inl H =>
    obtain ⟨ℓ, T, _, _, hT, _⟩ := H
    exact absurd (denotesTy_sort_lt hT) (Nat.lt_irrefl 2)
  | inr H =>
    obtain ⟨l, T₁, T₂, e, h₁, h₂, c⟩ := H
    cases e
    exact ⟨T₁, T₂, h₁, h₂, c⟩

/-- **Soundness of `(λ X : Sort 1, X) ℕ ≡ ℕ : Sort 1` in the model with two universes**: the two sides denote
related elements of the universe of level `1`. -/
theorem tower2_sound_idTypeNat (p : K.P) :
    ∃ x₁ x₂ : ((model2.{v, u} c₁).C.S p).El ((model2.{v, u} c₁).univ.univ p 1 (Nat.lt_succ_self 1)),
      Denotes (model2.{v, u} c₁) (.app 2 2 (.sort 1) (.sort 1) (.lam 2 2 (.sort 1) (.sort 1) (.var fz)) .nat) p
        (emptyValuation p) 2 ((model2.{v, u} c₁).univ.univ p 1 (Nat.lt_succ_self 1)) x₁ ∧
      Denotes (model2.{v, u} c₁) .nat p (emptyValuation p) 2
        ((model2.{v, u} c₁).univ.univ p 1 (Nat.lt_succ_self 1)) x₂ ∧
      ((model2.{v, u} c₁).C.S p).Eqv _ x₁ x₂ :=
  soundness_el (model2.{v, u} c₁) dIdTypeNat dIdTypeNat_within p (emptyValuation p) (valid_nil p _) _
    (denotesTy_sort_intro (Nat.lt_succ_self 1) p _)

end Towers

end SheafModel.TowerTests
