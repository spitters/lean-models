/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.GlueFull
import SheafModel.GlueTopology
import SheafModel.GlueAccProp

/-!
# Tests of the formers of the sheaf model

Property tests of the instances of the structures of the class of full models (`SheafModel/FullModel.lean`) for the
sheaf model, stated through the fields of the instances (`glueFullNat`, `glueFullPi`, `glueFullSig`, `glueFullSum`,
`glueFullUnit`, `glueFullEq`, `glueFullUniv`, `glueFullEmpty`, `glueFullQuot`, `glueAccProp`). Each statement fails
for a degenerate former. `Bot p` says that the empty sieve covers the stage `p`; at such a stage all elements of a
code are related, so the sharp form of a separation is "related exactly where the empty sieve covers".

1. Natural numbers: `num_eqv_iff` (numerals are related iff equal values or `Bot`), `succ_num`, `double_num` and
   `double_three` (the recursor with the step `succ ∘ succ` computes `2 * k`, and no other numeral), `reflRec` (the
   recursor into a family of propositions).
2. Universe of propositions, equality, empty type: `univOut_univIn`, `univIn_eqv_iff`, `univIn_eqv_iff_codeEq`,
   `univIn_top_bot`, `eq_zero_one_iff`, `eq_zero_zero`, `empty_iff`, `unit_nonempty`.
3. Sums: `tag_inl`, `tag_inr` (computation of the case analysis), `inl_inr_disjoint`, `unit_inl_inr_iff`,
   `inl_inj_iff`, `inl_num_iff`.
4. Topologies: `nn_zero_ne_one`, `nn_num_iff`, `friedman_zero_one_iff`, `friedman_num_inj_false_fails`.
5. `Π`: `beta_succ`, `beta_double_three`, `eta_succ`, `lamSucc_ne_lamDouble`.
6. `Σ`: `fst_mkPair`, `snd_mkPair`, `mkPair_eqv_iff`, `pair_zero_one_two`.
7. Quotients: `total_cls`, `eq_cls_iff` (effectiveness for the relation of equality), `eq_cls_zero_one`.
8. Accessibility: `emptyRel_acc`, `totalRel_acc_iff`.
9. The recursor into the universe of propositions: `isZero_zero`, `isZero_succ`.

The separations in 3, 5, 6, 7 are proved from the clauses of the class only (the recursor, the lift, the congruence
clauses at the identity arrow) and `num_eqv_iff`. Lemmas on the definitions of the instances are used in
`num_eqv_iff` and `succ_num`, in the tests of the universe and of the empty type, and in the coherence of the small
sections and steps that the tests build.
-/

set_option autoImplicit false

universe v u

namespace SheafModel.GlueTests

open Sheaf Sheaf.Glue SheafModel.NatModel

/-! ## Helpers -/

section Helpers

variable {K : BasePreorder.{v}} [Topology K] {X : Glue.Level.{v, u} K}

/-- The values of a Kripke function commute with restriction, in the form of the coherence clauses of the class. -/
theorem fun_coh {p : K.P} {ℓ ℓ' : Nat} {A : GU X p ℓ} {B : KripkeFamily (glueCore X) A ℓ'}
    (f : KripkeFunction (glueCore X) A B) {q s : K.P} (h : K.le q p) (h' : K.le s q) (y : GEl (A.code.res h))
    (y' : GEl (A.code.res (K.trans h' h)))
    (r : Related ((glueCore X).S s) (A := (A.res h).res h') (B := A.res (K.trans h' h))
      ((glueCore X).resEl h' y) y') :
    Related ((glueCore X).S s) (A := (B.fam h y).res h') (B := B.fam (K.trans h' h) y')
      ((glueCore X).resEl h' (f.f h y)) (f.f (K.trans h' h) y') :=
  (elAlong_iff h' (A := B.fam h y) (A₁ := B.fam (K.trans h' h) y') _ _).2
    (fun_hrel f h (K.trans h' h) h' y y'
      ((elAlong_iff h' (A := A.res h) (A₁ := A.res (K.trans h' h)) y y').1 r))

end Helpers

/-! ## 1. The natural numbers -/

section Nat

variable (K : BasePreorder.{v}) [Topology K] (Goal : Prop) (hG : ∀ p : K.P, Bot p → Goal)

/-- The instance under test. -/
abbrev TNat : FullNat Goal (modelCore.{v, u} K) := glueFullNat.{v, u} K Goal hG

/-- **Two numerals are related exactly when their values are equal or the empty sieve covers the stage.** -/
theorem num_eqv_iff (p : K.P) (k k' : Nat) :
    ((modelCore.{v, u} K).S p).Eqv ((TNat.{v, u} K Goal hG).natC p) ((TNat.{v, u} K Goal hG).num p k)
      ((TNat.{v, u} K Goal hG).num p k') ↔ (k = k' ∨ Bot p) :=
  ⟨fun r =>
    match Nat.decEq k k' with
    | isTrue e => Or.inl e
    | isFalse ne => Or.inr (Loc.mono (fun _ _ A => ne A) (numRaw_inj.{v, u} r)),
    fun H => H.elim (fun e => by subst e; exact ((modelCore.{v, u} K).S p).eqv_refl _ _)
      (fun b => Cd.rel_of_bot _ _ p _ _ _ _ b)⟩

/-- The successor of a numeral is the next numeral. -/
theorem succ_num (p : K.P) (k : Nat) :
    ((modelCore.{v, u} K).S p).Eqv ((TNat.{v, u} K Goal hG).natC p)
      (((TNat.{v, u} K Goal hG).succ p).f (K.refl p) ((TNat.{v, u} K Goal hG).num p k))
      ((TNat.{v, u} K Goal hG).num p (k + 1)) :=
  succRaw_num.{v, u} (p := p) (h := K.refl p) k

/-- The constant motive of the natural numbers over the natural numbers. -/
abbrev natMotive (p : K.P) : KripkeFamily (modelCore.{v, u} K) ((TNat.{v, u} K Goal hG).natC p) 1 :=
  constFamily (modelCore.{v, u} K) ((TNat.{v, u} K Goal hG).natC p) ((TNat.{v, u} K Goal hG).natC p)

/-- The step `m ↦ succ (succ m)`. -/
def doubleStep (p : K.P) :
    StepSection (modelCore.{v, u} K) (natMotive.{v, u} K Goal hG p) ((TNat.{v, u} K Goal hG).succ p) where
  f := fun h _ m => ((TNat.{v, u} K Goal hG).succ p).f h (((TNat.{v, u} K Goal hG).succ p).f h m)
  coh := fun h h' _ m _ m' _ rm => fun_coh ((TNat.{v, u} K Goal hG).succ p) h h' _ _
    (fun_coh ((TNat.{v, u} K Goal hG).succ p) h h' m m' rm)

/-- The recursor of the instance at the constant motive, the base case `0` and the step `m ↦ succ (succ m)`. -/
def double (p : K.P) :
    KripkeFunction (modelCore.{v, u} K) ((TNat.{v, u} K Goal hG).natC p) (natMotive.{v, u} K Goal hG p) :=
  (TNat.{v, u} K Goal hG).natRec (natMotive.{v, u} K Goal hG p) ((TNat.{v, u} K Goal hG).num p 0)
    (doubleStep.{v, u} K Goal hG p)

/-- **The recursor computes**: at the numeral `k` it is the numeral `2 * k`. Proved from the computation clauses of
the class by induction on `k`. -/
theorem double_num (p : K.P) : ∀ k : Nat,
    ((modelCore.{v, u} K).S p).Eqv ((TNat.{v, u} K Goal hG).natC p)
      ((double.{v, u} K Goal hG p).f (K.refl p) ((TNat.{v, u} K Goal hG).num p k))
      ((TNat.{v, u} K Goal hG).num p (2 * k))
  | 0 => by
    have e0 := (related_iff (A := gNat.{v, u} K p) (B := gNat.{v, u} K p) _ _).1
      ((TNat.{v, u} K Goal hG).natRec_zero (natMotive.{v, u} K Goal hG p) ((TNat.{v, u} K Goal hG).num p 0)
        (doubleStep.{v, u} K Goal hG p) (K.refl p))
    have a : NRel p (K.refl p) (K.refl p) (gResEl (K.refl p) (gNum.{v, u} K p 0)).val (gNum.{v, u} K p 0).val :=
      (gResEl_hrel (K.refl p) (gNum.{v, u} K p 0)).symm.2
    have b : NRel p (K.refl p) (K.refl p) _ _ :=
      (hEqv_iff _ _ _).1 ((double.{v, u} K Goal hG p).resp (K.refl p)
        (y := gResEl (K.refl p) (gNum.{v, u} K p 0)) (y' := gNum.{v, u} K p 0) a)
    have c : NRel p (K.refl p) (K.refl p) _ _ := e0.2
    exact (NRel.symm b).trans (c.trans a)
  | k + 1 => by
    have IH : NRel p (K.refl p) (K.refl p) _ _ := double_num p k
    have s1 : NRel p (K.refl p) (K.refl p) (gNum.{v, u} K p (k + 1)).val
        ((gSucc.{v, u} K p).f (K.refl p) (gNum.{v, u} K p k)).val :=
      NRel.symm (succ_num.{v, u} K Goal hG p k)
    have b : NRel p (K.refl p) (K.refl p) _ _ :=
      (hEqv_iff _ _ _).1 ((double.{v, u} K Goal hG p).resp (K.refl p) s1)
    have c : NRel p (K.refl p) (K.refl p) _ _ :=
      (TNat.{v, u} K Goal hG).natRec_succ (natMotive.{v, u} K Goal hG p) ((TNat.{v, u} K Goal hG).num p 0)
        (doubleStep.{v, u} K Goal hG p) (K.refl p) (gNum.{v, u} K p k)
    have d1 : NRel p (K.refl p) (K.refl p) _ _ := (hEqv_iff _ _ _).1 ((gSucc.{v, u} K p).resp (K.refl p) IH)
    have d1' := d1.trans (succ_num.{v, u} K Goal hG p (2 * k))
    have d2 : NRel p (K.refl p) (K.refl p) _ _ := (hEqv_iff _ _ _).1 ((gSucc.{v, u} K p).resp (K.refl p) d1')
    exact b.trans (c.trans (d2.trans (succ_num.{v, u} K Goal hG p (2 * k + 1))))

/-- **The recursor at the numeral `3` is the numeral `6`, and no other numeral unless the empty sieve covers.** -/
theorem double_three (p : K.P) (m : Nat) :
    ((modelCore.{v, u} K).S p).Eqv ((TNat.{v, u} K Goal hG).natC p)
      ((double.{v, u} K Goal hG p).f (K.refl p) ((TNat.{v, u} K Goal hG).num p 3))
      ((TNat.{v, u} K Goal hG).num p m) ↔ (m = 6 ∨ Bot p) := by
  have h3 : NRel p (K.refl p) (K.refl p) _ (gNum.{v, u} K p 6).val := double_num.{v, u} K Goal hG p 3
  refine ⟨fun r => ?_, fun H => ?_⟩
  · have r' : NRel p (K.refl p) (K.refl p) _ _ := r
    exact ((num_eqv_iff.{v, u} K Goal hG p 6 m).1 ((NRel.symm h3).trans r')).elim (fun e => Or.inl e.symm) Or.inr
  · have r' : NRel p (K.refl p) (K.refl p) (gNum.{v, u} K p 6).val (gNum.{v, u} K p m).val :=
      (num_eqv_iff.{v, u} K Goal hG p 6 m).2 (H.elim (fun e => Or.inl e.symm) Or.inr)
    exact h3.trans r'

/-- A motive into the propositions: the family `n ↦ (n = n)` of the equality of the instance. -/
def reflMotive (p : K.P) : KripkeFamily (modelCore.{v, u} K) ((TNat.{v, u} K Goal hG).natC p) 0 where
  fam := fun h n => (glueFullEq (modelLevel.{v, u} K)).eq
    ((modelCore.{v, u} K).resU h ((TNat.{v, u} K Goal hG).natC p)) n n
  resp := fun {_} h {x _} r =>
    (glueFullEq (modelLevel.{v, u} K)).eq_along (K.refl _) (A := (gNat.{v, u} K p).res h)
      (A₁ := (gNat.{v, u} K p).res h)
      (Related.trans ((modelCore.{v, u} K).resEl_refl_related (A := (gNat.{v, u} K p).res h) x) (Related.of_eqv r))
      (Related.trans ((modelCore.{v, u} K).resEl_refl_related (A := (gNat.{v, u} K p).res h) x) (Related.of_eqv r))
  nat := fun {_ _} h h' _ =>
    (glueFullEq (modelLevel.{v, u} K)).eq_along h' (A := (gNat.{v, u} K p).res h)
      (A₁ := (gNat.{v, u} K p).res (K.trans h' h)) (Related.cast _ _) (Related.cast _ _)

/-- The step of the recursion into `n = n`: reflexivity at the successor. -/
def reflStep (p : K.P) :
    StepSection (modelCore.{v, u} K) (reflMotive.{v, u} K Goal hG p) ((TNat.{v, u} K Goal hG).succ p) where
  f := fun {q} _ _ _ => (glueFullEq (modelLevel.{v, u} K)).eq_intro (((modelCore.{v, u} K).S q).eqv_refl _ _)
  coh := fun {_ _} h h' n _ n' _ rn _ =>
    gRelated_of_prop
      ((glueFullEq (modelLevel.{v, u} K)).eq_along h' (A := (gNat.{v, u} K p).res h)
        (A₁ := (gNat.{v, u} K p).res (K.trans h' h))
        (fun_coh ((TNat.{v, u} K Goal hG).succ p) h h' n n' rn)
        (fun_coh ((TNat.{v, u} K Goal hG).succ p) h h' n n' rn)) _ _

/-- **The recursor of the instance into a family of propositions.** -/
def reflRec (p : K.P) :
    KripkeFunction (modelCore.{v, u} K) ((TNat.{v, u} K Goal hG).natC p) (reflMotive.{v, u} K Goal hG p) :=
  (TNat.{v, u} K Goal hG).natRec (reflMotive.{v, u} K Goal hG p)
    ((glueFullEq (modelLevel.{v, u} K)).eq_intro (((modelCore.{v, u} K).S p).eqv_refl _ _))
    (reflStep.{v, u} K Goal hG p)

/-- The value of the recursor into the propositions at a numeral is a proof of the equality of the numeral with
itself, in the sense of the elimination rule of equality. -/
theorem reflRec_num (p : K.P) (k : Nat) :
    ((modelCore.{v, u} K).S p).Eqv ((TNat.{v, u} K Goal hG).natC p) ((TNat.{v, u} K Goal hG).num p k)
      ((TNat.{v, u} K Goal hG).num p k) :=
  (glueFullEq (modelLevel.{v, u} K)).eq_elim
    ((reflRec.{v, u} K Goal hG p).f (K.refl p) ((TNat.{v, u} K Goal hG).num p k))

end Nat

/-! ## 2. The universe of propositions, equality, the empty type -/

section Univ

variable (K : BasePreorder.{v}) [Topology K]

/-- The true proposition: the maximal sieve. -/
def topProp (p : K.P) : GProp.{v, u} p where
  P := fun _ _ => True
  mono := fun _ _ _ _ _ => True.intro
  closed := fun _ _ _ => True.intro

/-- The code of the true proposition, of level `0`. -/
def topCode (X : Glue.Level.{v, u} K) (p : K.P) : GU X p 0 :=
  ⟨(topProp.{v, u} K p).toCode X, fun _ => ⟨_, rfl⟩⟩

/-- The proof of the true proposition. -/
def topEl (X : Glue.Level.{v, u} K) (p : K.P) : GEl (topCode.{v, u} K X p).code :=
  (topProp.{v, u} K p).elem True.intro

/-- The code of a proposition taken out of the universe is the proposition (the clause of the class). -/
theorem univOut_univIn (p : K.P) (P : ((modelCore.{v, u} K).S p).U 0) :
    ((modelCore.{v, u} K).S p).CodeEq
      ((glueFullUniv.{v, u} K).univOut (Nat.lt_succ_self 0) ((glueFullUniv.{v, u} K).univIn (Nat.lt_succ_self 0) P))
      P :=
  (glueFullUniv.{v, u} K).univOut_in (Nat.lt_succ_self 0) P

/-- **Two propositions are equal elements of the universe exactly when they hold at the same later stages on a
cover.** -/
theorem univIn_eqv_iff (p : K.P) (P Q : GU (modelLevel.{v, u} K) p 0) :
    ((modelCore.{v, u} K).S p).Eqv ((glueFullUniv.{v, u} K).univ p 0 (Nat.lt_succ_self 0))
      ((glueFullUniv.{v, u} K).univIn (Nat.lt_succ_self 0) P)
      ((glueFullUniv.{v, u} K).univIn (Nat.lt_succ_self 0) Q) ↔
      Loc p (fun s k => P.Holds s k ↔ Q.Holds s k) :=
  (omega_eqv (omegaIn P) (omegaIn Q)).trans
    (GU.eq_iff_holds (omegaOut (omegaIn P)) (omegaOut (omegaIn Q)) p (K.refl p) (K.refl p))

/-- The elements of the universe are separated by the equality of codes: two propositions are equal elements of the
universe exactly when they are equal codes. -/
theorem univIn_eqv_iff_codeEq (p : K.P) (P Q : GU (modelLevel.{v, u} K) p 0) :
    ((modelCore.{v, u} K).S p).Eqv ((glueFullUniv.{v, u} K).univ p 0 (Nat.lt_succ_self 0))
      ((glueFullUniv.{v, u} K).univIn (Nat.lt_succ_self 0) P)
      ((glueFullUniv.{v, u} K).univIn (Nat.lt_succ_self 0) Q) ↔ ((modelCore.{v, u} K).S p).CodeEq P Q :=
  (univIn_eqv_iff.{v, u} K p P Q).trans (GU.eq_iff_holds P Q p (K.refl p) (K.refl p)).symm

/-- **The true and the false proposition are equal elements of the universe exactly where the empty sieve
covers.** -/
theorem univIn_top_bot (p : K.P) :
    ((modelCore.{v, u} K).S p).Eqv ((glueFullUniv.{v, u} K).univ p 0 (Nat.lt_succ_self 0))
      ((glueFullUniv.{v, u} K).univIn (Nat.lt_succ_self 0) (topCode.{v, u} K (modelLevel.{v, u} K) p))
      ((glueFullUniv.{v, u} K).univIn (Nat.lt_succ_self 0) ((glueFullEmpty (modelLevel.{v, u} K)).empty p 0)) ↔
      Bot p :=
  (univIn_eqv_iff.{v, u} K p _ _).trans
    ⟨fun H => Bot.join (Loc.mono (fun _ _ E => E.1 True.intro) H), fun b => Bot.loc b _⟩

variable (Goal : Prop) (hG : ∀ p : K.P, Bot p → Goal)

/-- **The proposition `0 = 1` has a proof at a stage exactly when the empty sieve covers it.** -/
theorem eq_zero_one_iff (p : K.P) :
    Nonempty (((modelCore.{v, u} K).S p).El ((glueFullEq (modelLevel.{v, u} K)).eq ((TNat.{v, u} K Goal hG).natC p)
      ((TNat.{v, u} K Goal hG).num p 0) ((TNat.{v, u} K Goal hG).num p 1))) ↔ Bot p :=
  ⟨fun ⟨e⟩ => ((num_eqv_iff.{v, u} K Goal hG p 0 1).1 ((glueFullEq (modelLevel.{v, u} K)).eq_elim e)).elim
      (fun e => Nat.noConfusion e) id,
    fun b => ⟨(glueFullEq (modelLevel.{v, u} K)).eq_intro ((num_eqv_iff.{v, u} K Goal hG p 0 1).2 (Or.inr b))⟩⟩

/-- The proposition `0 = 0` has a proof at every stage. -/
theorem eq_zero_zero (p : K.P) :
    Nonempty (((modelCore.{v, u} K).S p).El ((glueFullEq (modelLevel.{v, u} K)).eq ((TNat.{v, u} K Goal hG).natC p)
      ((TNat.{v, u} K Goal hG).num p 0) ((TNat.{v, u} K Goal hG).num p 0))) :=
  ⟨(glueFullEq (modelLevel.{v, u} K)).eq_intro (((modelCore.{v, u} K).S p).eqv_refl _ _)⟩

/-- **The empty type has an element at a stage exactly when the empty sieve covers it**, in every level. -/
theorem empty_iff (X : Glue.Level.{v, u} K) (p : K.P) (ℓ : Nat) :
    Nonempty (((glueCore X).S p).El ((glueFullEmpty X).empty p ℓ)) ↔ Bot p :=
  ⟨fun ⟨x⟩ => bot_of_empty x, fun b => ⟨(botProp.{v, u} p).elem b⟩⟩

/-- The unit type has an element at every stage, and the true proposition has a proof. -/
theorem unit_nonempty (X : Glue.Level.{v, u} K) (p : K.P) :
    Nonempty (((glueCore X).S p).El ((glueFullUnit X).unit p (Nat.le_refl 1))) ∧
      Nonempty (((glueCore X).S p).El (topCode.{v, u} K X p)) :=
  ⟨⟨(glueFullUnit X).star p (Nat.le_refl 1)⟩, ⟨topEl.{v, u} K X p⟩⟩

end Univ

/-! ## 3. Sums -/

section Sum

variable (K : BasePreorder.{v}) [Topology K] (Goal : Prop) (hG : ∀ p : K.P, Bot p → Goal)

variable {K} in
/-- The constant section of a numeral over a code. -/
def numSec {p : K.P} {ℓ : Nat} (A : GU (modelLevel.{v, u} K) p ℓ) (k : Nat) :
    KripkeSection (modelCore.{v, u} K) A (fun h _ => (gNat.{v, u} K p).res h) where
  f := fun h _ => numAt.{v, u} K h k
  coh := fun h h' _ _ _ => numAt_res h h' k

variable {K} in
/-- The identity section of the natural numbers. -/
def idSec (p : K.P) : KripkeSection (modelCore.{v, u} K) (gNat.{v, u} K p) (fun h _ => (gNat.{v, u} K p).res h) where
  f := fun _ a => a
  coh := fun _ _ _ _ r => r

variable {p : K.P} {ℓ : Nat} (hℓ : 1 ≤ ℓ) (A B : GU (modelLevel.{v, u} K) p ℓ)

/-- The constant motive of the natural numbers over a sum. -/
abbrev caseMotive : KripkeFamily (modelCore.{v, u} K) ((glueFullSum.{v, u} K).sum hℓ A B) 1 :=
  constFamily (modelCore.{v, u} K) ((glueFullSum.{v, u} K).sum hℓ A B) ((TNat.{v, u} K Goal hG).natC p)

/-- The case analysis of the instance with the branches `0` and `1`: the tag of an element of a sum. -/
def tag : KripkeFunction (modelCore.{v, u} K) ((glueFullSum.{v, u} K).sum hℓ A B)
    (caseMotive.{v, u} K Goal hG hℓ A B) :=
  (glueFullSum.{v, u} K).sumRec hℓ (caseMotive.{v, u} K Goal hG hℓ A B) (numSec.{v, u} A 0) (numSec.{v, u} B 1)

/-- **The case analysis at a first injection is the first branch.** -/
theorem tag_inl (a : GEl A.code) :
    ((modelCore.{v, u} K).S p).Eqv ((TNat.{v, u} K Goal hG).natC p)
      ((tag.{v, u} K Goal hG hℓ A B).f (K.refl p) (((glueFullSum.{v, u} K).inl hℓ A B).f (K.refl p) a))
      ((TNat.{v, u} K Goal hG).num p 0) :=
  (glueFullSum.{v, u} K).sumRec_inl hℓ (caseMotive.{v, u} K Goal hG hℓ A B) (numSec.{v, u} A 0) (numSec.{v, u} B 1)
    (K.refl p) a

/-- **The case analysis at a second injection is the second branch.** -/
theorem tag_inr (b : GEl B.code) :
    ((modelCore.{v, u} K).S p).Eqv ((TNat.{v, u} K Goal hG).natC p)
      ((tag.{v, u} K Goal hG hℓ A B).f (K.refl p) (((glueFullSum.{v, u} K).inr hℓ A B).f (K.refl p) b))
      ((TNat.{v, u} K Goal hG).num p 1) :=
  (glueFullSum.{v, u} K).sumRec_inr hℓ (caseMotive.{v, u} K Goal hG hℓ A B) (numSec.{v, u} A 0) (numSec.{v, u} B 1)
    (K.refl p) b

/-- **The injections are disjoint**: a first and a second injection are related only where the empty sieve
covers. -/
theorem inl_inr_disjoint (a : GEl A.code) (b : GEl B.code)
    (r : ((modelCore.{v, u} K).S p).Eqv ((glueFullSum.{v, u} K).sum hℓ A B)
      (((glueFullSum.{v, u} K).inl hℓ A B).f (K.refl p) a) (((glueFullSum.{v, u} K).inr hℓ A B).f (K.refl p) b)) :
    Bot p := by
  have hG : ∀ q : K.P, Bot q → ∃ q : K.P, Bot q := fun q b => ⟨q, b⟩
  have e : NRel p (K.refl p) (K.refl p) _ _ :=
    (hEqv_iff _ _ _).1 ((tag.{v, u} K _ hG hℓ A B).resp (K.refl p) r)
  have e0 : NRel p (K.refl p) (K.refl p) _ (gNum.{v, u} K p 0).val := tag_inl.{v, u} K _ hG hℓ A B a
  have e1 : NRel p (K.refl p) (K.refl p) _ (gNum.{v, u} K p 1).val := tag_inr.{v, u} K _ hG hℓ A B b
  exact ((num_eqv_iff.{v, u} K _ hG p 0 1).1 ((NRel.symm e0).trans (e.trans e1))).elim
    (fun e => Nat.noConfusion e) id

/-- Where the empty sieve covers, a first and a second injection are related. -/
theorem inl_inr_of_bot (a : GEl A.code) (b : GEl B.code) (H : Bot p) :
    ((modelCore.{v, u} K).S p).Eqv ((glueFullSum.{v, u} K).sum hℓ A B)
      (((glueFullSum.{v, u} K).inl hℓ A B).f (K.refl p) a) (((glueFullSum.{v, u} K).inr hℓ A B).f (K.refl p) b) :=
  Cd.rel_of_bot _ _ p _ _ _ _ H

end Sum

section SumUnit

variable (K : BasePreorder.{v}) [Topology K] (Goal : Prop) (hG : ∀ p : K.P, Bot p → Goal) (p : K.P)

/-- **In `unit + unit` the two injections of the point are related exactly where the empty sieve covers.** -/
theorem unit_inl_inr_iff :
    ((modelCore.{v, u} K).S p).Eqv
      ((glueFullSum.{v, u} K).sum (Nat.le_refl 1) ((glueFullUnit (modelLevel.{v, u} K)).unit p (Nat.le_refl 1))
        ((glueFullUnit (modelLevel.{v, u} K)).unit p (Nat.le_refl 1)))
      (((glueFullSum.{v, u} K).inl (Nat.le_refl 1) ((glueFullUnit (modelLevel.{v, u} K)).unit p (Nat.le_refl 1))
        ((glueFullUnit (modelLevel.{v, u} K)).unit p (Nat.le_refl 1))).f (K.refl p)
          ((glueFullUnit (modelLevel.{v, u} K)).star p (Nat.le_refl 1)))
      (((glueFullSum.{v, u} K).inr (Nat.le_refl 1) ((glueFullUnit (modelLevel.{v, u} K)).unit p (Nat.le_refl 1))
        ((glueFullUnit (modelLevel.{v, u} K)).unit p (Nat.le_refl 1))).f (K.refl p)
          ((glueFullUnit (modelLevel.{v, u} K)).star p (Nat.le_refl 1))) ↔ Bot p :=
  ⟨inl_inr_disjoint.{v, u} K (Nat.le_refl 1) _ _ _ _,
    inl_inr_of_bot.{v, u} K (Nat.le_refl 1) _ _ _ _⟩

/-- The case analysis of `nat + B` with the identity as first branch and the constant `0` as second branch. -/
def fromNat (B : GU (modelLevel.{v, u} K) p 1) :
    KripkeFunction (modelCore.{v, u} K)
      ((glueFullSum.{v, u} K).sum (Nat.le_refl 1) ((TNat.{v, u} K Goal hG).natC p) B)
      (caseMotive.{v, u} K Goal hG (Nat.le_refl 1) ((TNat.{v, u} K Goal hG).natC p) B) :=
  (glueFullSum.{v, u} K).sumRec (Nat.le_refl 1)
    (caseMotive.{v, u} K Goal hG (Nat.le_refl 1) ((TNat.{v, u} K Goal hG).natC p) B) (idSec.{v, u} p)
    (numSec.{v, u} B 0)

/-- **The first injection is injective**: two first injections into `nat + B` are related exactly when the elements
are. The inverse is the case analysis of the instance. -/
theorem inl_inj_iff (B : GU (modelLevel.{v, u} K) p 1) (a a' : GEl (gNat.{v, u} K p).code) :
    ((modelCore.{v, u} K).S p).Eqv ((glueFullSum.{v, u} K).sum (Nat.le_refl 1) ((TNat.{v, u} K Goal hG).natC p) B)
      (((glueFullSum.{v, u} K).inl (Nat.le_refl 1) ((TNat.{v, u} K Goal hG).natC p) B).f (K.refl p) a)
      (((glueFullSum.{v, u} K).inl (Nat.le_refl 1) ((TNat.{v, u} K Goal hG).natC p) B).f (K.refl p) a') ↔
      ((modelCore.{v, u} K).S p).Eqv ((TNat.{v, u} K Goal hG).natC p) a a' := by
  have c : ∀ x : GEl (gNat.{v, u} K p).code, NRel p (K.refl p) (K.refl p)
      ((fromNat.{v, u} K Goal hG p B).f (K.refl p)
        (((glueFullSum.{v, u} K).inl (Nat.le_refl 1) ((TNat.{v, u} K Goal hG).natC p) B).f (K.refl p) x)).val x.val :=
    fun x => (glueFullSum.{v, u} K).sumRec_inl (Nat.le_refl 1)
      (caseMotive.{v, u} K Goal hG (Nat.le_refl 1) ((TNat.{v, u} K Goal hG).natC p) B) (idSec.{v, u} p)
      (numSec.{v, u} B 0) (K.refl p) x
  refine ⟨fun r => ?_, fun r => ?_⟩
  · have e : NRel p (K.refl p) (K.refl p) _ _ :=
      (hEqv_iff _ _ _).1 ((fromNat.{v, u} K Goal hG p B).resp (K.refl p) r)
    exact (NRel.symm (c a)).trans (e.trans (c a'))
  · exact (hEqv_iff _ _ _).1
      (((glueFullSum.{v, u} K).inl (Nat.le_refl 1) ((TNat.{v, u} K Goal hG).natC p) B).resp (K.refl p) r)

/-- The first injections of two numerals are related exactly when the values are equal or the empty sieve
covers. -/
theorem inl_num_iff (B : GU (modelLevel.{v, u} K) p 1) (k k' : Nat) :
    ((modelCore.{v, u} K).S p).Eqv ((glueFullSum.{v, u} K).sum (Nat.le_refl 1) ((TNat.{v, u} K Goal hG).natC p) B)
      (((glueFullSum.{v, u} K).inl (Nat.le_refl 1) ((TNat.{v, u} K Goal hG).natC p) B).f (K.refl p)
        ((TNat.{v, u} K Goal hG).num p k))
      (((glueFullSum.{v, u} K).inl (Nat.le_refl 1) ((TNat.{v, u} K Goal hG).natC p) B).f (K.refl p)
        ((TNat.{v, u} K Goal hG).num p k')) ↔ (k = k' ∨ Bot p) :=
  (inl_inj_iff.{v, u} K Goal hG p B _ _).trans (num_eqv_iff.{v, u} K Goal hG p k k')

end SumUnit

/-! ## 4. The double-negation topology and Friedman's topology -/

section Topologies

variable (K : BasePreorder.{v})

/-- The natural numbers of the sheaf model for the double-negation topology, with `Goal := False`. -/
abbrev natNN : FullNat False (@modelCore.{v, u} K Topology.nn) :=
  @glueFullNat.{v, u} K Topology.nn False (fun p => bot_nn_false p)

/-- The natural numbers of the sheaf model for Friedman's topology of `A`, with `Goal := A`. -/
abbrev natFriedman (A : Prop) : FullNat A (@modelCore.{v, u} K (Topology.friedman A)) :=
  @glueFullNat.{v, u} K (Topology.friedman A) A (fun p => (bot_friedman_iff A p).1)

/-- **For the double-negation topology the numerals `0` and `1` are related at no stage.** From the clause
`num_inj` of the instance. -/
theorem nn_zero_ne_one (p : K.P) :
    ¬ ((@modelCore.{v, u} K Topology.nn).S p).Eqv ((natNN.{v, u} K).natC p) ((natNN.{v, u} K).num p 0)
      ((natNN.{v, u} K).num p 1) :=
  fun r => (natNN.{v, u} K).num_inj p 0 1 r (fun e => Nat.noConfusion e)

/-- For the double-negation topology two numerals are related exactly when their values are equal. -/
theorem nn_num_iff (p : K.P) (k k' : Nat) :
    ((@modelCore.{v, u} K Topology.nn).S p).Eqv ((natNN.{v, u} K).natC p) ((natNN.{v, u} K).num p k)
      ((natNN.{v, u} K).num p k') ↔ k = k' :=
  (@num_eqv_iff.{v, u} K Topology.nn False (fun p => bot_nn_false p) p k k').trans
    ⟨fun H => H.elim id (fun b => (bot_nn_false p b).elim), Or.inl⟩

/-- **For Friedman's topology of `A` the numerals `0` and `1` are related exactly when `A` holds**: with a proof of
`A` the model is degenerate. -/
theorem friedman_zero_one_iff (A : Prop) (p : K.P) :
    ((@modelCore.{v, u} K (Topology.friedman A)).S p).Eqv ((natFriedman.{v, u} K A).natC p)
      ((natFriedman.{v, u} K A).num p 0) ((natFriedman.{v, u} K A).num p 1) ↔ A :=
  (@num_eqv_iff.{v, u} K (Topology.friedman A) A (fun p => (bot_friedman_iff A p).1) p 0 1).trans
    ⟨fun H => H.elim (fun e => Nat.noConfusion e) (bot_friedman_iff A p).1,
      fun a => Or.inr ((bot_friedman_iff A p).2 a)⟩

/-- **The hypothesis of the instance of the natural numbers is necessary**: for Friedman's topology of a true
proposition, the clause `num_inj` with `Goal := False` fails for the numerals of the model. -/
theorem friedman_num_inj_false_fails (A : Prop) (a : A) (p : K.P) :
    ¬ ∀ k k' : Nat, ((@modelCore.{v, u} K (Topology.friedman A)).S p).Eqv ((natFriedman.{v, u} K A).natC p)
      ((natFriedman.{v, u} K A).num p k) ((natFriedman.{v, u} K A).num p k') → (k = k' → False) → False :=
  fun H => H 0 1 ((friedman_zero_one_iff.{v, u} K A p).2 a) (fun e => Nat.noConfusion e)

end Topologies

/-! ## 5. Dependent products -/

section Pi

variable (K : BasePreorder.{v}) [Topology K] (Goal : Prop) (hG : ∀ p : K.P, Bot p → Goal) (p : K.P)

/-- The code `nat → nat` of the instance. -/
abbrev natArrow : ((modelCore.{v, u} K).S p).U (TypeTheory.imax 1 1) :=
  (glueFullPi (modelLevel.{v, u} K)).pi rfl ((TNat.{v, u} K Goal hG).natC p) (natMotive.{v, u} K Goal hG p)

/-- The abstraction of the successor. -/
abbrev lamSucc : ((modelCore.{v, u} K).S p).El (natArrow.{v, u} K Goal hG p) :=
  (glueFullPi (modelLevel.{v, u} K)).lam rfl ((TNat.{v, u} K Goal hG).succ p)

/-- **`β` at the successor and a numeral**: `(λ n, succ n) k` is the numeral `k + 1`. -/
theorem beta_succ (k : Nat) :
    ((modelCore.{v, u} K).S p).Eqv ((TNat.{v, u} K Goal hG).natC p)
      (((glueFullPi (modelLevel.{v, u} K)).app rfl (lamSucc.{v, u} K Goal hG p)).f (K.refl p)
        ((TNat.{v, u} K Goal hG).num p k))
      ((TNat.{v, u} K Goal hG).num p (k + 1)) := by
  have b : NRel p (K.refl p) (K.refl p) _ _ :=
    (glueFullPi (modelLevel.{v, u} K)).beta rfl ((TNat.{v, u} K Goal hG).succ p) (K.refl p)
      ((TNat.{v, u} K Goal hG).num p k)
  exact b.trans (succ_num.{v, u} K Goal hG p k)

/-- `β` at the recursor `double` and the numeral `3`. -/
theorem beta_double_three :
    ((modelCore.{v, u} K).S p).Eqv ((TNat.{v, u} K Goal hG).natC p)
      (((glueFullPi (modelLevel.{v, u} K)).app rfl
        ((glueFullPi (modelLevel.{v, u} K)).lam rfl (double.{v, u} K Goal hG p))).f (K.refl p)
        ((TNat.{v, u} K Goal hG).num p 3))
      ((TNat.{v, u} K Goal hG).num p 6) := by
  have b : NRel p (K.refl p) (K.refl p) _ _ :=
    (glueFullPi (modelLevel.{v, u} K)).beta rfl (double.{v, u} K Goal hG p) (K.refl p)
      ((TNat.{v, u} K Goal hG).num p 3)
  exact b.trans (double_num.{v, u} K Goal hG p 3)

/-- **An instance of extensionality (`η`)**: the abstraction of the application of `λ n, succ n` is related to
`λ n, succ n`, since their values are related. -/
theorem eta_succ :
    ((modelCore.{v, u} K).S p).Eqv (natArrow.{v, u} K Goal hG p)
      ((glueFullPi (modelLevel.{v, u} K)).lam rfl
        ((glueFullPi (modelLevel.{v, u} K)).app rfl (lamSucc.{v, u} K Goal hG p)))
      (lamSucc.{v, u} K Goal hG p) :=
  (glueFullPi (modelLevel.{v, u} K)).ext rfl _ _ fun h y =>
    (glueFullPi (modelLevel.{v, u} K)).beta rfl
      ((glueFullPi (modelLevel.{v, u} K)).app rfl (lamSucc.{v, u} K Goal hG p)) h y

/-- **The product is not degenerate**: `λ n, succ n` and `λ n, double n` are related only where the empty sieve
covers (their values at `0` are `1` and `0`). -/
theorem lamSucc_ne_lamDouble
    (r : ((modelCore.{v, u} K).S p).Eqv (natArrow.{v, u} K Goal hG p) (lamSucc.{v, u} K Goal hG p)
      ((glueFullPi (modelLevel.{v, u} K)).lam rfl (double.{v, u} K Goal hG p))) : Bot p := by
  have R := (glueFullPi (modelLevel.{v, u} K)).app_related rfl (lamSucc.{v, u} K Goal hG p)
    ((glueFullPi (modelLevel.{v, u} K)).lam rfl (double.{v, u} K Goal hG p))
    (((modelCore.{v, u} K).S p).codeEq_refl _) (Related.of_eqv r) (K.refl p) ((TNat.{v, u} K Goal hG).num p 0)
    ((TNat.{v, u} K Goal hG).num p 0) (Related.refl _)
  have R' : NRel p (K.refl p) (K.refl p) _ _ := ((related_iff (A := gNat.{v, u} K p) (B := gNat.{v, u} K p) _ _).1 R).2
  have b1 : NRel p (K.refl p) (K.refl p) _ (gNum.{v, u} K p 1).val := beta_succ.{v, u} K Goal hG p 0
  have b2 : NRel p (K.refl p) (K.refl p) _ _ :=
    (glueFullPi (modelLevel.{v, u} K)).beta rfl (double.{v, u} K Goal hG p) (K.refl p)
      ((TNat.{v, u} K Goal hG).num p 0)
  have b3 : NRel p (K.refl p) (K.refl p) _ (gNum.{v, u} K p 0).val := double_num.{v, u} K Goal hG p 0
  exact ((num_eqv_iff.{v, u} K Goal hG p 1 0).1 ((NRel.symm b1).trans (R'.trans (b2.trans b3)))).elim
    (fun e => Nat.noConfusion e) id

end Pi

/-! ## 6. Dependent sums -/

section Sig

variable (K : BasePreorder.{v}) [Topology K] (Goal : Prop) (hG : ∀ p : K.P, Bot p → Goal) (p : K.P)

/-- The code `nat × nat` of the instance. -/
abbrev natPair : ((modelCore.{v, u} K).S p).U (max 1 (max 1 1)) :=
  (glueFullSig (modelLevel.{v, u} K)).sig rfl ((TNat.{v, u} K Goal hG).natC p) (natMotive.{v, u} K Goal hG p)

/-- The pair of two elements of the natural numbers. -/
abbrev mkPair (a b : GEl (gNat.{v, u} K p).code) : ((modelCore.{v, u} K).S p).El (natPair.{v, u} K Goal hG p) :=
  (glueFullSig (modelLevel.{v, u} K)).pair rfl (A := (TNat.{v, u} K Goal hG).natC p)
    (B := natMotive.{v, u} K Goal hG p) a b

/-- **The first projection of a pair.** -/
theorem fst_mkPair (a b : GEl (gNat.{v, u} K p).code) :
    ((modelCore.{v, u} K).S p).Eqv ((TNat.{v, u} K Goal hG).natC p)
      ((glueFullSig (modelLevel.{v, u} K)).fst rfl (mkPair.{v, u} K Goal hG p a b)) a :=
  (glueFullSig (modelLevel.{v, u} K)).fst_pair rfl (A := (TNat.{v, u} K Goal hG).natC p)
    (B := natMotive.{v, u} K Goal hG p) a b

/-- **The second projection of a pair.** -/
theorem snd_mkPair (a b : GEl (gNat.{v, u} K p).code) :
    ((modelCore.{v, u} K).S p).Eqv ((TNat.{v, u} K Goal hG).natC p)
      ((glueFullSig (modelLevel.{v, u} K)).snd rfl (mkPair.{v, u} K Goal hG p a b)) b :=
  ((related_iff (A := gNat.{v, u} K p) (B := gNat.{v, u} K p) _ _).1
    ((glueFullSig (modelLevel.{v, u} K)).snd_pair rfl (A := (TNat.{v, u} K Goal hG).natC p)
      (B := natMotive.{v, u} K Goal hG p) a b)).2

/-- The projections of the pair of the numerals `0` and `1` are the numerals `0` and `1`. -/
theorem fst_snd_num :
    ((modelCore.{v, u} K).S p).Eqv ((TNat.{v, u} K Goal hG).natC p)
      ((glueFullSig (modelLevel.{v, u} K)).fst rfl
        (mkPair.{v, u} K Goal hG p ((TNat.{v, u} K Goal hG).num p 0) ((TNat.{v, u} K Goal hG).num p 1)))
      ((TNat.{v, u} K Goal hG).num p 0) ∧
    ((modelCore.{v, u} K).S p).Eqv ((TNat.{v, u} K Goal hG).natC p)
      ((glueFullSig (modelLevel.{v, u} K)).snd rfl
        (mkPair.{v, u} K Goal hG p ((TNat.{v, u} K Goal hG).num p 0) ((TNat.{v, u} K Goal hG).num p 1)))
      ((TNat.{v, u} K Goal hG).num p 1) :=
  ⟨fst_mkPair.{v, u} K Goal hG p _ _, snd_mkPair.{v, u} K Goal hG p _ _⟩

/-- **Two pairs are related exactly when their components are**: from the congruence clauses of the projections and
of the pair at the identity arrow. -/
theorem mkPair_eqv_iff (a b a' b' : GEl (gNat.{v, u} K p).code) :
    ((modelCore.{v, u} K).S p).Eqv (natPair.{v, u} K Goal hG p) (mkPair.{v, u} K Goal hG p a b)
      (mkPair.{v, u} K Goal hG p a' b') ↔
      ((modelCore.{v, u} K).S p).Eqv ((TNat.{v, u} K Goal hG).natC p) a a' ∧
        ((modelCore.{v, u} K).S p).Eqv ((TNat.{v, u} K Goal hG).natC p) b b' := by
  have cA : CodeAlong (modelCore.{v, u} K) (K.refl p) ((TNat.{v, u} K Goal hG).natC p)
      ((TNat.{v, u} K Goal hG).natC p) := (modelCore.{v, u} K).resU_refl _
  have cB : FamilyAlong (modelCore.{v, u} K) (K.refl p) (natMotive.{v, u} K Goal hG p)
      (natMotive.{v, u} K Goal hG p) := fun {s} _ _ _ _ => ((modelCore.{v, u} K).S s).codeEq_refl _
  refine ⟨fun r => ?_, fun r => ?_⟩
  · have rx := (elAlong_iff (K.refl p) (A := natPair.{v, u} K Goal hG p) (A₁ := natPair.{v, u} K Goal hG p)
      (mkPair.{v, u} K Goal hG p a b) (mkPair.{v, u} K Goal hG p a' b')).2
      ((eqv_iff (A := natPair.{v, u} K Goal hG p) _ _).1 r)
    have F : NRel p (K.refl p) (K.refl p) _ _ :=
      ((elAlong_iff (K.refl p) (A := gNat.{v, u} K p) (A₁ := gNat.{v, u} K p) _ _).1
        ((glueFullSig (modelLevel.{v, u} K)).fst_along (K.refl p) rfl cA cB _ _ rx)).2
    have S : NRel p (K.refl p) (K.refl p) _ _ :=
      ((elAlong_iff (K.refl p) (A := gNat.{v, u} K p) (A₁ := gNat.{v, u} K p) _ _).1
        ((glueFullSig (modelLevel.{v, u} K)).snd_along (K.refl p) rfl cA cB _ _ rx)).2
    have f1 : NRel p (K.refl p) (K.refl p) _ a.val := fst_mkPair.{v, u} K Goal hG p a b
    have f2 : NRel p (K.refl p) (K.refl p) _ a'.val := fst_mkPair.{v, u} K Goal hG p a' b'
    have s1 : NRel p (K.refl p) (K.refl p) _ b.val := snd_mkPair.{v, u} K Goal hG p a b
    have s2 : NRel p (K.refl p) (K.refl p) _ b'.val := snd_mkPair.{v, u} K Goal hG p a' b'
    exact ⟨(NRel.symm f1).trans (F.trans f2), (NRel.symm s1).trans (S.trans s2)⟩
  · have ra : NRel p (K.refl p) (K.refl p) a.val a'.val := r.1
    have rb : NRel p (K.refl p) (K.refl p) b.val b'.val := r.2
    exact ((elAlong_iff (K.refl p) (A := natPair.{v, u} K Goal hG p) (A₁ := natPair.{v, u} K Goal hG p) _ _).1
      ((glueFullSig (modelLevel.{v, u} K)).pair_along (K.refl p) rfl cA cB a b a' b'
        ((elAlong_iff (K.refl p) (A := gNat.{v, u} K p) (A₁ := gNat.{v, u} K p) _ _).2 (natHRel ra))
        ((elAlong_iff (K.refl p) (A := gNat.{v, u} K p) (A₁ := gNat.{v, u} K p) _ _).2 (natHRel rb)))).2

/-- **The pairs `(0, 1)` and `(0, 2)` are related exactly where the empty sieve covers.** -/
theorem pair_zero_one_two :
    ((modelCore.{v, u} K).S p).Eqv (natPair.{v, u} K Goal hG p)
      (mkPair.{v, u} K Goal hG p ((TNat.{v, u} K Goal hG).num p 0) ((TNat.{v, u} K Goal hG).num p 1))
      (mkPair.{v, u} K Goal hG p ((TNat.{v, u} K Goal hG).num p 0) ((TNat.{v, u} K Goal hG).num p 2)) ↔ Bot p :=
  (mkPair_eqv_iff.{v, u} K Goal hG p _ _ _ _).trans
    ⟨fun H => ((num_eqv_iff.{v, u} K Goal hG p 1 2).1 H.2).elim
        (fun e => Nat.noConfusion e (fun e' => Nat.noConfusion e')) id,
      fun b => ⟨(num_eqv_iff.{v, u} K Goal hG p 0 0).2 (Or.inl rfl), (num_eqv_iff.{v, u} K Goal hG p 1 2).2 (Or.inr b)⟩⟩

end Sig

/-! ## 7. Quotients -/

section Quot

variable (K : BasePreorder.{v}) [Topology K] (Goal : Prop) (hG : ∀ p : K.P, Bot p → Goal) (p : K.P)

/-- The total relation on the natural numbers: its value is the true proposition. -/
def totalRel : KripkeRelation (modelCore.{v, u} K) ((TNat.{v, u} K Goal hG).natC p) where
  rel := fun {q} _ _ _ => topCode.{v, u} K (modelLevel.{v, u} K) q
  coh := fun {_ _} _ _ _ _ _ _ _ _ => GU.codeEq_of_iff _ _ fun _ _ => Iff.rfl

/-- The relation of equality on the natural numbers: its value is the equality of the instance. -/
def eqRel : KripkeRelation (modelCore.{v, u} K) ((TNat.{v, u} K Goal hG).natC p) where
  rel := fun h x y => (glueFullEq (modelLevel.{v, u} K)).eq
    ((modelCore.{v, u} K).resU h ((TNat.{v, u} K Goal hG).natC p)) x y
  coh := fun {_ _} h h' _ _ _ _ rx ry =>
    (glueFullEq (modelLevel.{v, u} K)).eq_along h' (A := (gNat.{v, u} K p).res h)
      (A₁ := (gNat.{v, u} K p).res (K.trans h' h)) rx ry

/-- **In the quotient by the total relation all classes are related** (`Quot.sound` of the instance). -/
theorem total_cls (a b : GEl (gNat.{v, u} K p).code) :
    ((modelCore.{v, u} K).S p).Eqv
      ((glueFullQuot (modelLevel.{v, u} K)).quot ((TNat.{v, u} K Goal hG).natC p) (totalRel.{v, u} K Goal hG p))
      (((glueFullQuot (modelLevel.{v, u} K)).cls ((TNat.{v, u} K Goal hG).natC p)
        (totalRel.{v, u} K Goal hG p)).f (K.refl p) a)
      (((glueFullQuot (modelLevel.{v, u} K)).cls ((TNat.{v, u} K Goal hG).natC p)
        (totalRel.{v, u} K Goal hG p)).f (K.refl p) b) :=
  (glueFullQuot (modelLevel.{v, u} K)).sound (totalRel.{v, u} K Goal hG p) (K.refl p) a b
    (topEl.{v, u} K (modelLevel.{v, u} K) p)

/-- The classes of the numerals `0` and `1` in the quotient by the total relation are related. -/
theorem total_cls_zero_one :
    ((modelCore.{v, u} K).S p).Eqv
      ((glueFullQuot (modelLevel.{v, u} K)).quot ((TNat.{v, u} K Goal hG).natC p) (totalRel.{v, u} K Goal hG p))
      (((glueFullQuot (modelLevel.{v, u} K)).cls ((TNat.{v, u} K Goal hG).natC p)
        (totalRel.{v, u} K Goal hG p)).f (K.refl p) ((TNat.{v, u} K Goal hG).num p 0))
      (((glueFullQuot (modelLevel.{v, u} K)).cls ((TNat.{v, u} K Goal hG).natC p)
        (totalRel.{v, u} K Goal hG p)).f (K.refl p) ((TNat.{v, u} K Goal hG).num p 1)) :=
  total_cls.{v, u} K Goal hG p _ _

/-- The identity of the natural numbers, as a function into the constant family. -/
def idNat : KripkeFunction (modelCore.{v, u} K) ((TNat.{v, u} K Goal hG).natC p) (natMotive.{v, u} K Goal hG p) where
  f := fun _ y => y
  resp := fun {_} _ {_ _} r => (hEqv_iff _ _ _).2 r
  nat := fun {_ _} _ _ _ => Related.hEqv (Related.cast _ _) _

/-- The lift of the identity to the quotient by equality. -/
def unCls : KripkeFunction (modelCore.{v, u} K)
    ((glueFullQuot (modelLevel.{v, u} K)).quot ((TNat.{v, u} K Goal hG).natC p) (eqRel.{v, u} K Goal hG p))
    (constFamily (modelCore.{v, u} K) _ ((TNat.{v, u} K Goal hG).natC p)) :=
  (glueFullQuot (modelLevel.{v, u} K)).lift (eqRel.{v, u} K Goal hG p) ((TNat.{v, u} K Goal hG).natC p)
    (idNat.{v, u} K Goal hG p) (fun _ _ _ e => (glueFullEq (modelLevel.{v, u} K)).eq_elim e)

/-- **The quotient by equality is effective**: two classes are related exactly when the elements are. The inverse
of the class map is the lift of the identity. -/
theorem eq_cls_iff (a b : GEl (gNat.{v, u} K p).code) :
    ((modelCore.{v, u} K).S p).Eqv
      ((glueFullQuot (modelLevel.{v, u} K)).quot ((TNat.{v, u} K Goal hG).natC p) (eqRel.{v, u} K Goal hG p))
      (((glueFullQuot (modelLevel.{v, u} K)).cls ((TNat.{v, u} K Goal hG).natC p)
        (eqRel.{v, u} K Goal hG p)).f (K.refl p) a)
      (((glueFullQuot (modelLevel.{v, u} K)).cls ((TNat.{v, u} K Goal hG).natC p)
        (eqRel.{v, u} K Goal hG p)).f (K.refl p) b) ↔
      ((modelCore.{v, u} K).S p).Eqv ((TNat.{v, u} K Goal hG).natC p) a b := by
  have c : ∀ x : GEl (gNat.{v, u} K p).code, NRel p (K.refl p) (K.refl p)
      ((unCls.{v, u} K Goal hG p).f (K.refl p) (((glueFullQuot (modelLevel.{v, u} K)).cls
        ((TNat.{v, u} K Goal hG).natC p) (eqRel.{v, u} K Goal hG p)).f (K.refl p) x)).val x.val :=
    fun x => (glueFullQuot (modelLevel.{v, u} K)).lift_cls (eqRel.{v, u} K Goal hG p)
      ((TNat.{v, u} K Goal hG).natC p) (idNat.{v, u} K Goal hG p)
      (fun _ _ _ e => (glueFullEq (modelLevel.{v, u} K)).eq_elim e) (K.refl p) x
  refine ⟨fun r => ?_, fun r => ?_⟩
  · have e : NRel p (K.refl p) (K.refl p) _ _ :=
      (hEqv_iff _ _ _).1 ((unCls.{v, u} K Goal hG p).resp (K.refl p) r)
    exact (NRel.symm (c a)).trans (e.trans (c b))
  · exact (glueFullQuot (modelLevel.{v, u} K)).sound (eqRel.{v, u} K Goal hG p) (K.refl p) a b
      ((glueFullEq (modelLevel.{v, u} K)).eq_intro r)

/-- **The classes of the numerals `0` and `1` in the quotient by equality are related exactly where the empty sieve
covers.** -/
theorem eq_cls_zero_one :
    ((modelCore.{v, u} K).S p).Eqv
      ((glueFullQuot (modelLevel.{v, u} K)).quot ((TNat.{v, u} K Goal hG).natC p) (eqRel.{v, u} K Goal hG p))
      (((glueFullQuot (modelLevel.{v, u} K)).cls ((TNat.{v, u} K Goal hG).natC p)
        (eqRel.{v, u} K Goal hG p)).f (K.refl p) ((TNat.{v, u} K Goal hG).num p 0))
      (((glueFullQuot (modelLevel.{v, u} K)).cls ((TNat.{v, u} K Goal hG).natC p)
        (eqRel.{v, u} K Goal hG p)).f (K.refl p) ((TNat.{v, u} K Goal hG).num p 1)) ↔ Bot p :=
  (eq_cls_iff.{v, u} K Goal hG p _ _).trans ((num_eqv_iff.{v, u} K Goal hG p 0 1).trans
    ⟨fun H => H.elim (fun e => Nat.noConfusion e) id, Or.inr⟩)

end Quot

/-! ## 8. Accessibility -/

section Acc

variable (K : BasePreorder.{v}) [Topology K] (Goal : Prop) (hG : ∀ p : K.P, Bot p → Goal) (p : K.P)

/-- The empty relation on the natural numbers: its value is the false proposition. -/
def emptyRel : KripkeRelation (modelCore.{v, u} K) ((TNat.{v, u} K Goal hG).natC p) where
  rel := fun {q} _ _ _ => (glueFullEmpty (modelLevel.{v, u} K)).empty q 0
  coh := fun {_ _} _ h' _ _ _ _ _ _ => (glueFullEmpty (modelLevel.{v, u} K)).empty_along h' 0

/-- **For the empty relation every element is accessible**, at every later stage (the introduction rule of the
instance; there are no predecessors). -/
def emptyRel_acc {q : K.P} (h : K.le q p)
    (x : ((modelCore.{v, u} K).S q).El ((modelCore.{v, u} K).resU h ((TNat.{v, u} K Goal hG).natC p))) :
    ((modelCore.{v, u} K).S q).El
      (((glueAccProp (modelLevel.{v, u} K)).acc ((TNat.{v, u} K Goal hG).natC p)
        (emptyRel.{v, u} K Goal hG p)).fam h x) :=
  (glueAccProp (modelLevel.{v, u} K)).intro (emptyRel.{v, u} K Goal hG p) h x
    (fun _ _ r => (glueFullEmpty (modelLevel.{v, u} K)).absurd _ r)

/-- The numeral `0` is accessible for the empty relation. -/
theorem emptyRel_acc_zero :
    Nonempty (((modelCore.{v, u} K).S p).El
      (((glueAccProp (modelLevel.{v, u} K)).acc ((TNat.{v, u} K Goal hG).natC p)
        (emptyRel.{v, u} K Goal hG p)).fam (K.refl p) ((TNat.{v, u} K Goal hG).num p 0))) :=
  ⟨emptyRel_acc.{v, u} K Goal hG p (K.refl p) ((TNat.{v, u} K Goal hG).num p 0)⟩

/-- The constant family of the false proposition over the natural numbers. -/
abbrev falseFam : KripkeFamily (modelCore.{v, u} K) ((TNat.{v, u} K Goal hG).natC p) 0 :=
  constFamily (modelCore.{v, u} K) ((TNat.{v, u} K Goal hG).natC p) ((glueFullEmpty (modelLevel.{v, u} K)).empty p 0)

/-- **For the total relation an element is accessible only where the empty sieve covers**: by the induction
principle of the instance into the false proposition (every element is its own predecessor). -/
theorem totalRel_acc_iff (a : GEl (gNat.{v, u} K p).code) :
    Nonempty (((modelCore.{v, u} K).S p).El
      (((glueAccProp (modelLevel.{v, u} K)).acc ((TNat.{v, u} K Goal hG).natC p)
        (totalRel.{v, u} K Goal hG p)).fam (K.refl p) a)) ↔ Bot p :=
  ⟨fun ⟨e⟩ => bot_of_empty (ℓ := 0)
      ((glueAccProp (modelLevel.{v, u} K)).accInd (totalRel.{v, u} K Goal hG p) (falseFam.{v, u} K Goal hG p)
        (fun {q} _ x IH => IH (K.refl q) x (topEl.{v, u} K (modelLevel.{v, u} K) q)) (K.refl p) a e),
    fun b => ⟨(glueFullEmpty (modelLevel.{v, u} K)).absurd (ℓ := 0) _ ((botProp.{v, u} p).elem b)⟩⟩

/-- The numeral `0` is accessible for the total relation only where the empty sieve covers. -/
theorem totalRel_acc_zero :
    Nonempty (((modelCore.{v, u} K).S p).El
      (((glueAccProp (modelLevel.{v, u} K)).acc ((TNat.{v, u} K Goal hG).natC p)
        (totalRel.{v, u} K Goal hG p)).fam (K.refl p) ((TNat.{v, u} K Goal hG).num p 0))) ↔ Bot p :=
  totalRel_acc_iff.{v, u} K Goal hG p _

end Acc

/-! ## 9. The recursor of the natural numbers into the universe of propositions -/

section LargeElim

variable (K : BasePreorder.{v}) [Topology K] (Goal : Prop) (hG : ∀ p : K.P, Bot p → Goal) (p : K.P)

/-- The universe of propositions of the instance, a code of level `1`. -/
abbrev omegaU : ((modelCore.{v, u} K).S p).U 1 :=
  (glueFullUniv.{v, u} K).univ p 0 (Nat.lt_succ_self 0)

/-- The constant motive of the universe of propositions over the natural numbers. -/
abbrev omegaMotive : KripkeFamily (modelCore.{v, u} K) ((TNat.{v, u} K Goal hG).natC p) 1 :=
  constFamily (modelCore.{v, u} K) ((TNat.{v, u} K Goal hG).natC p) (omegaU.{v, u} K p)

/-- The step with the constant value "false". -/
def isZeroStep :
    StepSection (modelCore.{v, u} K) (omegaMotive.{v, u} K Goal hG p) ((TNat.{v, u} K Goal hG).succ p) where
  f := fun {q} _ _ _ => (glueFullUniv.{v, u} K).univIn (Nat.lt_succ_self 0)
    ((glueFullEmpty (modelLevel.{v, u} K)).empty q 0)
  coh := fun {q s} _ h' _ _ _ _ _ _ =>
    (elAlong_iff h' (A := omegaU.{v, u} K q) (A₁ := omegaU.{v, u} K s) _ _).2
      ⟨True.intro, (GU.eq_iff_holds (omegaOut (omegaIn (emptyCode (modelLevel.{v, u} K) q 0)))
        (omegaOut (omegaIn (emptyCode (modelLevel.{v, u} K) s 0))) s h' (K.refl s)).2
        (Loc.unit fun _ _ => Iff.rfl)⟩

/-- **The predicate "is zero"**, by the recursor of the instance into the universe of propositions: "true" at zero
and "false" at a successor. -/
def isZero : KripkeFunction (modelCore.{v, u} K) ((TNat.{v, u} K Goal hG).natC p)
    (omegaMotive.{v, u} K Goal hG p) :=
  (TNat.{v, u} K Goal hG).natRec (omegaMotive.{v, u} K Goal hG p)
    ((glueFullUniv.{v, u} K).univIn (Nat.lt_succ_self 0) (topCode.{v, u} K (modelLevel.{v, u} K) p))
    (isZeroStep.{v, u} K Goal hG p)

/-- **The proposition "the numeral `0` is zero" has a proof.** -/
theorem isZero_zero :
    Nonempty (((modelCore.{v, u} K).S p).El ((glueFullUniv.{v, u} K).univOut (Nat.lt_succ_self 0)
      ((isZero.{v, u} K Goal hG p).f (K.refl p) ((TNat.{v, u} K Goal hG).num p 0)))) := by
  have e0 := (related_iff (A := omegaU.{v, u} K p) (B := omegaU.{v, u} K p) _ _).1
    ((TNat.{v, u} K Goal hG).natRec_zero (omegaMotive.{v, u} K Goal hG p)
      ((glueFullUniv.{v, u} K).univIn (Nat.lt_succ_self 0) (topCode.{v, u} K (modelLevel.{v, u} K) p))
      (isZeroStep.{v, u} K Goal hG p) (K.refl p))
  have a : NRel p (K.refl p) (K.refl p) (gResEl (K.refl p) (gNum.{v, u} K p 0)).val (gNum.{v, u} K p 0).val :=
    (gResEl_hrel (K.refl p) (gNum.{v, u} K p 0)).symm.2
  have b : ((modelCore.{v, u} K).S p).Eqv (omegaU.{v, u} K p)
      ((isZero.{v, u} K Goal hG p).f (K.refl p) (gResEl (K.refl p) (gNum.{v, u} K p 0)))
      ((isZero.{v, u} K Goal hG p).f (K.refl p) (gNum.{v, u} K p 0)) :=
    (hEqv_iff _ _ _).1 ((isZero.{v, u} K Goal hG p).resp (K.refl p)
      (y := gResEl (K.refl p) (gNum.{v, u} K p 0)) (y' := gNum.{v, u} K p 0) a)
  have c : ((modelCore.{v, u} K).S p).Eqv (omegaU.{v, u} K p)
      ((isZero.{v, u} K Goal hG p).f (K.refl p) (gResEl (K.refl p) (gNum.{v, u} K p 0)))
      (gResEl (K.refl p) (omegaIn (topCode.{v, u} K (modelLevel.{v, u} K) p))) := e0.2
  have d : ((modelCore.{v, u} K).S p).Eqv (omegaU.{v, u} K p)
      (gResEl (K.refl p) (omegaIn (topCode.{v, u} K (modelLevel.{v, u} K) p)))
      (omegaIn (topCode.{v, u} K (modelLevel.{v, u} K) p)) :=
    (gResEl_hrel (K.refl p) (omegaIn (topCode.{v, u} K (modelLevel.{v, u} K) p))).symm.2
  have r := ((modelCore.{v, u} K).S p).eqv_trans (((modelCore.{v, u} K).S p).eqv_symm b)
    (((modelCore.{v, u} K).S p).eqv_trans c d)
  have ce := (omega_eqv _ _).1 r
  exact ⟨GU.proof _ ((GU.holds_iff_of_eq _ _ p (K.refl p) (K.refl p) ce).2 True.intro)⟩

/-- **The proposition "the numeral `k + 1` is zero" has a proof exactly where the empty sieve covers.** -/
theorem isZero_succ (k : Nat) :
    Nonempty (((modelCore.{v, u} K).S p).El ((glueFullUniv.{v, u} K).univOut (Nat.lt_succ_self 0)
      ((isZero.{v, u} K Goal hG p).f (K.refl p) ((TNat.{v, u} K Goal hG).num p (k + 1))))) ↔ Bot p := by
  have s1 : NRel p (K.refl p) (K.refl p) (gNum.{v, u} K p (k + 1)).val
      ((gSucc.{v, u} K p).f (K.refl p) (gNum.{v, u} K p k)).val :=
    NRel.symm (succ_num.{v, u} K Goal hG p k)
  have b : ((modelCore.{v, u} K).S p).Eqv (omegaU.{v, u} K p)
      ((isZero.{v, u} K Goal hG p).f (K.refl p) (gNum.{v, u} K p (k + 1)))
      ((isZero.{v, u} K Goal hG p).f (K.refl p) ((gSucc.{v, u} K p).f (K.refl p) (gNum.{v, u} K p k))) :=
    (hEqv_iff _ _ _).1 ((isZero.{v, u} K Goal hG p).resp (K.refl p) s1)
  have c : ((modelCore.{v, u} K).S p).Eqv (omegaU.{v, u} K p)
      ((isZero.{v, u} K Goal hG p).f (K.refl p) ((gSucc.{v, u} K p).f (K.refl p) (gNum.{v, u} K p k)))
      (omegaIn (emptyCode (modelLevel.{v, u} K) p 0)) :=
    (TNat.{v, u} K Goal hG).natRec_succ (omegaMotive.{v, u} K Goal hG p)
      ((glueFullUniv.{v, u} K).univIn (Nat.lt_succ_self 0) (topCode.{v, u} K (modelLevel.{v, u} K) p))
      (isZeroStep.{v, u} K Goal hG p) (K.refl p) (gNum.{v, u} K p k)
  have ce := (omega_eqv _ _).1 (((modelCore.{v, u} K).S p).eqv_trans b c)
  have E := GU.holds_iff_of_eq _ _ p (K.refl p) (K.refl p) ce
  exact ⟨fun ⟨x⟩ => E.1 (GU.holds_of_el _ x), fun H => ⟨GU.proof _ (E.2 H)⟩⟩

end LargeElim

end SheafModel.GlueTests
