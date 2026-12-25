/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.PresheafFull

/-!
# Tests of the presheaf model

Statements about the actual structures of the presheaf model (`presheafNat`, `presheafPi`, `presheafSig`,
`presheafSum`, `presheafUnit`, `presheafEq`, `presheafUniv`, `presheafQuot`, `presheafW`, `presheafAcc`,
`presheafEmpty`), chosen so that they fail in a degenerate model: computations with a known value, and negative
statements (two elements are not related, a code has no element, two codes are not equal).

Most statements are proved over every preorder and then stated at two preorders: `point`, with one stage, and
`twoStage`, the stages `false ≤ true`. The W-type that is tested is the type of the natural numbers as a W-type:
one index, two shapes, no position over the first shape and one position over the second one.
-/

set_option autoImplicit false

namespace SheafModel

namespace PresheafTests

open Sheaf Sheaf.Code TypeTheory PresheafModel

/-! ## The two preorders -/

/-- The preorder with two stages, `false ≤ true`: the stage `false` is later than `true`. -/
def twoStage : BasePreorder.{0} where
  P := Bool
  le := fun q p => q = true → p = true
  refl := fun _ h => h
  trans := fun h h' e => h' (h e)

/-- The preorder with one stage, lifted. -/
abbrev K1 : BasePreorder.{1} := BasePreorder.lift point.{0}

/-- The preorder with two stages, lifted. -/
abbrev K2 : BasePreorder.{1} := BasePreorder.lift twoStage

/-- The stage of `K1`. -/
abbrev pt : K1.P := here

/-- The first stage of `K2`. -/
abbrev early : K2.P := ⟨true⟩

/-- The later stage of `K2`. -/
abbrev late : K2.P := ⟨false⟩

/-- The later stage is below the first one. -/
theorem late_le : K2.le late early := fun _ => rfl

/-- The first stage is not below the later one. -/
theorem not_early_le : ¬ K2.le early late := fun h => Bool.noConfusion (h rfl)

/-! ## Lemmas over any setoid model -/

/-- A code equal to a code whose elements are all related has all its elements related. -/
theorem eqv_of_codeEq (S : SetoidCore.{1}) {ℓ : Nat} {A B : S.U ℓ} (c : S.CodeEq A B)
    (H : ∀ x y : S.El B, S.Eqv B x y) (x y : S.El A) : S.Eqv A x y :=
  have c' : S.CodeEq B A := (S.codeEq_equiv ℓ).symm c
  have back : ∀ z : S.El A, S.Eqv A (S.cast c' (S.cast c z)) z := fun z =>
    S.eqv_trans (S.cast_trans c c' (S.codeEq_refl A) z) (S.cast_refl _ z)
  S.eqv_trans (S.eqv_symm (back x)) (S.eqv_trans (S.cast_eqv c' (H (S.cast c x) (S.cast c y))) (back y))

section Any

variable (K : BasePreorder.{1})

/-- The core. -/
noncomputable abbrev C : KripkeCore.{1, 1} K := presheafCore K

/-- The natural numbers, with `False` as the consequence of two related numerals of different value. -/
noncomputable abbrev N : FullNat False (C K) := presheafNat False K

variable {K}

/-- The numeral `k` at a later stage, as an element of the restriction of the code of the natural numbers. -/
noncomputable def numAt {p q : K.P} (h : K.le q p) (k : Nat) : ((C K).S q).El ((C K).resU h ((N K).natC p)) :=
  (N K).num q k

/-- Numerals of equal values are related. -/
theorem ofNat_related {s : K.P} {k k' : Nat} (e : k = k') :
    Related (stage K s) (A := natC s) (B := natC s) (ofNat s k) (ofNat s k') :=
  (natRelated_iff (s := s) (ofNat s k) (ofNat s k')).mpr e

/-- A function of the natural numbers, as a function of the model: it is applied to the value. -/
noncomputable def natFun (g : Nat → Nat) (p : K.P) :
    KripkeFunction (C K) ((N K).natC p) (constFamily (C K) ((N K).natC p) ((N K).natC p)) where
  f := fun {q} _ y => ofNat q (g (val (s := q) y))
  resp := fun {q} _ {_ _} r => Related.hEqv (ofNat_related (congrArg g (natEqv_val (s := q) r))) _
  nat := fun {_ s} h h' y =>
    Related.hEqv (ofNat_related (congrArg g
      ((natRelated_iff (s := s) _ _).mp (Related.cast ((presheafCore K).resU_trans h h' (natC p))
        ((presheafCore K).resEl h' y))))) _

/-- The value of an element of the natural numbers at the stage, seen in the restriction along the identity. -/
theorem val_atR {p : K.P} (x : NatEl K p) : val (s := p) (atR (C K) (A := natC p) x) = val x :=
  ((natRelated_iff (s := p) x _).mp (atR_related x)).symm

/-- Two elements of the natural numbers with different values are not related. -/
theorem not_related_of_ne {p : K.P} {k k' : Nat} (hk : k ≠ k') :
    ¬ ((C K).S p).Eqv ((N K).natC p) ((N K).num p k) ((N K).num p k') :=
  fun r => (N K).num_inj p k k' r hk

/-! ## The natural numbers -/

/-- The step of the addition: the successor of the value. -/
noncomputable def addStep (p : K.P) :
    StepSection (C K) (constFamily (C K) ((N K).natC p) ((N K).natC p)) ((N K).succ p) where
  f := fun {_} h _ m => ((N K).succ p).f h m
  coh := fun {_ s} _ _ _ _ _ _ _ rm =>
    ofNat_related (congrArg (fun k => k + 1) ((natRelated_iff (s := s) _ _).mp rm))

/-- **Addition** `m + ·`, by the recursor of the natural numbers with the constant motive. -/
noncomputable def add (p : K.P) (m : Nat) :
    KripkeFunction (C K) ((N K).natC p) (constFamily (C K) ((N K).natC p) ((N K).natC p)) :=
  (N K).natRec (constFamily (C K) ((N K).natC p) ((N K).natC p)) ((N K).num p m) (addStep p)

/-- The recursion of the addition at a value. -/
theorem add_rec (p : K.P) (m : Nat) {q : K.P} (h : K.le q p) : ∀ k : Nat,
    Related (stage K q) (ℓ := 1) (B := natC q)
      (recAux (constFamily (C K) (natC p) (natC p)) (ofNat p m) (addStep p) h k) (ofNat q (m + k))
  | 0 => Related.trans (Related.symm (Related.cast _ _)) (ofNat_related (s := q) rfl)
  | k + 1 => ofNat_related (congrArg (fun k => k + 1) ((natRelated_iff (s := q) _ _).mp (add_rec p m h k)))

/-- **The addition computes**: at an element of value `k` the value is `m + k`, at every later stage. -/
theorem test_add_val (p : K.P) (m : Nat) {q : K.P} (h : K.le q p)
    (y : ((C K).S q).El ((C K).resU h ((N K).natC p))) :
    Related ((C K).S q) ((add p m).f h y) ((N K).num q (m + val (s := q) y)) :=
  add_rec p m h (val (s := q) y)

/-- The addition at a numeral of the stage itself. -/
theorem test_add (p : K.P) (m k : Nat) :
    Related ((C K).S p) ((add p m).f (K.refl p) (atR (C K) ((N K).num p k))) ((N K).num p (m + k)) :=
  Related.trans (test_add_val p m (K.refl p) _) (ofNat_related (congrArg (fun k => m + k) (val_atR (ofNat p k))))

/-- The addition at a numeral of a later stage. -/
theorem test_add_later (p : K.P) (m k : Nat) {q : K.P} (h : K.le q p) :
    Related ((C K).S q) ((add p m).f h (numAt h k)) ((N K).num q (m + k)) :=
  test_add_val p m h (numAt h k)

/-- Zero and one are not related. -/
theorem test_zero_ne_one (p : K.P) : ¬ ((C K).S p).Eqv ((N K).natC p) ((N K).num p 0) ((N K).num p 1) :=
  not_related_of_ne (fun e => Nat.noConfusion e)

/-- **The natural numbers are not the unit type.** -/
theorem test_nat_ne_unit (p : K.P) :
    ¬ ((C K).S p).CodeEq ((N K).natC p) ((presheafUnit K).unit p (Nat.le_refl 1)) :=
  fun c => test_zero_ne_one p
    (eqv_of_codeEq ((C K).S p) c ((presheafUnit K).unit_eqv (Nat.le_refl 1)) _ _)

/-! ## Equality and the empty type -/

/-- The equality of a numeral with itself has an element. -/
theorem test_eq_refl (p : K.P) (k : Nat) :
    Nonempty (((C K).S p).El ((presheafEq K).eq ((N K).natC p) ((N K).num p k) ((N K).num p k))) :=
  ⟨(presheafEq K).eq_intro (((C K).S p).eqv_refl _ _)⟩

/-- **The equality of two numerals of different value has no element.** -/
theorem test_eq_ne (p : K.P) {k k' : Nat} (hk : k ≠ k') :
    ((C K).S p).El ((presheafEq K).eq ((N K).natC p) ((N K).num p k) ((N K).num p k')) → False :=
  fun t => not_related_of_ne hk ((presheafEq K).eq_elim t)

/-- **The empty code has no element**, at every stage and level: by its eliminator, an element gives an element of
the equality of zero and one. -/
theorem test_empty (p : K.P) (ℓ : Nat) : ((C K).S p).El ((presheafEmpty K).empty p ℓ) → False :=
  fun x => test_eq_ne p (k := 0) (k' := 1) (fun e => Nat.noConfusion e) ((presheafEmpty K).absurd _ x)

/-- A code with an element is not equal to a code without one. -/
theorem not_codeEq_of_el {p : K.P} {ℓ : Nat} {A B : ((C K).S p).U ℓ} (x : ((C K).S p).El A)
    (nb : ((C K).S p).El B → False) : ¬ ((C K).S p).CodeEq A B :=
  fun c => nb (((C K).S p).cast c x)

/-- The unit type is not the empty type. -/
theorem test_unit_ne_empty (p : K.P) :
    ¬ ((C K).S p).CodeEq ((presheafUnit K).unit p (Nat.le_refl 1)) ((presheafEmpty K).empty p 1) :=
  not_codeEq_of_el ((presheafUnit K).star p (Nat.le_refl 1)) (test_empty p 1)

/-! ## Sums -/

/-- The sum of the natural numbers and the unit type. -/
noncomputable abbrev natOrUnit (p : K.P) : ((C K).S p).U 1 :=
  (presheafSum K).sum (Nat.le_refl 1) ((N K).natC p) ((presheafUnit K).unit p (Nat.le_refl 1))

/-- The left injection. -/
noncomputable abbrev inlN (p : K.P) :
    KripkeFunction (C K) ((N K).natC p) (constFamily (C K) ((N K).natC p) (natOrUnit p)) :=
  (presheafSum K).inl (Nat.le_refl 1) ((N K).natC p) ((presheafUnit K).unit p (Nat.le_refl 1))

/-- The right injection. -/
noncomputable abbrev inrN (p : K.P) :
    KripkeFunction (C K) ((presheafUnit K).unit p (Nat.le_refl 1))
      (constFamily (C K) ((presheafUnit K).unit p (Nat.le_refl 1)) (natOrUnit p)) :=
  (presheafSum K).inr (Nat.le_refl 1) ((N K).natC p) ((presheafUnit K).unit p (Nat.le_refl 1))

/-- The left branch of a case analysis into the natural numbers: a function of the value. -/
noncomputable def leftBranch (p : K.P) (g : Nat → Nat) :
    KripkeSection (C K) ((N K).natC p)
      (fun h a => (constFamily (C K) (natOrUnit p) ((N K).natC p)).fam h ((inlN p).f h a)) where
  f := fun {q} _ a => ofNat q (g (val (s := q) a))
  coh := fun {_ s} _ _ _ _ r => ofNat_related (congrArg g ((natRelated_iff (s := s) _ _).mp r))

/-- The right branch of a case analysis into the natural numbers: a numeral. -/
noncomputable def rightBranch (p : K.P) (c : Nat) :
    KripkeSection (C K) ((presheafUnit K).unit p (Nat.le_refl 1))
      (fun h b => (constFamily (C K) (natOrUnit p) ((N K).natC p)).fam h ((inrN p).f h b)) where
  f := fun {q} _ _ => ofNat q c
  coh := fun {_ _} _ _ _ _ _ => ofNat_related rfl

/-- The case analysis with the two branches. -/
noncomputable def caseFun (p : K.P) (g : Nat → Nat) (c : Nat) :
    KripkeFunction (C K) (natOrUnit p) (constFamily (C K) (natOrUnit p) ((N K).natC p)) :=
  (presheafSum K).sumRec (Nat.le_refl 1) (constFamily (C K) (natOrUnit p) ((N K).natC p)) (leftBranch p g)
    (rightBranch p c)

/-- **The case analysis at a left injection** is the left branch. -/
theorem test_case_inl (p : K.P) (g : Nat → Nat) (c k : Nat) {q : K.P} (h : K.le q p) :
    Related ((C K).S q) ((caseFun p g c).f h ((inlN p).f h (numAt h k))) ((N K).num q (g k)) :=
  Related.of_eqv ((presheafSum K).sumRec_inl (Nat.le_refl 1) _ (leftBranch p g) (rightBranch p c) h (numAt h k))

/-- **The case analysis at a right injection** is the right branch. -/
theorem test_case_inr (p : K.P) (g : Nat → Nat) (c : Nat) {q : K.P} (h : K.le q p)
    (b : ((C K).S q).El ((C K).resU h ((presheafUnit K).unit p (Nat.le_refl 1)))) :
    Related ((C K).S q) ((caseFun p g c).f h ((inrN p).f h b)) ((N K).num q c) :=
  Related.of_eqv ((presheafSum K).sumRec_inr (Nat.le_refl 1) _ (leftBranch p g) (rightBranch p c) h b)

/-- **A left injection is not related to a right injection.** -/
theorem test_inl_ne_inr (p : K.P) {q : K.P} (h : K.le q p) (a : ((C K).S q).El ((C K).resU h ((N K).natC p)))
    (b : ((C K).S q).El ((C K).resU h ((presheafUnit K).unit p (Nat.le_refl 1)))) :
    ¬ ((C K).S q).Eqv ((C K).resU h (natOrUnit p)) ((inlN p).f h a) ((inrN p).f h b) :=
  fun r =>
    have R : Related ((C K).S q) ((caseFun p (fun _ => 0) 1).f h ((inlN p).f h a))
        ((caseFun p (fun _ => 0) 1).f h ((inrN p).f h b)) := ⟨_, (caseFun p (fun _ => 0) 1).resp h r⟩
    have R' : Related ((C K).S q) ((N K).num q 0) ((N K).num q 1) :=
      Related.trans (Related.symm (Related.of_eqv
          ((presheafSum K).sumRec_inl (Nat.le_refl 1) _ (leftBranch p (fun _ => 0)) (rightBranch p 1) h a)))
        (Related.trans R (test_case_inr p (fun _ => 0) 1 h b))
    test_zero_ne_one q (Related.eqv R')

/-! ## Dependent sums -/

/-- The level of the pairs of natural numbers. -/
theorem sigLevel : 1 = max 1 (max 1 1) := rfl

/-- The code of the pairs of natural numbers. -/
noncomputable abbrev natPairs (p : K.P) : ((C K).S p).U 1 :=
  (presheafSigK K).sig sigLevel ((N K).natC p) (constFamily (C K) ((N K).natC p) ((N K).natC p))

/-- The pair of two numerals. -/
noncomputable def pairN (p : K.P) (a b : Nat) : ((C K).S p).El (natPairs p) :=
  (presheafSigK K).pair sigLevel (B := constFamily (C K) ((N K).natC p) ((N K).natC p)) ((N K).num p a)
    ((N K).num p b)

/-- **The first projection of a pair.** -/
theorem test_fst (p : K.P) (a b : Nat) :
    ((C K).S p).Eqv ((N K).natC p) ((presheafSigK K).fst sigLevel (pairN p a b)) ((N K).num p a) :=
  (presheafSigK K).fst_pair sigLevel _ _

/-- **The second projection of a pair.** -/
theorem test_snd (p : K.P) (a b : Nat) :
    Related ((C K).S p) ((presheafSigK K).snd sigLevel (pairN p a b)) ((N K).num p b) :=
  (presheafSigK K).snd_pair sigLevel (B := constFamily (C K) ((N K).natC p) ((N K).natC p)) ((N K).num p a)
    ((N K).num p b)

/-- The constant family of the natural numbers is related to itself along the identity. -/
theorem constNat_along (p : K.P) :
    FamilyAlong (C K) (K.refl p) (constFamily (C K) ((N K).natC p) ((N K).natC p))
      (constFamily (C K) ((N K).natC p) ((N K).natC p)) :=
  fun _ _ _ r => (constFamily (C K) ((N K).natC p) ((N K).natC p)).resp_related _ _ r

/-- **Pairs with different first components are not related.** -/
theorem test_pair_ne_fst (p : K.P) {a a' : Nat} (b b' : Nat) (ha : a ≠ a') :
    ¬ ((C K).S p).Eqv (natPairs p) (pairN p a b) (pairN p a' b') :=
  fun r =>
    have R := related_of_elAlong_refl (C K) ((presheafSigK K).fst_along (K.refl p) sigLevel
      ((C K).resU_refl ((N K).natC p)) (constNat_along p) (pairN p a b) (pairN p a' b')
      (elAlong_refl (C K) (Related.of_eqv r)))
    not_related_of_ne ha (Related.eqv (Related.trans (Related.symm (Related.of_eqv (test_fst p a b)))
      (Related.trans R (Related.of_eqv (test_fst p a' b')))))

/-- **Pairs with different second components are not related.** -/
theorem test_pair_ne_snd (p : K.P) (a a' : Nat) {b b' : Nat} (hb : b ≠ b') :
    ¬ ((C K).S p).Eqv (natPairs p) (pairN p a b) (pairN p a' b') :=
  fun r =>
    have R := related_of_elAlong_refl (C K) ((presheafSigK K).snd_along (K.refl p) sigLevel
      ((C K).resU_refl ((N K).natC p)) (constNat_along p) (pairN p a b) (pairN p a' b')
      (elAlong_refl (C K) (Related.of_eqv r)))
    not_related_of_ne hb (Related.eqv (Related.trans (Related.symm (test_snd p a b))
      (Related.trans R (test_snd p a' b'))))

/-! ## Propositions -/

/-- The sieve of all the stages: the true proposition. -/
def topSieve (K : BasePreorder.{1}) (p : K.P) : Sieve K p := ⟨fun _ _ => True, fun _ _ _ _ a => a⟩

/-- The element of the true proposition. -/
def topEl (p : K.P) : ((C K).S p).El (ℓ := 0) (topSieve K p) := sieveEl (S := topSieve K p) trivial

/-- **Two true propositions are equal codes**, by the extensionality of propositions. -/
theorem test_prop_ext (p : K.P) (k : Nat) :
    ((C K).S p).CodeEq (ℓ := 0) (topSieve K p)
      ((presheafEq K).eq ((N K).natC p) ((N K).num p k) ((N K).num p k)) :=
  presheaf_prop_ext K
    (fun h _ => (C K).resEl h ((presheafEq K).eq_intro (((C K).S p).eqv_refl _ ((N K).num p k))))
    (fun h _ => (C K).resEl h (topEl p))

/-- **A true and a false proposition are not equal codes.** -/
theorem test_prop_ne (p : K.P) {k k' : Nat} (hk : k ≠ k') :
    ¬ ((C K).S p).CodeEq (ℓ := 0) (topSieve K p)
      ((presheafEq K).eq ((N K).natC p) ((N K).num p k) ((N K).num p k')) :=
  not_codeEq_of_el (topEl p) (test_eq_ne p hk)

/-! ## Accessibility -/

/-- A relation of the natural numbers, as a relation of the model: it holds at every stage or at none. -/
noncomputable def natRel (r : Nat → Nat → Prop) (p : K.P) : KripkeRelation (C K) ((N K).natC p) where
  rel := fun {q} _ x y => (⟨fun _ _ => r (val (s := q) x) (val (s := q) y), fun _ _ _ _ a => a⟩ : Sieve K q)
  coh := fun {_ s} _ _ _ _ _ _ rx ry =>
    (sieveCode_rel (K.refl s) _ _).mpr fun _ _ =>
      have ex := (natRelated_iff (s := s) _ _).mp rx
      have ey := (natRelated_iff (s := s) _ _).mp ry
      ⟨fun a => ex ▸ ey ▸ a, fun a => ex.symm ▸ ey.symm ▸ a⟩

/-- The value of the restriction of an element of the natural numbers. -/
theorem val_resR {p q s : K.P} (h : K.le q p) (h' : K.le s q)
    (x : ((C K).S q).El ((C K).resU h ((N K).natC p))) :
    val (s := s) (resR (C K) h h' x) = val (s := q) x :=
  ((natRelated_iff (s := s) _ _).mp
    (Related.cast ((C K).resU_trans h h' (natC p)) ((C K).resEl h' x))).symm

/-- The order of the natural numbers. -/
noncomputable abbrev ltRel (p : K.P) : KripkeRelation (C K) ((N K).natC p) := natRel (fun a b => a < b) p

/-- An element of the proposition that an element is below the restriction of another one. -/
noncomputable def ltEl {p q s : K.P} (h : K.le q p) (h' : K.le s q) (x : ((C K).S q).El ((C K).resU h ((N K).natC p)))
    (y : ((C K).S s).El ((C K).resU (K.trans h' h) ((N K).natC p))) (lt : val (s := s) y < val (s := q) x) :
    ((C K).S s).El ((ltRel p).rel (K.trans h' h) y (resR (C K) h h' x)) :=
  sieveEl (S := (ltRel p).rel (K.trans h' h) y (resR (C K) h h' x))
    (Nat.lt_of_lt_of_eq lt (val_resR h h' x).symm)

/-- Every element of value below `k` is accessible for the order. -/
noncomputable def accLt (p : K.P) : (k : Nat) → {q : K.P} → (h : K.le q p) →
    (x : ((C K).S q).El ((C K).resU h ((N K).natC p))) → val (s := q) x < k →
    ((C K).S q).El (((presheafAcc K).acc ((N K).natC p) (ltRel p)).fam h x)
  | 0, _, _, _, hx => absurd hx (Nat.not_lt_zero _)
  | k + 1, _, h, x, hx => (presheafAcc K).intro (ltRel p) h x (fun {_} h' y r =>
      accLt p k (K.trans h' h) y
        (Nat.lt_of_lt_of_le
          (Nat.lt_of_lt_of_eq (sieveEl_proof (S := (ltRel p).rel (K.trans h' h) y (resR (C K) h h' x)) r)
            (val_resR h h' x))
          (Nat.le_of_lt_succ hx)))

/-- **Every numeral is accessible for the order.** -/
theorem test_acc (p : K.P) (k : Nat) {q : K.P} (h : K.le q p) :
    Nonempty (((C K).S q).El (((presheafAcc K).acc ((N K).natC p) (ltRel p)).fam h (numAt h k))) :=
  ⟨accLt p (k + 1) h (numAt h k) (Nat.lt_succ_self k)⟩

/-- The induction hypotheses given by the recursor itself. -/
noncomputable def hypsRec {p : K.P} {ℓ ℓ' : Nat} {A : ((C K).S p).U ℓ} (R : KripkeRelation (C K) A)
    (M : KripkeMotive (C K) ((presheafAcc K).acc A R) ℓ') (g : AccStep (C K) (presheafAcc K).toAccFamily R M)
    {q : K.P} (h : K.le q p) (x : ((C K).S q).El ((C K).resU h A)) :
    AccHyps (C K) (presheafAcc K).toAccFamily R M h x where
  f := fun h' y _ ay => (presheafAcc K).accRec R M g (K.trans h' h) y ay
  coh := fun h' h'' y _ ay y' _ ay' ry => (presheafAcc K).accRec_res R M g (K.trans h' h) h'' y ay y' ay' ry

/-- The recursor is the step at the recursor. -/
theorem accRec_unfold {p : K.P} {ℓ ℓ' : Nat} {A : ((C K).S p).U ℓ} (R : KripkeRelation (C K) A)
    (M : KripkeMotive (C K) ((presheafAcc K).acc A R) ℓ') (g : AccStep (C K) (presheafAcc K).toAccFamily R M)
    {q : K.P} (h : K.le q p) (x : ((C K).S q).El ((C K).resU h A))
    (ax : ((C K).S q).El (((presheafAcc K).acc A R).fam h x)) :
    ((C K).S q).Eqv _ ((presheafAcc K).accRec R M g h x ax) (g.f h x ax (hypsRec R M g h x)) :=
  (presheafAcc K).accRec_step R M g h x ax (hypsRec R M g h x) (fun _ _ _ _ => ((C K).S _).eqv_refl _ _)

/-- The constant motive of the natural numbers over the accessibility of the order. -/
noncomputable def natMotive (p : K.P) : KripkeMotive (C K) ((presheafAcc K).acc ((N K).natC p) (ltRel p)) 1 where
  M := fun {_} h _ _ => (C K).resU h ((N K).natC p)
  coh := fun h h' _ _ _ _ _ _ => (C K).resU_trans h h' ((N K).natC p)

/-- The value of the step at an element of value `n`: zero at zero, and one more than the induction hypothesis at
the predecessor. -/
noncomputable def heightAux (p : K.P) {q : K.P} (h : K.le q p) (x : ((C K).S q).El ((C K).resU h ((N K).natC p)))
    (ih : AccHyps (C K) (presheafAcc K).toAccFamily (ltRel p) (natMotive p) h x) :
    (n : Nat) → val (s := q) x = n → Nat
  | 0, _ => 0
  | k + 1, e =>
    val (s := q) (ih.f (K.refl q) (numAt (K.trans (K.refl q) h) k)
      (ltEl h (K.refl q) x (numAt (K.trans (K.refl q) h) k) (Nat.lt_of_lt_of_eq (Nat.lt_succ_self k) e.symm))
      (accLt p (k + 1) (K.trans (K.refl q) h) (numAt (K.trans (K.refl q) h) k) (Nat.lt_succ_self k))) + 1

/-- The value of the step does not depend on the way the value of the element is given. -/
theorem heightAux_eq (p : K.P) {q : K.P} (h : K.le q p) (x : ((C K).S q).El ((C K).resU h ((N K).natC p)))
    (ih : AccHyps (C K) (presheafAcc K).toAccFamily (ltRel p) (natMotive p) h x) {n n' : Nat}
    (e : val (s := q) x = n) (e' : val (s := q) x = n') : heightAux p h x ih n e = heightAux p h x ih n' e' := by
  subst e
  subst e'
  rfl

/-- The value of the step is natural. -/
theorem heightAux_coh (p : K.P) {q s : K.P} (h : K.le q p) (h' : K.le s q)
    (x : ((C K).S q).El ((C K).resU h ((N K).natC p)))
    (ih : AccHyps (C K) (presheafAcc K).toAccFamily (ltRel p) (natMotive p) h x)
    (x' : ((C K).S s).El ((C K).resU (K.trans h' h) ((N K).natC p)))
    (ih' : AccHyps (C K) (presheafAcc K).toAccFamily (ltRel p) (natMotive p) (K.trans h' h) x')
    (H : ∀ {t : K.P} (h'' : K.le t s) (y : ((C K).S t).El ((C K).resU (K.trans (K.trans h'' h') h) ((N K).natC p)))
      (r : ((C K).S t).El ((ltRel p).rel (K.trans (K.trans h'' h') h) y (resR (C K) h (K.trans h'' h') x)))
      (ay : ((C K).S t).El (((presheafAcc K).acc ((N K).natC p) (ltRel p)).fam (K.trans (K.trans h'' h') h) y))
      (r' : ((C K).S t).El ((ltRel p).rel (K.trans h'' (K.trans h' h)) y (resR (C K) (K.trans h' h) h'' x')))
      (ay' : ((C K).S t).El (((presheafAcc K).acc ((N K).natC p) (ltRel p)).fam (K.trans h'' (K.trans h' h)) y)),
      Related ((C K).S t) (ih.f (K.trans h'' h') y r ay) (ih'.f h'' y r' ay')) :
    ∀ (n : Nat) (e : val (s := q) x = n) (e' : val (s := s) x' = n),
      heightAux p h x ih n e = heightAux p (K.trans h' h) x' ih' n e'
  | 0, _, _ => rfl
  | k + 1, e, e' => by
    have lt : k < val (s := q) x := Nat.lt_of_lt_of_eq (Nat.lt_succ_self k) e.symm
    have c1 := ih.coh (K.refl q) h' (numAt (K.trans (K.refl q) h) k)
      (ltEl h (K.refl q) x (numAt (K.trans (K.refl q) h) k) lt)
      (accLt p (k + 1) (K.trans (K.refl q) h) (numAt (K.trans (K.refl q) h) k) (Nat.lt_succ_self k))
      (numAt (K.trans (K.trans h' (K.refl q)) h) k)
      (ltEl h (K.trans h' (K.refl q)) x (numAt (K.trans (K.trans h' (K.refl q)) h) k) lt)
      (accLt p (k + 1) (K.trans (K.trans h' (K.refl q)) h) (numAt (K.trans (K.trans h' (K.refl q)) h) k)
        (Nat.lt_succ_self k))
      (ofNat_related (s := s) rfl)
    have c2 := H (K.refl s) (numAt (K.trans (K.trans h' (K.refl q)) h) k)
      (ltEl h (K.trans h' (K.refl q)) x (numAt (K.trans (K.trans h' (K.refl q)) h) k) lt)
      (accLt p (k + 1) (K.trans (K.trans h' (K.refl q)) h) (numAt (K.trans (K.trans h' (K.refl q)) h) k)
        (Nat.lt_succ_self k))
      (ltEl (K.trans h' h) (K.refl s) x' (numAt (K.trans (K.refl s) (K.trans h' h)) k)
        (Nat.lt_of_lt_of_eq (Nat.lt_succ_self k) e'.symm))
      (accLt p (k + 1) (K.trans (K.refl s) (K.trans h' h)) (numAt (K.trans (K.refl s) (K.trans h' h)) k)
        (Nat.lt_succ_self k))
    exact congrArg (fun k => k + 1) ((natRelated_iff (s := s) _ _).mp (Related.trans c1 c2))

/-- **The step of the height**: zero at zero, one more than the value at the predecessor at a successor. -/
noncomputable def heightStep (p : K.P) :
    AccStep (C K) (presheafAcc K).toAccFamily (ltRel p) (natMotive p) where
  f := fun {q} h x _ ih => ofNat q (heightAux p h x ih (val (s := q) x) rfl)
  coh := fun {_ s} h h' x _ ih x' _ ih' rx H =>
    ofNat_related (s := s) ((heightAux_coh p h h' x ih x' ih' H (val x) rfl
      ((natRelated_iff (s := s) _ _).mp rx).symm).trans
        (heightAux_eq p (K.trans h' h) x' ih' ((natRelated_iff (s := s) _ _).mp rx).symm rfl))

/-- The height of a numeral, by the recursor of accessibility. -/
noncomputable def height (p : K.P) {q : K.P} (h : K.le q p) (k : Nat)
    (ax : ((C K).S q).El (((presheafAcc K).acc ((N K).natC p) (ltRel p)).fam h (numAt h k))) :
    ((C K).S q).El ((C K).resU h ((N K).natC p)) :=
  (presheafAcc K).accRec (ltRel p) (natMotive p) (heightStep p) h (numAt h k) ax

/-- **The recursor of accessibility at zero.** -/
theorem test_height_zero (p : K.P) {q : K.P} (h : K.le q p)
    (ax : ((C K).S q).El (((presheafAcc K).acc ((N K).natC p) (ltRel p)).fam h (numAt h 0))) :
    Related ((C K).S q) (height p h 0 ax) ((N K).num q 0) :=
  Related.of_eqv (accRec_unfold (ltRel p) (natMotive p) (heightStep p) h (numAt h 0) ax)

/-- **The recursor of accessibility at one**: one more than its value at zero. -/
theorem test_height_one (p : K.P) {q : K.P} (h : K.le q p)
    (ax : ((C K).S q).El (((presheafAcc K).acc ((N K).natC p) (ltRel p)).fam h (numAt h 1))) :
    Related ((C K).S q) (height p h 1 ax) ((N K).num q 1) :=
  Related.trans (Related.of_eqv (accRec_unfold (ltRel p) (natMotive p) (heightStep p) h (numAt h 1) ax))
    (ofNat_related (s := q) (congrArg (fun k => k + 1)
      ((natRelated_iff (s := q) _ _).mp (test_height_zero p (K.trans (K.refl q) h)
        (accLt p 1 (K.trans (K.refl q) h) (numAt (K.trans (K.refl q) h) 0) (Nat.lt_succ_self 0))))))

/-- The relation that always holds. -/
noncomputable abbrev allRel (p : K.P) : KripkeRelation (C K) ((N K).natC p) := natRel (fun _ _ => True) p

/-- The motive with the empty proposition as value. -/
noncomputable def emptyMotive (p : K.P) : KripkeMotive (C K) ((presheafAcc K).acc ((N K).natC p) (allRel p)) 0 where
  M := fun {q} _ _ _ => (presheafEmpty K).empty q 0
  coh := fun _ h' _ _ _ _ _ _ => (presheafEmpty K).empty_along h' 0

/-- An accessible element of a reflexive relation gives an element of the empty proposition: the induction
hypothesis at the element itself. -/
noncomputable def loopVal (p : K.P) {q : K.P} (h : K.le q p) (x : ((C K).S q).El ((C K).resU h ((N K).natC p)))
    (ax : ((C K).S q).El (((presheafAcc K).acc ((N K).natC p) (allRel p)).fam h x))
    (ih : AccHyps (C K) (presheafAcc K).toAccFamily (allRel p) (emptyMotive p) h x) :
    ((C K).S q).El ((presheafEmpty K).empty q 0) :=
  ih.f (K.refl q) (resR (C K) h (K.refl q) x)
    (sieveEl (S := (allRel p).rel (K.trans (K.refl q) h) (resR (C K) h (K.refl q) x) (resR (C K) h (K.refl q) x))
      trivial)
    ((presheafAcc K).inv (allRel p) h x ax (K.refl q) (resR (C K) h (K.refl q) x)
      (sieveEl (S := (allRel p).rel (K.trans (K.refl q) h) (resR (C K) h (K.refl q) x)
        (resR (C K) h (K.refl q) x)) trivial))

/-- The step into the empty proposition. -/
noncomputable def loopStep (p : K.P) :
    AccStep (C K) (presheafAcc K).toAccFamily (allRel p) (emptyMotive p) where
  f := fun {_} h x ax ih => loopVal p h x ax ih
  coh := fun {q _} h _ x ax ih _ _ _ _ _ => (test_empty q 0 (loopVal p h x ax ih)).elim

/-- **No element is accessible for a reflexive relation.** -/
theorem test_acc_refl (p : K.P) {q : K.P} (h : K.le q p) (x : ((C K).S q).El ((C K).resU h ((N K).natC p))) :
    ((C K).S q).El (((presheafAcc K).acc ((N K).natC p) (allRel p)).fam h x) → False :=
  fun ax => test_empty q 0 ((presheafAcc K).accRec (allRel p) (emptyMotive p) (loopStep p) h x ax)

/-! ## Quotients -/

/-- The relation "same parity" on the natural numbers. -/
noncomputable abbrev parityRel (p : K.P) : KripkeRelation (C K) ((N K).natC p) :=
  natRel (fun a b => a % 2 = b % 2) p

/-- The quotient of the natural numbers by the parity. -/
noncomputable abbrev parityQuot (p : K.P) : ((C K).S p).U 1 :=
  (presheafQuot K).quot ((N K).natC p) (parityRel p)

/-- The class map of the quotient by the parity. -/
noncomputable abbrev clsN (p : K.P) :
    KripkeFunction (C K) ((N K).natC p) (constFamily (C K) ((N K).natC p) (parityQuot p)) :=
  (presheafQuot K).cls ((N K).natC p) (parityRel p)

/-- **The classes of two numerals of the same parity are related.** -/
theorem test_parity_eq (p : K.P) {q : K.P} (h : K.le q p) {a b : Nat} (e : a % 2 = b % 2) :
    ((C K).S q).Eqv _ ((clsN p).f h (numAt h a)) ((clsN p).f h (numAt h b)) :=
  (presheafQuot K).sound (parityRel p) h (numAt h a) (numAt h b)
    (sieveEl (S := (parityRel p).rel h (numAt h a) (numAt h b)) e)

/-- The parity respects the relation. -/
theorem parity_resp (p : K.P) {q : K.P} (h : K.le q p) (a b : ((C K).S q).El ((C K).resU h ((N K).natC p)))
    (r : ((C K).S q).El ((parityRel p).rel h a b)) :
    ((C K).S q).Eqv _ ((natFun (fun k => k % 2) p).f h a) ((natFun (fun k => k % 2) p).f h b) :=
  Related.eqv (ofNat_related (s := q) (sieveEl_proof (S := (parityRel p).rel h a b) r))

/-- The parity, as a function on the quotient. -/
noncomputable def parityLift (p : K.P) :
    KripkeFunction (C K) (parityQuot p) (constFamily (C K) (parityQuot p) ((N K).natC p)) :=
  (presheafQuot K).lift (parityRel p) ((N K).natC p) (natFun (fun k => k % 2) p) (parity_resp p)

/-- **The classes of two numerals of different parity are not related.** -/
theorem test_parity_ne (p : K.P) {q : K.P} (h : K.le q p) {a b : Nat} (ne : a % 2 ≠ b % 2) :
    ¬ ((C K).S q).Eqv _ ((clsN p).f h (numAt h a)) ((clsN p).f h (numAt h b)) :=
  fun r =>
    have R : Related ((C K).S q) ((parityLift p).f h ((clsN p).f h (numAt h a)))
        ((parityLift p).f h ((clsN p).f h (numAt h b))) := ⟨_, (parityLift p).resp h r⟩
    have la := (presheafQuot K).lift_cls (parityRel p) ((N K).natC p) (natFun (fun k => k % 2) p)
      (parity_resp p) h (numAt h a)
    have lb := (presheafQuot K).lift_cls (parityRel p) ((N K).natC p) (natFun (fun k => k % 2) p)
      (parity_resp p) h (numAt h b)
    ne ((natRelated_iff (s := q) _ _).mp
      (Related.trans (Related.symm (Related.of_eqv la)) (Related.trans R (Related.of_eqv lb))))

/-- The class of `0` is the class of `2`. -/
theorem test_parity (p : K.P) :
    ((C K).S p).Eqv _ ((clsN p).f (K.refl p) (numAt (K.refl p) 0)) ((clsN p).f (K.refl p) (numAt (K.refl p) 2)) :=
  test_parity_eq p (K.refl p) rfl

/-- The class of `0` is not the class of `1`. -/
theorem test_parity_zero_one (p : K.P) :
    ¬ ((C K).S p).Eqv _ ((clsN p).f (K.refl p) (numAt (K.refl p) 0)) ((clsN p).f (K.refl p) (numAt (K.refl p) 1)) :=
  test_parity_ne p (K.refl p) (fun e => Nat.noConfusion e)

/-- **The induction principle of the quotient**, used once: a proposition that holds at the classes holds at
every element of the quotient. The proposition is the true one, so this only checks that the principle applies. -/
theorem test_quot_ind (p : K.P) {q : K.P} (h : K.le q p) (x : ((C K).S q).El ((C K).resU h (parityQuot p))) :
    Nonempty (((C K).S q).El ((constFamily (C K) (parityQuot p) (ℓ' := 0) (topSieve K p)).fam h x)) :=
  ⟨(presheafQuot K).ind (parityRel p) (constFamily (C K) (parityQuot p) (ℓ' := 0) (topSieve K p))
    (fun h' _ => (C K).resEl h' (topEl p)) h x⟩

/-! ## `η` for pairs -/

/-- **`η`** at a pair of numerals. -/
theorem test_pair_eta (p : K.P) (a b : Nat) :
    ((C K).S p).Eqv (natPairs p)
      ((presheafSigK K).pair sigLevel ((presheafSigK K).fst sigLevel (pairN p a b))
        ((presheafSigK K).snd sigLevel (pairN p a b))) (pairN p a b) :=
  (presheafSigK K).pair_eta sigLevel (pairN p a b)

/-- The restriction of the value of a function is its value at an element related to the restriction. -/
theorem fun_res_related {p : K.P} {ℓ ℓ' : Nat} {A : ((C K).S p).U ℓ} {B : KripkeFamily (C K) A ℓ'}
    (f : KripkeFunction (C K) A B) {q s : K.P} (h : K.le q p) (h' : K.le s q)
    {y : ((C K).S q).El ((C K).resU h A)} {y' : ((C K).S s).El ((C K).resU (K.trans h' h) A)}
    (r : Related ((C K).S s) ((C K).resEl h' y) y') :
    Related ((C K).S s) ((C K).resEl h' (f.f h y)) (f.f (K.trans h' h) y') :=
  Related.trans ⟨_, f.nat h h' y⟩
    ⟨_, f.resp (K.trans h' h) (Related.eqv (Related.trans (Related.symm (Related.cast _ _)) r))⟩

end Any

/-! ## Dependent products and the universe, over a small preorder -/

section Small

variable (K₀ : BasePreorder.{0})

/-- The level of the functions between types of level `1`. -/
theorem piLevel : 1 = imax 1 1 := rfl

/-- The level of the functions from a type of level `1` into the propositions. -/
theorem piLevel0 : 0 = imax 1 0 := rfl

/-- The code of the functions of the natural numbers. -/
noncomputable abbrev natToNat (p : (BasePreorder.lift K₀).P) : ((C (BasePreorder.lift K₀)).S p).U 1 :=
  (presheafPi K₀).pi piLevel ((N (BasePreorder.lift K₀)).natC p)
    (constFamily (C (BasePreorder.lift K₀)) ((N (BasePreorder.lift K₀)).natC p) ((N (BasePreorder.lift K₀)).natC p))

/-- A function of the natural numbers, as an element of the code of the functions. -/
noncomputable def lamN (p : (BasePreorder.lift K₀).P) (g : Nat → Nat) :
    ((C (BasePreorder.lift K₀)).S p).El (natToNat K₀ p) :=
  (presheafPi K₀).lam piLevel (natFun g p)

/-- **The application of an abstraction** at a numeral of a later stage. -/
theorem test_app_lam (p : (BasePreorder.lift K₀).P) (g : Nat → Nat) (k : Nat) {q : (BasePreorder.lift K₀).P}
    (h : (BasePreorder.lift K₀).le q p) :
    Related ((C (BasePreorder.lift K₀)).S q) (((presheafPi K₀).app piLevel (lamN K₀ p g)).f h (numAt h k))
      ((N (BasePreorder.lift K₀)).num q (g k)) :=
  Related.of_eqv ((presheafPi K₀).beta piLevel (natFun g p) h (numAt h k))

/-- **The application of the abstraction of the successor** of the model at a numeral. -/
theorem test_app_succ (p : (BasePreorder.lift K₀).P) (k : Nat) :
    Related ((C (BasePreorder.lift K₀)).S p)
      (((presheafPi K₀).app piLevel ((presheafPi K₀).lam piLevel ((N (BasePreorder.lift K₀)).succ p))).f
        ((BasePreorder.lift K₀).refl p)
        (atR (C (BasePreorder.lift K₀)) ((N (BasePreorder.lift K₀)).num p k)))
      ((N (BasePreorder.lift K₀)).num p (k + 1)) :=
  Related.trans
    (Related.of_eqv ((presheafPi K₀).beta piLevel ((N (BasePreorder.lift K₀)).succ p)
      ((BasePreorder.lift K₀).refl p) (atR (C (BasePreorder.lift K₀)) ((N (BasePreorder.lift K₀)).num p k))))
    (ofNat_related (congrArg (fun k => k + 1) (val_atR (ofNat p k))))

/-- **Two functions with different values at a numeral are not related.** -/
theorem test_lam_ne (p : (BasePreorder.lift K₀).P) {g g' : Nat → Nat} {k : Nat} (hk : g k ≠ g' k) :
    ¬ ((C (BasePreorder.lift K₀)).S p).Eqv (natToNat K₀ p) (lamN K₀ p g) (lamN K₀ p g') :=
  fun r =>
    have R := (presheafPi K₀).app_related piLevel (lamN K₀ p g) (lamN K₀ p g')
      (((C (BasePreorder.lift K₀)).S p).codeEq_refl _) (Related.of_eqv r) ((BasePreorder.lift K₀).refl p)
      (numAt ((BasePreorder.lift K₀).refl p) k) (numAt ((BasePreorder.lift K₀).refl p) k) (Related.refl _)
    hk ((natRelated_iff (s := p) _ _).mp
      (Related.trans (Related.symm (test_app_lam K₀ p g k ((BasePreorder.lift K₀).refl p)))
        (Related.trans R (test_app_lam K₀ p g' k ((BasePreorder.lift K₀).refl p)))))

/-- The universe of the propositions is below the level `1`. -/
theorem zlt : 0 < 1 := Nat.lt_succ_self 0

/-- **The code of the element of the universe of a proposition** is the proposition. -/
theorem test_univ_out_in (p : (BasePreorder.lift K₀).P) (S : Sieve (BasePreorder.lift K₀) p) :
    ((C (BasePreorder.lift K₀)).S p).CodeEq (ℓ := 0)
      ((presheafUniv K₀).univOut zlt ((presheafUniv K₀).univIn (ℓ := 0) zlt S)) S :=
  (presheafUniv K₀).univOut_in zlt S

/-- **The true and the false proposition are different elements of the universe.** -/
theorem test_univ_ne (p : (BasePreorder.lift K₀).P) :
    ¬ ((C (BasePreorder.lift K₀)).S p).Eqv ((presheafUniv K₀).univ p 0 zlt)
      ((presheafUniv K₀).univIn (ℓ := 0) zlt (topSieve (BasePreorder.lift K₀) p))
      ((presheafUniv K₀).univIn (ℓ := 0) zlt ((presheafEmpty (BasePreorder.lift K₀)).empty p 0)) :=
  fun r => not_codeEq_of_el (topEl p) (test_empty p 0)
    ((((C (BasePreorder.lift K₀)).S p).codeEq_equiv 0).trans
      ((((C (BasePreorder.lift K₀)).S p).codeEq_equiv 0).symm ((presheafUniv K₀).univOut_in zlt _))
      ((((C (BasePreorder.lift K₀)).S p).codeEq_equiv 0).trans (((presheafUniv K₀).univ_eqv zlt _ _).mp r)
        ((presheafUniv K₀).univOut_in zlt _)))

/-- **Two true propositions are the same element of the universe.** -/
theorem test_univ_eq (p : (BasePreorder.lift K₀).P) (k : Nat) :
    ((C (BasePreorder.lift K₀)).S p).Eqv ((presheafUniv K₀).univ p 0 zlt)
      ((presheafUniv K₀).univIn (ℓ := 0) zlt (topSieve (BasePreorder.lift K₀) p))
      ((presheafUniv K₀).univIn (ℓ := 0) zlt
        ((presheafEq (BasePreorder.lift K₀)).eq ((N (BasePreorder.lift K₀)).natC p)
          ((N (BasePreorder.lift K₀)).num p k) ((N (BasePreorder.lift K₀)).num p k))) :=
  ((presheafUniv K₀).univ_eqv zlt _ _).mpr
    ((((C (BasePreorder.lift K₀)).S p).codeEq_equiv 0).trans ((presheafUniv K₀).univOut_in zlt _)
      ((((C (BasePreorder.lift K₀)).S p).codeEq_equiv 0).trans (test_prop_ext p k)
        ((((C (BasePreorder.lift K₀)).S p).codeEq_equiv 0).symm ((presheafUniv K₀).univOut_in zlt _))))

/-- **Extensionality of functions**: two functions given by different expressions with the same values are
related. -/
theorem test_pi_ext (p : (BasePreorder.lift K₀).P) :
    ((C (BasePreorder.lift K₀)).S p).Eqv (natToNat K₀ p) (lamN K₀ p (fun k => 0 + k)) (lamN K₀ p (fun k => k)) :=
  (presheafPi K₀).ext piLevel _ _ (fun {q} h y => Related.eqv
    (Related.trans (Related.of_eqv ((presheafPi K₀).beta piLevel (natFun (fun k => 0 + k) p) h y))
      (Related.trans (ofNat_related (s := q) (Nat.zero_add _))
        (Related.symm (Related.of_eqv ((presheafPi K₀).beta piLevel (natFun (fun k => k) p) h y))))))

end Small

/-! ## W-types: the natural numbers as a W-type -/

section WTypes

variable (K₀ : BasePreorder.{0})

/-- The lifted preorder. -/
abbrev L : BasePreorder.{1} := BasePreorder.lift K₀

variable {K₀}

/-- The unit type at a stage. -/
noncomputable abbrev unitL (p : (L K₀).P) : ((C (L K₀)).S p).U 1 := (presheafUnit (L K₀)).unit p (Nat.le_refl 1)

/-- The code of the shapes: the sum of two unit types. -/
noncomputable abbrev shapes (p : (L K₀).P) : ((C (L K₀)).S p).U 1 :=
  (presheafSum (L K₀)).sum (Nat.le_refl 1) (unitL p) (unitL p)

/-- The code of the positions of a shape: empty over the left shape, the unit type over the right one. -/
noncomputable def posCode (q : (L K₀).P) : PUnit.{1} ⊕ PUnit.{1} → ((C (L K₀)).S q).U 1
  | Sum.inl _ => (presheafEmpty (L K₀)).empty q 1
  | Sum.inr _ => unitL q

/-- The codes of the positions are natural. -/
theorem posCode_coh {p q s : (L K₀).P} (h : (L K₀).le q p) (h' : (L K₀).le s q)
    (a : ((C (L K₀)).S q).El ((C (L K₀)).resU h (shapes p)))
    (a' : ((C (L K₀)).S s).El ((C (L K₀)).resU ((L K₀).trans h' h) (shapes p)))
    (ra : Related ((C (L K₀)).S s) (ℓ := 1) ((C (L K₀)).resEl h' a) a') :
    ((C (L K₀)).S s).CodeEq ((C (L K₀)).resU h' (posCode q a.down.1)) (posCode s a'.down.1) := by
  obtain ⟨⟨a | a, ha⟩⟩ := a <;> obtain ⟨⟨a' | a', ha'⟩⟩ := a'
  · exact (presheafEmpty (L K₀)).empty_along h' 1
  · exact False.elim ((related_iff _ _).mp ra).2
  · exact False.elim ((related_iff _ _).mp ra).2
  · exact (presheafUnit (L K₀)).unit_along h' (Nat.le_refl 1)

/-- **The signature of the natural numbers as a W-type**: one index, two shapes, no position over the left shape
and one position over the right one. -/
noncomputable def natSig (p : (L K₀).P) : WSig (C (L K₀)) p 1 1 1 where
  I := unitL p
  A := constFamily (C (L K₀)) (unitL p) (shapes p)
  B := fun {q} _ _ a => posCode q a.down.1
  B_coh := fun h h' _ a _ a' _ ra => posCode_coh h h' a a' ra
  src := fun {_} _ i _ _ => i
  src_coh := fun _ _ _ _ _ _ _ _ ri _ _ => ri

/-- The levels of the W-type. -/
theorem lvW : WLevel 1 1 1 1 := ⟨Nat.le_refl 1, Nat.le_refl 1, Nat.le_refl 1, Nat.le_refl 1⟩

/-- The left shape at an index. -/
noncomputable def shapeL (p : (L K₀).P) {q : (L K₀).P} (h : (L K₀).le q p)
    (i : ((C (L K₀)).S q).El ((C (L K₀)).resU h (natSig p).I)) : ((C (L K₀)).S q).El ((natSig p).A.fam h i) :=
  ((presheafSum (L K₀)).inl (Nat.le_refl 1) (unitL p) (unitL p)).f h i

/-- The right shape at an index. -/
noncomputable def shapeR (p : (L K₀).P) {q : (L K₀).P} (h : (L K₀).le q p)
    (i : ((C (L K₀)).S q).El ((C (L K₀)).resU h (natSig p).I)) : ((C (L K₀)).S q).El ((natSig p).A.fam h i) :=
  ((presheafSum (L K₀)).inr (Nat.le_refl 1) (unitL p) (unitL p)).f h i

/-- The position of the restricted shape given by a position of a shape. -/
noncomputable def posEl (p : (L K₀).P) {q s : (L K₀).P} (h : (L K₀).le q p) (h' : (L K₀).le s q)
    (i : ((C (L K₀)).S q).El ((C (L K₀)).resU h (natSig p).I)) (a : ((C (L K₀)).S q).El ((natSig p).A.fam h i))
    (b : ((C (L K₀)).S q).El ((natSig p).B h i a)) :
    ((C (L K₀)).S s).El ((natSig p).B ((L K₀).trans h' h) (resR (C (L K₀)) h h' i) ((natSig p).resA h h' i a)) :=
  ((C (L K₀)).S s).cast ((natSig p).B_coh h h' i a _ _ (Related.cast _ _) (Related.cast _ _))
    ((C (L K₀)).resEl h' b)

/-- The left shape has no position, at any later stage. -/
theorem noPos (p : (L K₀).P) {q s : (L K₀).P} (h : (L K₀).le q p) (h' : (L K₀).le s q)
    (i : ((C (L K₀)).S q).El ((C (L K₀)).resU h (natSig p).I))
    (b : ((C (L K₀)).S s).El ((natSig p).B ((L K₀).trans h' h) (resR (C (L K₀)) h h' i)
      ((natSig p).resA h h' i (shapeL p h i)))) : False :=
  test_empty s 1 (((C (L K₀)).S s).cast
    ((((C (L K₀)).S s).codeEq_equiv 1).trans
      ((((C (L K₀)).S s).codeEq_equiv 1).symm
        ((natSig p).B_coh h h' i (shapeL p h i) _ _ (Related.cast _ _) (Related.cast _ _)))
      ((presheafEmpty (L K₀)).empty_along h' 1)) b)

/-- The family of the trees. -/
noncomputable abbrev treeFam (p : (L K₀).P) : KripkeFamily (C (L K₀)) (natSig p).I 1 :=
  (presheafW K₀).w lvW (natSig p)

/-- **The tree `zero`**: the node of the left shape, with no subtree. -/
noncomputable def zeroT (p : (L K₀).P) {q : (L K₀).P} (h : (L K₀).le q p)
    (i : ((C (L K₀)).S q).El ((C (L K₀)).resU h (natSig p).I)) : ((C (L K₀)).S q).El ((treeFam p).fam h i) :=
  (presheafW K₀).sup lvW (natSig p) h i (shapeL p h i)
    ⟨fun h' b => (noPos p h h' i b).elim, fun h' _ b _ _ => (noPos p h h' i b).elim⟩

/-- The restriction of `zero` is `zero`. -/
theorem zeroT_res (p : (L K₀).P) {q s : (L K₀).P} (h : (L K₀).le q p) (h' : (L K₀).le s q)
    (i : ((C (L K₀)).S q).El ((C (L K₀)).resU h (natSig p).I))
    (i' : ((C (L K₀)).S s).El ((C (L K₀)).resU ((L K₀).trans h' h) (natSig p).I))
    (ri : Related ((C (L K₀)).S s) ((C (L K₀)).resEl h' i) i') :
    Related ((C (L K₀)).S s) ((C (L K₀)).resEl h' (zeroT p h i)) (zeroT p ((L K₀).trans h' h) i') :=
  (presheafW K₀).sup_res lvW (natSig p) h h' i (shapeL p h i) _ i' (shapeL p ((L K₀).trans h' h) i') _ ri
    (fun_res_related ((presheafSum (L K₀)).inl (Nat.le_refl 1) (unitL p) (unitL p)) h h' ri)
    (fun {_} h'' b _ _ => (noPos p h ((L K₀).trans h'' h') i b).elim)

/-- **The tree `one`**: the node of the right shape, with the subtree `zero`. -/
noncomputable def oneT (p : (L K₀).P) {q : (L K₀).P} (h : (L K₀).le q p)
    (i : ((C (L K₀)).S q).El ((C (L K₀)).resU h (natSig p).I)) : ((C (L K₀)).S q).El ((treeFam p).fam h i) :=
  (presheafW K₀).sup lvW (natSig p) h i (shapeR p h i)
    ⟨fun h' _ => zeroT p ((L K₀).trans h' h) (resR (C (L K₀)) h h' i),
      fun h' h'' _ _ _ => zeroT_res p ((L K₀).trans h' h) h'' _ _ (resEl_resR (C (L K₀)) h h' h'' i)⟩

/-- The restriction of a restricted shape. -/
theorem resA_res {p : (L K₀).P} {ℓI ℓA ℓB : Nat} (D : WSig (C (L K₀)) p ℓI ℓA ℓB) {q s t : (L K₀).P}
    (h : (L K₀).le q p) (h' : (L K₀).le s q) (h'' : (L K₀).le t s)
    (i : ((C (L K₀)).S q).El ((C (L K₀)).resU h D.I)) (a : ((C (L K₀)).S q).El (D.A.fam h i)) :
    Related ((C (L K₀)).S t) ((C (L K₀)).resEl h'' (D.resA h h' i a)) (D.resA h ((L K₀).trans h'' h') i a) :=
  Related.trans ((C (L K₀)).resEl_related h'' (Related.symm (Related.cast _ _)))
    (Related.trans ((C (L K₀)).resEl_trans_related h' h'' a) (Related.cast _ _))

/-- The induction hypotheses given by the recursor itself. -/
noncomputable def wHypsRec {p : (L K₀).P} {ℓI ℓA ℓB ℓW ℓ' : Nat} (lv : WLevel ℓI ℓA ℓB ℓW)
    (D : WSig (C (L K₀)) p ℓI ℓA ℓB) (M : KripkeMotive (C (L K₀)) ((presheafW K₀).w lv D) ℓ')
    (g : WAlg (C (L K₀)) (presheafW K₀).toWFormer lv D M) {q : (L K₀).P} (h : (L K₀).le q p)
    (i : ((C (L K₀)).S q).El ((C (L K₀)).resU h D.I)) (a : ((C (L K₀)).S q).El (D.A.fam h i))
    (c : WChildren (C (L K₀)) D ((presheafW K₀).w lv D) h i a) :
    WHyps (C (L K₀)) (presheafW K₀).toWFormer lv D M h i a c where
  f := fun h' b => (presheafW K₀).elim lv D M g ((L K₀).trans h' h)
    (D.src ((L K₀).trans h' h) (resR (C (L K₀)) h h' i) (D.resA h h' i a) b) (c.f h' b)
  coh := fun h' h'' b b' rb => (presheafW K₀).elim_res lv D M g ((L K₀).trans h' h) h'' _ _ _ _
    (D.src_coh ((L K₀).trans h' h) h'' _ _ b _ _ b' (resEl_resR (C (L K₀)) h h' h'' i)
      (resA_res D h h' h'' i a) rb)
    (c.coh h' h'' b b' rb)

/-- The recursor at a node is the algebra at the recursor. -/
theorem elim_unfold {p : (L K₀).P} {ℓI ℓA ℓB ℓW ℓ' : Nat} (lv : WLevel ℓI ℓA ℓB ℓW)
    (D : WSig (C (L K₀)) p ℓI ℓA ℓB) (M : KripkeMotive (C (L K₀)) ((presheafW K₀).w lv D) ℓ')
    (g : WAlg (C (L K₀)) (presheafW K₀).toWFormer lv D M) {q : (L K₀).P} (h : (L K₀).le q p)
    (i : ((C (L K₀)).S q).El ((C (L K₀)).resU h D.I)) (a : ((C (L K₀)).S q).El (D.A.fam h i))
    (c : WChildren (C (L K₀)) D ((presheafW K₀).w lv D) h i a) :
    ((C (L K₀)).S q).Eqv _ ((presheafW K₀).elim lv D M g h i ((presheafW K₀).sup lv D h i a c))
      (g.f h i a c (wHypsRec lv D M g h i a c)) :=
  (presheafW K₀).elim_sup lv D M g h i a c (wHypsRec lv D M g h i a c)
    (fun _ _ => ((C (L K₀)).S _).eqv_refl _ _)

/-- The constant motive of the natural numbers over the trees. -/
noncomputable def natM (p : (L K₀).P) : KripkeMotive (C (L K₀)) (treeFam p) 1 where
  M := fun {_} h _ _ => (C (L K₀)).resU h ((N (L K₀)).natC p)
  coh := fun h h' _ _ _ _ _ _ => (C (L K₀)).resU_trans h h' ((N (L K₀)).natC p)

/-- The position of a shape, when it has one. -/
noncomputable def posR (q : (L K₀).P) : (x : PUnit.{1} ⊕ PUnit.{1}) → Option (((C (L K₀)).S q).El (posCode q x))
  | Sum.inl _ => none
  | Sum.inr _ => some ((presheafUnit (L K₀)).star q (Nat.le_refl 1))

/-- The position of the restriction of a shape to its own stage, when it has one. -/
noncomputable def optPos (p : (L K₀).P) {q : (L K₀).P} (h : (L K₀).le q p)
    (i : ((C (L K₀)).S q).El ((C (L K₀)).resU h (natSig p).I)) (a : ((C (L K₀)).S q).El ((natSig p).A.fam h i)) :
    Option (((C (L K₀)).S q).El ((natSig p).B ((L K₀).trans ((L K₀).refl q) h)
      (resR (C (L K₀)) h ((L K₀).refl q) i) ((natSig p).resA h ((L K₀).refl q) i a))) :=
  (posR q a.down.1).map (fun b => posEl p h ((L K₀).refl q) i a b)

/-- The value of the algebra of the height: zero at the left shape, one more than the induction hypothesis at
the right shape. -/
noncomputable def stepVal (p : (L K₀).P) {q : (L K₀).P} (h : (L K₀).le q p)
    (i : ((C (L K₀)).S q).El ((C (L K₀)).resU h (natSig p).I)) (a : ((C (L K₀)).S q).El ((natSig p).A.fam h i))
    (c : WChildren (C (L K₀)) (natSig p) (treeFam p) h i a)
    (ih : WHyps (C (L K₀)) (presheafW K₀).toWFormer lvW (natSig p) (natM p) h i a c) : Nat :=
  match optPos p h i a with
  | none => 0
  | some b => val (s := q) (ih.f ((L K₀).refl q) b) + 1

/-- The value of the algebra is natural. -/
theorem stepVal_coh (p : (L K₀).P) {q s : (L K₀).P} (h : (L K₀).le q p) (h' : (L K₀).le s q)
    (i : ((C (L K₀)).S q).El ((C (L K₀)).resU h (natSig p).I)) (a : ((C (L K₀)).S q).El ((natSig p).A.fam h i))
    (c : WChildren (C (L K₀)) (natSig p) (treeFam p) h i a)
    (ih : WHyps (C (L K₀)) (presheafW K₀).toWFormer lvW (natSig p) (natM p) h i a c)
    (i' : ((C (L K₀)).S s).El ((C (L K₀)).resU ((L K₀).trans h' h) (natSig p).I))
    (a' : ((C (L K₀)).S s).El ((natSig p).A.fam ((L K₀).trans h' h) i'))
    (c' : WChildren (C (L K₀)) (natSig p) (treeFam p) ((L K₀).trans h' h) i' a')
    (ih' : WHyps (C (L K₀)) (presheafW K₀).toWFormer lvW (natSig p) (natM p) ((L K₀).trans h' h) i' a' c')
    (ra : Related ((C (L K₀)).S s) (ℓ := 1) ((C (L K₀)).resEl h' a) a')
    (H : ∀ {t : (L K₀).P} (h'' : (L K₀).le t s)
      (b : ((C (L K₀)).S t).El ((natSig p).B ((L K₀).trans ((L K₀).trans h'' h') h)
        (resR (C (L K₀)) h ((L K₀).trans h'' h') i) ((natSig p).resA h ((L K₀).trans h'' h') i a)))
      (b' : ((C (L K₀)).S t).El ((natSig p).B ((L K₀).trans h'' ((L K₀).trans h' h))
        (resR (C (L K₀)) ((L K₀).trans h' h) h'' i') ((natSig p).resA ((L K₀).trans h' h) h'' i' a'))),
      Related ((C (L K₀)).S t) b b' → Related ((C (L K₀)).S t) (c.f ((L K₀).trans h'' h') b) (c'.f h'' b') ∧
        Related ((C (L K₀)).S t) (ih.f ((L K₀).trans h'' h') b) (ih'.f h'' b')) :
    stepVal p h i a c ih = stepVal p ((L K₀).trans h' h) i' a' c' ih' := by
  obtain ⟨⟨a | a, ha⟩⟩ := a <;> obtain ⟨⟨a' | a', ha'⟩⟩ := a'
  · rfl
  · exact False.elim ((related_iff _ _).mp ra).2
  · exact False.elim ((related_iff _ _).mp ra).2
  · have c1 := ih.coh ((L K₀).refl q) h'
      (posEl p h ((L K₀).refl q) i ⟨⟨Sum.inr a, ha⟩⟩ ((presheafUnit (L K₀)).star q (Nat.le_refl 1)))
      (posEl p h ((L K₀).trans h' ((L K₀).refl q)) i ⟨⟨Sum.inr a, ha⟩⟩
        ((presheafUnit (L K₀)).star q (Nat.le_refl 1)))
      (Related.trans ((C (L K₀)).resEl_related h'
          (Related.trans (Related.symm (Related.cast _ _)) ((C (L K₀)).resEl_refl_related _)))
        (Related.cast _ _))
    have c2 := (H ((L K₀).refl s)
      (posEl p h ((L K₀).trans h' ((L K₀).refl q)) i ⟨⟨Sum.inr a, ha⟩⟩
        ((presheafUnit (L K₀)).star q (Nat.le_refl 1)))
      (posEl p ((L K₀).trans h' h) ((L K₀).refl s) i' ⟨⟨Sum.inr a', ha'⟩⟩
        ((presheafUnit (L K₀)).star s (Nat.le_refl 1)))
      (Related.trans (Related.symm (Related.cast _ _))
        (Related.trans (FullUnit.star_along (presheafUnit (L K₀)) h' (Nat.le_refl 1))
          (Related.trans (Related.symm ((C (L K₀)).resEl_refl_related _)) (Related.cast _ _))))).2
    exact congrArg (fun k => k + 1) ((natRelated_iff (s := s) _ _).mp (Related.trans c1 c2))

/-- **The algebra of the height.** -/
noncomputable def heightAlg (p : (L K₀).P) :
    WAlg (C (L K₀)) (presheafW K₀).toWFormer lvW (natSig p) (natM p) where
  f := fun {q} h i a c ih => ofNat q (stepVal p h i a c ih)
  coh := fun {_ s} h h' i a c ih i' a' c' ih' _ ra H =>
    ofNat_related (s := s) (stepVal_coh p h h' i a c ih i' a' c' ih' ra H)

/-- **The recursor at `zero`** is `0`. -/
theorem test_w_zero (p : (L K₀).P) {q : (L K₀).P} (h : (L K₀).le q p)
    (i : ((C (L K₀)).S q).El ((C (L K₀)).resU h (natSig p).I)) :
    Related ((C (L K₀)).S q) ((presheafW K₀).elim lvW (natSig p) (natM p) (heightAlg p) h i (zeroT p h i))
      ((N (L K₀)).num q 0) :=
  Related.of_eqv (elim_unfold lvW (natSig p) (natM p) (heightAlg p) h i (shapeL p h i) _)

/-- **The recursor at `one`** is `1`: one more than its value at the subtree. -/
theorem test_w_one (p : (L K₀).P) {q : (L K₀).P} (h : (L K₀).le q p)
    (i : ((C (L K₀)).S q).El ((C (L K₀)).resU h (natSig p).I)) :
    Related ((C (L K₀)).S q) ((presheafW K₀).elim lvW (natSig p) (natM p) (heightAlg p) h i (oneT p h i))
      ((N (L K₀)).num q 1) :=
  Related.trans (Related.of_eqv (elim_unfold lvW (natSig p) (natM p) (heightAlg p) h i (shapeR p h i) _))
    (ofNat_related (s := q) (congrArg (fun k => k + 1)
      ((natRelated_iff (s := q) _ _).mp
        (test_w_zero p ((L K₀).trans ((L K₀).refl q) h) (resR (C (L K₀)) h ((L K₀).refl q) i)))))

/-- **The trees `zero` and `one` are not related.** -/
theorem test_w_ne (p : (L K₀).P) {q : (L K₀).P} (h : (L K₀).le q p)
    (i : ((C (L K₀)).S q).El ((C (L K₀)).resU h (natSig p).I)) :
    ¬ ((C (L K₀)).S q).Eqv ((treeFam p).fam h i) (zeroT p h i) (oneT p h i) :=
  fun r =>
    have R := (presheafW K₀).elim_res lvW (natSig p) (natM p) (heightAlg p) h ((L K₀).refl q) i (zeroT p h i)
      i (oneT p h i) ((C (L K₀)).resEl_refl_related i)
      (Related.trans ((C (L K₀)).resEl_refl_related _) (Related.of_eqv r))
    test_zero_ne_one q (Related.eqv (Related.trans (Related.symm (test_w_zero p h i))
      (Related.trans (Related.symm ((C (L K₀)).resEl_refl_related _)) (Related.trans R (test_w_one p h i)))))

end WTypes

/-! ## Two stages -/

section TwoStages

/-- A stage below the later stage is the later stage. -/
theorem bool_le {a b : Bool} (h : a = true → b = true) (e : b = false) : a = false := by
  cases a
  · rfl
  · exact Bool.noConfusion ((h rfl).symm.trans e)

/-- **The proposition on the first stage that holds exactly at the later stage.** -/
def lateSieve : Sieve K2 early := ⟨fun q _ => q.down = false, fun _ _ _ h' a => bool_le h' a⟩

/-- It has no element at the first stage. -/
theorem test_late_none : ((C K2).S early).El (ℓ := 0) lateSieve → False :=
  fun x => Bool.noConfusion (sieveEl_proof (S := lateSieve) x)

/-- The element of its restriction to the later stage. -/
def lateEl : ((C K2).S late).El ((C K2).resU (ℓ := 0) late_le lateSieve) :=
  sieveEl (S := Sieve.res late_le lateSieve) rfl

/-- Its restriction to the later stage has an element. -/
theorem test_late_res : Nonempty (((C K2).S late).El ((C K2).resU (ℓ := 0) late_le lateSieve)) :=
  ⟨lateEl⟩

/-- **It is not the true proposition.** -/
theorem test_late_ne_top : ¬ ((C K2).S early).CodeEq (ℓ := 0) (topSieve K2 early) lateSieve :=
  not_codeEq_of_el (topEl early) test_late_none

/-- **It is not the false proposition**: the restrictions to the later stage would be equal. -/
theorem test_late_ne_empty : ¬ ((C K2).S early).CodeEq (ℓ := 0) lateSieve ((presheafEmpty K2).empty early 0) :=
  fun c => test_empty late 0 (((C K2).S late).cast
    ((((C K2).S late).codeEq_equiv 0).trans ((C K2).resU_congr late_le c)
      ((presheafEmpty K2).empty_along late_le 0)) lateEl)

/-- The unit type at a stage. -/
noncomputable abbrev unit2 (p : K2.P) : ((C K2).S p).U 1 := (presheafUnit K2).unit p (Nat.le_refl 1)

/-- **The functions from the unit type into the proposition** that holds at the later stage only: a
proposition. -/
noncomputable abbrev piLate : ((C K2).S early).U 0 :=
  (presheafPi twoStage).pi piLevel0 (unit2 early) (constFamily (C K2) (unit2 early) (ℓ' := 0) lateSieve)

/-- It has no element at the first stage: the value of an element at the element of the unit type would be an
element of the proposition. -/
theorem test_pi_none : ((C K2).S early).El piLate → False :=
  fun F => Bool.noConfusion (sieveEl_proof (S := Sieve.res (K2.refl early) lateSieve)
    (((presheafPi twoStage).app piLevel0 F).f (K2.refl early)
      (atR (C K2) ((presheafUnit K2).star early (Nat.le_refl 1)))))

/-- The constant function at the later stage. -/
noncomputable def lateFun :
    KripkeFunction (C K2) (unit2 late)
      (constFamily (C K2) (unit2 late) ((C K2).resU (ℓ := 0) late_le lateSieve)) where
  f := fun {_} h' _ => (C K2).resEl h' lateEl
  resp := fun {_} _ {_ _} _ => (C K2).prop_irrel _ _
  nat := fun {_ _} _ _ _ => (C K2).prop_irrel _ _

/-- **Its restriction to the later stage has an element**: the abstraction of the constant function at the later
stage, along the naturality of the product. -/
theorem test_pi_late : Nonempty (((C K2).S late).El ((C K2).resU late_le piLate)) :=
  have HA : CodeAlong (C K2) late_le (unit2 early) (unit2 late) :=
    (presheafUnit K2).unit_along late_le (Nat.le_refl 1)
  have HB : FamilyAlong (C K2) late_le (constFamily (C K2) (unit2 early) (ℓ' := 0) lateSieve)
      (constFamily (C K2) (unit2 late) ((C K2).resU (ℓ := 0) late_le lateSieve)) :=
    fun h' _ _ _ => (((C K2).S _).codeEq_equiv 0).symm ((C K2).resU_trans late_le h' (ℓ := 0) lateSieve)
  ⟨((C K2).S late).cast
    ((((C K2).S late).codeEq_equiv 0).symm ((presheafPi twoStage).pi_along late_le piLevel0 HA HB))
    ((presheafPi twoStage).lam piLevel0 lateFun)⟩

/-- The restriction of a numeral of the first stage is the numeral of the same value, and no other one. -/
theorem test_num_res (k k' : Nat) :
    ElAlong (C K2) late_le ((N K2).num early k) ((N K2).num late k') ↔ k = k' :=
  natRelated_iff (s := late) _ _

end TwoStages

/-! ## The statements at one stage -/

section OneStage

/-- `2 + 2` is `4`. -/
example : Related ((C K1).S pt) ((add pt 2).f (K1.refl pt) (atR (C K1) ((N K1).num pt 2))) ((N K1).num pt 4) :=
  test_add pt 2 2

/-- `2 + 2` is not `5`. -/
theorem test_add_ne : ¬ Related ((C K1).S pt) ((add pt 2).f (K1.refl pt) (atR (C K1) ((N K1).num pt 2))) ((N K1).num pt 5) :=
  fun r => not_related_of_ne (K := K1) (p := pt) (k := 4) (k' := 5) (Nat.ne_of_lt (Nat.lt_succ_self 4))
    (Related.eqv (Related.trans (Related.symm (test_add pt 2 2)) r))

example : ¬ ((C K1).S pt).Eqv ((N K1).natC pt) ((N K1).num pt 0) ((N K1).num pt 1) := test_zero_ne_one pt

example : ¬ ((C K1).S pt).CodeEq ((N K1).natC pt) ((presheafUnit K1).unit pt (Nat.le_refl 1)) :=
  test_nat_ne_unit pt

/-- The successor, as an element of the code of the functions, at `3` is `4`. -/
example : Related ((C K1).S pt)
    (((presheafPi point).app piLevel ((presheafPi point).lam piLevel ((N K1).succ pt))).f (K1.refl pt)
      (atR (C K1) ((N K1).num pt 3))) ((N K1).num pt 4) :=
  test_app_succ point pt 3

/-- The successor and the identity are different functions. -/
example : ¬ ((C K1).S pt).Eqv (natToNat point pt) (lamN point pt (fun k => k + 1)) (lamN point pt (fun k => k)) :=
  test_lam_ne point pt (k := 0) (fun e => Nat.noConfusion e)

example : ((C K1).S pt).Eqv ((N K1).natC pt) ((presheafSig point).fst sigLevel (pairN pt 1 2)) ((N K1).num pt 1) :=
  test_fst pt 1 2

example : Related ((C K1).S pt) ((presheafSig point).snd sigLevel (pairN pt 1 2)) ((N K1).num pt 2) :=
  test_snd pt 1 2

example : ¬ ((C K1).S pt).Eqv (natPairs pt) (pairN pt 1 2) (pairN pt 3 2) :=
  test_pair_ne_fst pt 2 2 (fun e => Nat.noConfusion (Nat.succ.inj e))

/-- The case analysis with the branches "successor" and `7`. -/
example : Related ((C K1).S pt)
    ((caseFun pt (fun k => k + 1) 7).f (K1.refl pt) ((inlN pt).f (K1.refl pt) (numAt (K1.refl pt) 1)))
    ((N K1).num pt 2) :=
  test_case_inl pt (fun k => k + 1) 7 1 (K1.refl pt)

example : Related ((C K1).S pt)
    ((caseFun pt (fun k => k + 1) 7).f (K1.refl pt)
      ((inrN pt).f (K1.refl pt) (atR (C K1) ((presheafUnit K1).star pt (Nat.le_refl 1)))))
    ((N K1).num pt 7) :=
  test_case_inr pt (fun k => k + 1) 7 (K1.refl pt) _

example : Nonempty (((C K1).S pt).El ((presheafEq K1).eq ((N K1).natC pt) ((N K1).num pt 1) ((N K1).num pt 1))) :=
  test_eq_refl pt 1

example : ((C K1).S pt).El ((presheafEq K1).eq ((N K1).natC pt) ((N K1).num pt 0) ((N K1).num pt 1)) → False :=
  test_eq_ne pt (fun e => Nat.noConfusion e)

example : Nonempty (((C K1).S pt).El
    (((presheafAcc K1).acc ((N K1).natC pt) (ltRel pt)).fam (K1.refl pt) (numAt (K1.refl pt) 3))) :=
  test_acc pt 3 (K1.refl pt)

example (x : ((C K1).S pt).El ((C K1).resU (K1.refl pt) ((N K1).natC pt))) :
    ((C K1).S pt).El (((presheafAcc K1).acc ((N K1).natC pt) (allRel pt)).fam (K1.refl pt) x) → False :=
  test_acc_refl pt (K1.refl pt) x

example : ((C K1).S pt).El ((presheafEmpty K1).empty pt 1) → False := test_empty pt 1

/-- The class of `0` is the class of `2` and not the class of `1`. -/
example : ((C K1).S pt).Eqv _ ((clsN pt).f (K1.refl pt) (numAt (K1.refl pt) 0))
    ((clsN pt).f (K1.refl pt) (numAt (K1.refl pt) 2)) :=
  test_parity pt

example : ¬ ((C K1).S pt).Eqv _ ((clsN pt).f (K1.refl pt) (numAt (K1.refl pt) 0))
    ((clsN pt).f (K1.refl pt) (numAt (K1.refl pt) 1)) :=
  test_parity_zero_one pt

/-- The trees `zero` and `one` of the W-type of the natural numbers, at the index of the unit type. -/
example : ¬ ((C K1).S pt).Eqv ((treeFam (K₀ := point) pt).fam (K1.refl pt) (atR (C K1) ((presheafUnit K1).star pt (Nat.le_refl 1))))
    (zeroT pt (K1.refl pt) _) (oneT pt (K1.refl pt) _) :=
  test_w_ne (K₀ := point) pt (K1.refl pt) _

example : Related ((C K1).S pt)
    ((presheafW point).elim lvW (natSig pt) (natM pt) (heightAlg pt) (K1.refl pt)
      (atR (C K1) ((presheafUnit K1).star pt (Nat.le_refl 1))) (oneT pt (K1.refl pt) _))
    ((N K1).num pt 1) :=
  test_w_one (K₀ := point) pt (K1.refl pt) _

/-- The same statement about the assembled model. -/
example : Related (setoidFull.{0}.C.S here)
    (setoidFull.{0}.w.elim lvW (natSig here) (natM here) (heightAlg here) (K1.refl here)
      (atR (C K1) ((presheafUnit K1).star here (Nat.le_refl 1))) (oneT here (K1.refl here) _))
    (setoidFull.{0}.nat.num here 1) :=
  test_w_one (K₀ := point) pt (K1.refl pt) _

end OneStage

/-! ## The statements at two stages -/

section AtTwoStages

example : Related ((C K2).S late) ((add early 2).f late_le (numAt late_le 2)) ((N K2).num late 4) :=
  test_add_later early 2 2 late_le

/-- The trees `zero` and `one` at the later stage, as elements of the restriction of the W-type of the first
stage. -/
example (i : ((C K2).S late).El ((C K2).resU late_le (natSig (K₀ := twoStage) early).I)) :
    ¬ ((C K2).S late).Eqv ((treeFam (K₀ := twoStage) early).fam late_le i) (zeroT early late_le i)
      (oneT early late_le i) :=
  test_w_ne (K₀ := twoStage) early late_le i

example : ¬ ((C K2).S late).Eqv _ ((clsN early).f late_le (numAt late_le 0))
    ((clsN early).f late_le (numAt late_le 1)) :=
  test_parity_ne early late_le (fun e => Nat.noConfusion e)

example : ((C K2).S early).El ((presheafEmpty K2).empty early 0) → False := test_empty early 0

example : ((C K2).S late).El ((presheafEmpty K2).empty late 0) → False := test_empty late 0

example : ¬ ((C K2).S early).Eqv (natToNat twoStage early) (lamN twoStage early (fun k => k + 1))
    (lamN twoStage early (fun k => k)) :=
  test_lam_ne twoStage early (k := 0) (fun e => Nat.noConfusion e)

example : ((C K2).S early).CodeEq (ℓ := 0)
    ((presheafUniv twoStage).univOut zlt ((presheafUniv twoStage).univIn (ℓ := 0) zlt lateSieve)) lateSieve :=
  test_univ_out_in twoStage early lateSieve

end AtTwoStages

end PresheafTests

end SheafModel
