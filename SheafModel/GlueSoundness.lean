/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.GlueFull
import SheafModel.GlueTopology

/-!
# Soundness, consistency and excluded middle in the sheaf model

The corollaries of the sheaf model of the type theory with one universe over a preorder `K` with a topology
(`sheafFullCoreOf K Goal hG W`, for a former `W` of indexed W-types over the Kripke core of the model).

* For every topology: `sheafInterp`, `sheaf_soundness`, `sheaf_consistency`, `sheaf_consistency_false`,
  `sheaf_numerals`, with a proposition `Goal` that holds wherever the empty sieve covers; `sheaf_consistency_bot`
  is the instance `Goal := ∃ q, Bot q`.
* The double-negation topology (`sheafNN`, `Goal := False`): `nn_consistency`, `nn_consistency_false`,
  `nn_numerals`, `nn_numerals_eq`.
* Friedman's topology of a proposition `A` (`sheafFriedman`, `Goal := A`): `friedman_consistency`,
  `friedman_consistency_false`, `friedman_numerals`.
* **Excluded middle.** `EM` is the closed type `∀ P Q : Sort 0, (P → Q) → ((P → ⊥) → Q) → Q` with
  `⊥ := ∀ R : Sort 0, R`, the impredicative encoding of `∀ P, P ∨ ¬P`. `em_inhabited`: when, for every monotone family
  `P` of propositions on the stages below a stage, `P ∨ (P ⇒ Bot)` holds on a cover, every code that `EM` denotes in
  the sheaf model has an element. `nn_em` and `friedman_em` are the instances for the two named topologies;
  `em_derivable` is a derivation of `EM : Sort 0` within one universe, and `sheaf_em`, `nn_em_sound`,
  `friedman_em_sound` give a code that `EM` denotes together with an element of it.

The proof of `em_inhabited` inverts the denotation of the four nested products (`SheafSound.pi_holds`): a product
into the propositions holds at a stage exactly when every value of its family holds at every later stage. A
variable of type `Sort 0` whose value is the element of the universe for a proposition `A` denotes a code equal to
`A` (`SheafSound.var_codeEq`). The codomain `⊥` of the negation is not inspected: a code of level `0` holds wherever
the empty sieve covers (`SheafSound.holds_of_bot`). `SheafSound.falseTy_holds_iff` shows that `⊥` holds at a stage
exactly when the empty sieve covers it.
-/

set_option autoImplicit false

universe v u w

namespace SheafModel

open Sheaf Sheaf.Glue TypeTheory Full

/-! ## Every topology -/

section General

variable (K : BasePreorder.{v}) [Topology K] (Goal : Prop) (hG : ∀ p : K.P, Bot p → Goal)
  (W : FullW (modelCore.{v, u} K))

include hG W

/-- **The sheaf model over a preorder with a topology validates the theory with one universe.** -/
noncomputable def sheafInterp {m : Nat} {Γ : Ctx m} {e₁ e₂ t : Tm m} (d : Der Γ e₁ e₂ t) (hd : d.Within 1) :
    Interp (sheafFullCoreOf.{v, u} K Goal hG W) Γ e₁ e₂ t :=
  interp (sheafFullCoreOf.{v, u} K Goal hG W) d hd

/-- **Soundness in the sheaf model**, at every stage and valid valuation. -/
theorem sheaf_soundness {m : Nat} {Γ : Ctx m} {e₁ e₂ t : Tm m} (d : Der Γ e₁ e₂ t) (hd : d.Within 1) (p : K.P)
    (ρ : Valuation (sheafFullCoreOf.{v, u} K Goal hG W).C p m)
    (hρ : Valid (sheafFullCoreOf.{v, u} K Goal hG W) Γ p ρ) :
    (∃ (ℓ : Nat) (T : ((sheafFullCoreOf.{v, u} K Goal hG W).C.S p).U ℓ)
      (x₁ x₂ : ((sheafFullCoreOf.{v, u} K Goal hG W).C.S p).El T),
      DenotesTy (sheafFullCoreOf.{v, u} K Goal hG W) t p ρ ℓ T ∧
      Denotes (sheafFullCoreOf.{v, u} K Goal hG W) e₁ p ρ ℓ T x₁ ∧
      Denotes (sheafFullCoreOf.{v, u} K Goal hG W) e₂ p ρ ℓ T x₂ ∧
      ((sheafFullCoreOf.{v, u} K Goal hG W).C.S p).Eqv T x₁ x₂) ∨
    (∃ (l : Nat) (T₁ T₂ : ((sheafFullCoreOf.{v, u} K Goal hG W).C.S p).U l), t = .sort l ∧
      DenotesTy (sheafFullCoreOf.{v, u} K Goal hG W) e₁ p ρ l T₁ ∧
      DenotesTy (sheafFullCoreOf.{v, u} K Goal hG W) e₂ p ρ l T₂ ∧
      ((sheafFullCoreOf.{v, u} K Goal hG W).C.S p).CodeEq T₁ T₂) :=
  soundness (sheafFullCoreOf.{v, u} K Goal hG W) d hd p ρ hρ

/-- **Consistency from the sheaf model over a preorder with a stage**: a closed term of `0 = 1` within one universe
gives `Goal`, a proposition that holds wherever the empty sieve covers. -/
theorem sheaf_consistency (p : K.P) {e : Tm 0} (d : Der Ctx.nil e e (.eq 1 .nat .zero (.succ .zero)))
    (hd : d.Within 1) : Goal :=
  consistency (sheafFullCoreOf.{v, u} K Goal hG W) p d hd

/-- A closed term of `∀ P : Sort 0, P` within one universe gives `Goal`. -/
theorem sheaf_consistency_false (p : K.P) {e : Tm 0} (d : Der Ctx.nil e e (.pi 1 0 (.sort 0) (.var fz)))
    (hd : d.Within 1) : Goal :=
  consistency_false (sheafFullCoreOf.{v, u} K Goal hG W) p d hd

/-- **The natural numbers of the theory with one universe, from the sheaf model**: closed numerals that are
definitionally equal are equal, up to `Goal`. -/
theorem sheaf_numerals (p : K.P) {k k' : Nat} (d : Der Ctx.nil (numeral k) (numeral k') .nat) (hd : d.Within 1)
    (hk : k = k' → Goal) : Goal :=
  numerals_sound (sheafFullCoreOf.{v, u} K Goal hG W) d hd p (emptyValuation p) (valid_nil p _) hk

omit hG

/-- **Consistency for an arbitrary topology**: a closed term of `0 = 1` within one universe gives a stage that the
empty sieve covers. The stage is not the given one: `Goal` is one proposition for all stages, and the model gives
`Goal` from `Bot q` at each stage `q`, so the instance is `Goal := ∃ q, Bot q`. -/
theorem sheaf_consistency_bot (p : K.P) {e : Tm 0} (d : Der Ctx.nil e e (.eq 1 .nat .zero (.succ .zero)))
    (hd : d.Within 1) : ∃ q : K.P, Bot q :=
  sheaf_consistency.{v, u} K (∃ q : K.P, Bot q) (fun q b => ⟨q, b⟩) W p d hd

/-- Definitionally equal closed numerals are equal, up to a stage that the empty sieve covers. -/
theorem sheaf_numerals_bot (p : K.P) {k k' : Nat} (d : Der Ctx.nil (numeral k) (numeral k') .nat)
    (hd : d.Within 1) : k = k' ∨ ∃ q : K.P, Bot q :=
  match Nat.decEq k k' with
  | isTrue h => Or.inl h
  | isFalse h => Or.inr (sheaf_numerals.{v, u} K (∃ q : K.P, Bot q) (fun q b => ⟨q, b⟩) W p d hd
      (fun e => (h e).elim))

end General

/-! ## The double-negation topology -/

section NN

variable (K : BasePreorder.{v}) (W : FullW (@modelCore.{v, u} K Topology.nn))

include W

/-- **The sheaf model for the double-negation topology**, with `Goal := False`: the empty sieve covers no stage. -/
def sheafNN : FullModelCore.{v, max v u + 1} False K 1 :=
  @sheafFullCoreOf.{v, u} K Topology.nn False (fun p => bot_nn_false p) W

/-- **Consistency from the sheaves for the double-negation topology** over a preorder with a stage. -/
theorem nn_consistency (p : K.P) {e : Tm 0} (d : Der Ctx.nil e e (.eq 1 .nat .zero (.succ .zero)))
    (hd : d.Within 1) : False :=
  consistency (sheafNN.{v, u} K W) p d hd

/-- No closed term of `∀ P : Sort 0, P` within one universe. -/
theorem nn_consistency_false (p : K.P) {e : Tm 0} (d : Der Ctx.nil e e (.pi 1 0 (.sort 0) (.var fz)))
    (hd : d.Within 1) : False :=
  consistency_false (sheafNN.{v, u} K W) p d hd

/-- Definitionally equal closed numerals are not different. -/
theorem nn_numerals (p : K.P) {k k' : Nat} (d : Der Ctx.nil (numeral k) (numeral k') .nat) (hd : d.Within 1) :
    ¬¬ k = k' :=
  fun hk => numerals_sound (sheafNN.{v, u} K W) d hd p (emptyValuation p) (valid_nil p _) hk

/-- Definitionally equal closed numerals are equal: equality of natural numbers is decidable. -/
theorem nn_numerals_eq (p : K.P) {k k' : Nat} (d : Der Ctx.nil (numeral k) (numeral k') .nat)
    (hd : d.Within 1) : k = k' :=
  match Nat.decEq k k' with
  | isTrue h => h
  | isFalse h => (nn_numerals.{v, u} K W p d hd h).elim

end NN

/-! ## Friedman's topology -/

section Friedman

variable (K : BasePreorder.{v}) (A : Prop) (W : FullW (@modelCore.{v, u} K (Topology.friedman A)))

include W

/-- **The sheaf model for Friedman's topology of a proposition `A`**, with `Goal := A`: the empty sieve covers a
stage exactly when `A` holds. -/
def sheafFriedman : FullModelCore.{v, max v u + 1} A K 1 :=
  @sheafFullCoreOf.{v, u} K (Topology.friedman A) A (fun p => (bot_friedman_iff A p).1) W

/-- A closed term of `0 = 1` within one universe gives `A`. -/
theorem friedman_consistency (p : K.P) {e : Tm 0} (d : Der Ctx.nil e e (.eq 1 .nat .zero (.succ .zero)))
    (hd : d.Within 1) : A :=
  consistency (sheafFriedman.{v, u} K A W) p d hd

/-- A closed term of `∀ P : Sort 0, P` within one universe gives `A`. -/
theorem friedman_consistency_false (p : K.P) {e : Tm 0} (d : Der Ctx.nil e e (.pi 1 0 (.sort 0) (.var fz)))
    (hd : d.Within 1) : A :=
  consistency_false (sheafFriedman.{v, u} K A W) p d hd

/-- Definitionally equal closed numerals are equal, up to `A`. -/
theorem friedman_numerals (p : K.P) {k k' : Nat} (d : Der Ctx.nil (numeral k) (numeral k') .nat)
    (hd : d.Within 1) (hk : k = k' → A) : A :=
  numerals_sound (sheafFriedman.{v, u} K A W) d hd p (emptyValuation p) (valid_nil p _) hk

end Friedman

/-! ## Excluded middle -/

/-- The closed type `∀ R : Sort 0, R`, in every context. -/
def falseTy {m : Nat} : Tm m := .pi 1 0 (.sort 0) (.var fz)

/-- **Excluded middle**, the closed type `∀ P Q : Sort 0, (P → Q) → ((P → ⊥) → Q) → Q` with `⊥ := ∀ R : Sort 0, R`:
the impredicative encoding of `∀ P, P ∨ ¬P`. -/
def EM : Tm 0 :=
  .pi 1 0 (.sort 0) (.pi 1 0 (.sort 0)
    (.pi 0 0 (.pi 0 0 (.var (Fin.succ fz)) (.var (Fin.succ fz)))
      (.pi 0 0 (.pi 0 0 (.pi 0 0 (.var (Fin.succ (Fin.succ fz))) falseTy) (.var (Fin.succ (Fin.succ fz))))
        (.var (Fin.succ (Fin.succ fz))))))

namespace SheafSound

/-! ### Inversion of denotations in every full model -/

section Abstract

variable {Goal : Prop} {K : BasePreorder.{v}} {n : Nat} {M : FullModelCore.{v, w} Goal K n}

/-- The value `v` is the element of the universe of propositions for the proposition `A`, up to the relation. -/
def IsProp (hl : 0 < n) {p : K.P} (v : Value M.C p) (A : (M.C.S p).U 0) : Prop :=
  ValueRel M.C v ⟨1, M.univ.univ p 0 hl, M.univ.univIn hl A⟩

/-- The restriction of the value for a proposition is the value for the restricted proposition. -/
theorem IsProp.res (hl : 0 < n) {p q : K.P} (hq : K.le q p) {v : Value M.C p} {A : (M.C.S p).U 0}
    (h : IsProp hl v A) : IsProp hl (restrictValue M.C hq v) (M.C.resU hq A) :=
  valueRel_trans (valueRel_restrictValue hq h) (valueRel_res_univIn hq hl A)

/-- **A variable whose value stands for a proposition denotes that proposition.** -/
theorem var_codeEq (hl : 0 < n) {m : Nat} {i : Fin m} {p : K.P} {ρ : Valuation M.C p m} {T : (M.C.S p).U 0}
    (hT : DenotesTy M (.var i) p ρ 0 T) {A : (M.C.S p).U 0} (hA : IsProp hl (ρ i) A) : (M.C.S p).CodeEq A T := by
  cases hT with
  | inl hT =>
    obtain ⟨c, hc, r⟩ := hT
    have hc' : c = .el (ρ i).1 (ρ i).2.1 (ρ i).2.2 := hc
    subst hc'
    exact r.elim
  | inr hT =>
    obtain ⟨hl', a, ⟨c, hc, r⟩, cB⟩ := hT
    have hc' : c = .el (ρ i).1 (ρ i).2.1 (ρ i).2.2 := hc
    subst hc'
    have r' : ValueRel M.C (ρ i) ⟨1, M.univ.univ p 0 hl, a⟩ := r
    have ra : Related (M.C.S p) (M.univ.univIn hl A) a := valueRel_iff.mp (valueRel_trans (valueRel_symm hA) r')
    have E0 := (M.C.S p).codeEq_equiv 0
    exact E0.trans (E0.symm (M.univ.univOut_in hl A)) (E0.trans (codeEq_univOut hl ra) cB)

/-- The restriction of a code that `Sort 0` denotes is the universe of propositions. -/
theorem sort_codeEq {m : Nat} {p : K.P} {ρ : Valuation M.C p m} {A₀ : (M.C.S p).U 1}
    (hA : DenotesTy M (.sort 0) p ρ 1 A₀) {q : K.P} (hq : K.le q p) :
    ∃ hl : 0 < n, (M.C.S q).CodeEq (M.C.resU hq A₀) (M.univ.univ q 0 hl) := by
  obtain ⟨hl, rA⟩ := denotesTy_sort_inv hA
  have cA : (M.C.S p).CodeEq (M.univ.univ p 0 hl) A₀ := tyRel_iff.mp rA
  have E1p := (M.C.S p).codeEq_equiv 1
  have E1 := (M.C.S q).codeEq_equiv 1
  exact ⟨hl, E1.trans (M.C.resU_congr hq (E1p.symm cA)) (M.univ.univ_along hq hl)⟩

/-- An element of a code equal to the universe of propositions stands for a proposition. -/
theorem isProp_of_el (hl : 0 < n) {q : K.P} {A₁ : (M.C.S q).U 1}
    (c : (M.C.S q).CodeEq A₁ (M.univ.univ q 0 hl)) (y : (M.C.S q).El A₁) :
    IsProp hl ⟨1, A₁, y⟩ (M.univ.univOut hl ((M.C.S q).cast c y)) :=
  valueRel_iff.mpr (Related.trans (Related.cast c y) (Related.of_eqv ((M.univ.univ_eqv hl _ _).mpr
    (((M.C.S q).codeEq_equiv 0).symm (M.univ.univOut_in hl (M.univ.univOut hl ((M.C.S q).cast c y)))))))

/-- Every proposition is the value of an element of a code equal to the universe of propositions. -/
theorem exists_isProp (hl : 0 < n) {q : K.P} {A₁ : (M.C.S q).U 1}
    (c : (M.C.S q).CodeEq A₁ (M.univ.univ q 0 hl)) (A : (M.C.S q).U 0) :
    ∃ y : (M.C.S q).El A₁, IsProp hl ⟨1, A₁, y⟩ A :=
  ⟨(M.C.S q).cast (((M.C.S q).codeEq_equiv 1).symm c) (M.univ.univIn hl A),
    valueRel_iff.mpr (Related.symm (Related.cast _ _))⟩

/-- **Inversion of the denotation of a product into the propositions**: the code is equal to the product of a code
of the domain and a family of codes of the codomain. -/
theorem pi_inv {m : Nat} {l₁ : Nat} {A : Tm m} {B : Tm (m + 1)} {p : K.P} {ρ : Valuation M.C p m} {ℓ : Nat}
    {T : (M.C.S p).U ℓ} (hT : DenotesTy M (.pi l₁ 0 A B) p ρ ℓ T) :
    ∃ (A₀ : (M.C.S p).U l₁) (B₀ : KripkeFamily M.C A₀ 0), DenotesTy M A p ρ l₁ A₀ ∧
      (∀ (q : K.P) (hq : K.le q p) (y : (M.C.S q).El (M.C.resU hq A₀)),
        DenotesTy M B q (extendValuation (restrictValuation hq ρ) ⟨l₁, M.C.resU hq A₀, y⟩) 0 (B₀.fam hq y)) ∧
      TyRel M.C ⟨0, M.pi.pi rfl A₀ B₀⟩ ⟨ℓ, T⟩ := by
  cases hT with
  | inl hT =>
    obtain ⟨c, ⟨A₀, B₀, hA, hB, rfl⟩, r⟩ := hT
    exact ⟨A₀, B₀, hA, hB, r⟩
  | inr hT =>
    obtain ⟨_, _, ⟨c, ⟨A₀, B₀, hA, hB, rfl⟩, r⟩, _⟩ := hT
    exact r.elim

end Abstract

/-! ### Truth of the propositions of the sheaf model -/

section Truth

variable {K : BasePreorder.{v}} [Topology K] {X : Glue.Level.{v, u} K} {p : K.P}

/-- Equal codes of level `0` hold at the same later stages. -/
theorem holds_iff_of_codeEq (A B : GU X p 0) (c : (glueSetoid X p).CodeEq A B) (s : K.P) (k : K.le s p) :
    A.Holds s k ↔ B.Holds s k :=
  GU.holds_iff_of_eq A B s k k (Cd.eq_mono _ _ p _ _ c s k)

/-- A code of level `0` holds wherever the empty sieve covers. -/
theorem holds_of_bot (A : GU X p 0) (s : K.P) (k : K.le s p) (b : Bot s) : A.Holds s k :=
  A.prop.closed s k (Loc.mono (fun _ _ f => f.elim) b)

theorem holds_mono (A : GU X p 0) {s : K.P} {k : K.le s p} (H : A.Holds s k) (t : K.P) (kt : K.le t s) :
    A.Holds t (K.trans kt k) :=
  A.prop.mono s k H t kt

end Truth

/-! ### The denotations of the subterms of excluded middle in the sheaf model -/

section Sheaf

variable {K : BasePreorder.{v}} [Topology K] {Goal : Prop} {hG : ∀ p : K.P, Bot p → Goal}
  {W : FullW (modelCore.{v, u} K)}

local notation "𝔐" => sheafFullCoreOf K Goal hG W

/-- The model has one universe. -/
theorem zero_lt_one' : 0 < 1 := Nat.le_refl 1

/-- A code of level `0` of the model holds at a later stage. -/
abbrev Tr {p : K.P} (T : ((𝔐).C.S p).U 0) (s : K.P) (k : K.le s p) : Prop :=
  GU.Holds (X := modelLevel.{v, u} K) T s k

/-- **A product into the propositions holds at a later stage exactly when every value of its family holds below
it.** -/
theorem pi_holds {m : Nat} {l₁ : Nat} {A : Tm m} {B : Tm (m + 1)} {p : K.P} {ρ : Valuation (𝔐).C p m}
    {T : ((𝔐).C.S p).U 0} (hT : DenotesTy (𝔐) (.pi l₁ 0 A B) p ρ 0 T) :
    ∃ (A₀ : ((𝔐).C.S p).U l₁) (B₀ : KripkeFamily (𝔐).C A₀ 0), DenotesTy (𝔐) A p ρ l₁ A₀ ∧
      (∀ (q : K.P) (hq : K.le q p) (y : ((𝔐).C.S q).El ((𝔐).C.resU hq A₀)),
        DenotesTy (𝔐) B q (extendValuation (restrictValuation hq ρ) ⟨l₁, (𝔐).C.resU hq A₀, y⟩) 0
          (B₀.fam hq y)) ∧
      ∀ (s : K.P) (k : K.le s p), Tr T s k ↔
        ∀ (t : K.P) (kt : K.le t s) (y : ((𝔐).C.S t).El ((𝔐).C.resU (K.trans kt k) A₀)),
          Tr (B₀.fam (K.trans kt k) y) t (K.refl t) := by
  obtain ⟨A₀, B₀, hA, hB, r⟩ := pi_inv hT
  have cT : ((𝔐).C.S p).CodeEq ((𝔐).pi.pi rfl A₀ B₀) T := tyRel_iff.mp r
  exact ⟨A₀, B₀, hA, hB, fun s k =>
    (holds_iff_of_codeEq (X := modelLevel.{v, u} K) (gPi 0 rfl A₀ B₀) T cT s k).symm⟩

/-- A variable whose value stands for a proposition holds where the proposition holds. -/
theorem var_holds {m : Nat} {i : Fin m} {p : K.P} {ρ : Valuation (𝔐).C p m} {T : ((𝔐).C.S p).U 0}
    (hT : DenotesTy (𝔐) (.var i) p ρ 0 T) {A : ((𝔐).C.S p).U 0} (hA : IsProp (M := 𝔐) zero_lt_one' (ρ i) A)
    (s : K.P) (k : K.le s p) : Tr T s k ↔ Tr A s k :=
  (holds_iff_of_codeEq (X := modelLevel.{v, u} K) A T (var_codeEq zero_lt_one' hT hA) s k).symm

/-- **Modus ponens**: an implication into a variable that stands for a proposition `Q`. -/
theorem imp_elim {m : Nat} {A : Tm m} {iQ : Fin m} {p : K.P} {ρ : Valuation (𝔐).C p m} {T : ((𝔐).C.S p).U 0}
    (hT : DenotesTy (𝔐) (.pi 0 0 A (.var iQ.succ)) p ρ 0 T) {Q : ((𝔐).C.S p).U 0}
    (hQ : IsProp (M := 𝔐) zero_lt_one' (ρ iQ) Q) :
    ∃ A₀ : ((𝔐).C.S p).U 0, DenotesTy (𝔐) A p ρ 0 A₀ ∧
      ∀ (s : K.P) (k : K.le s p), Tr T s k → Tr A₀ s k → Tr Q s k := by
  obtain ⟨A₀, B₀, hA, hB, ch⟩ := pi_holds hT
  refine ⟨A₀, hA, fun s k HT HA => ?_⟩
  let y : ((𝔐).C.S s).El ((𝔐).C.resU k A₀) :=
    GU.proof (X := modelLevel.{v, u} K) (GU.res (X := modelLevel.{v, u} K) A₀ k) HA
  have h1 := (ch s k).1 HT s (K.refl s) y
  exact (var_holds (hB s k y) (IsProp.res zero_lt_one' k hQ) s (K.refl s)).1 h1

/-- **The negation of a variable** that stands for a proposition `P` holds at a stage below which `P` holds only
where the empty sieve covers. The codomain is arbitrary. -/
theorem neg_holds {m : Nat} {B : Tm (m + 1)} {i : Fin m} {p : K.P} {ρ : Valuation (𝔐).C p m}
    {T : ((𝔐).C.S p).U 0} (hT : DenotesTy (𝔐) (.pi 0 0 (.var i) B) p ρ 0 T) {P : ((𝔐).C.S p).U 0}
    (hP : IsProp (M := 𝔐) zero_lt_one' (ρ i) P) (s : K.P) (k : K.le s p)
    (H : ∀ (t : K.P) (kt : K.le t s), Tr P t (K.trans kt k) → Bot t) : Tr T s k := by
  obtain ⟨A₀, B₀, hA, hB, ch⟩ := pi_holds hT
  refine (ch s k).2 fun t kt y => ?_
  have HA : Tr A₀ t (K.trans kt k) :=
    GU.holds_of_el (X := modelLevel.{v, u} K) (GU.res (X := modelLevel.{v, u} K) A₀ (K.trans kt k)) y
  exact holds_of_bot _ t (K.refl t) (H t kt ((var_holds hA hP t _).1 HA))

/-- The hypothesis on the topology: for a monotone family `P` on the stages below a stage, `P ∨ (P ⇒ Bot)` holds on
a cover. -/
def LocEM (K : BasePreorder.{v}) [Topology K] : Prop :=
  ∀ (q : K.P) (P : ∀ s, K.le s q → Prop), (∀ s (k : K.le s q), P s k → ∀ t (kt : K.le t s), P t (K.trans kt k)) →
    Loc q (fun s k => P s k ∨ ∀ t (kt : K.le t s), P t (K.trans kt k) → Bot t)

/-- **The body of excluded middle** `(P → Q) → ((P → ⊥) → Q) → Q` holds, for two variables that stand for
propositions. -/
theorem em_body (hEM : LocEM K) {m : Nat} {iP iQ : Fin m} {Bt : Tm (m + 2)} {p : K.P}
    {ρ : Valuation (𝔐).C p m} {T : ((𝔐).C.S p).U 0}
    (hT : DenotesTy (𝔐) (.pi 0 0 (.pi 0 0 (.var iP) (.var iQ.succ))
      (.pi 0 0 (.pi 0 0 (.pi 0 0 (.var iP.succ) Bt) (.var iQ.succ.succ)) (.var iQ.succ.succ))) p ρ 0 T)
    {P Q : ((𝔐).C.S p).U 0} (hP : IsProp (M := 𝔐) zero_lt_one' (ρ iP) P)
    (hQ : IsProp (M := 𝔐) zero_lt_one' (ρ iQ) Q) : Tr T p (K.refl p) := by
  obtain ⟨A₁, B₁, hA₁, hB₁, ch₁⟩ := pi_holds hT
  refine (ch₁ p (K.refl p)).2 fun s k y => ?_
  have H₁ : Tr A₁ s k :=
    GU.holds_of_el (X := modelLevel.{v, u} K) (GU.res (X := modelLevel.{v, u} K) A₁ k) y
  obtain ⟨A₂, B₂, hA₂, hB₂, ch₂⟩ := pi_holds (hB₁ s k y)
  refine (ch₂ s (K.refl s)).2 fun t kt y₂ => ?_
  have H₂ : Tr A₂ t kt :=
    GU.holds_of_el (X := modelLevel.{v, u} K) (GU.res (X := modelLevel.{v, u} K) A₂ kt) y₂
  have hP₁ := IsProp.res zero_lt_one' k hP
  have hQ₁ := IsProp.res zero_lt_one' k hQ
  have hQ₂ := IsProp.res zero_lt_one' kt hQ₁
  refine (var_holds (hB₂ t kt y₂) hQ₂ t (K.refl t)).2 ?_
  obtain ⟨A₃, hA₃, e₃⟩ := imp_elim hA₁ hQ
  obtain ⟨A₄, hA₄, e₄⟩ := imp_elim hA₂ hQ₁
  show Tr Q t (K.trans kt k)
  refine (GU.prop (X := modelLevel.{v, u} K) Q).closed t (K.trans kt k) (Loc.mono ?_
    (hEM t (fun u ku => Tr P u (K.trans ku (K.trans kt k))) (fun u ku H w kw => holds_mono P H w kw)))
  intro u ku H
  cases H with
  | inl H =>
    exact e₃ u (K.trans ku (K.trans kt k)) (holds_mono A₁ H₁ u (K.trans ku kt)) ((var_holds hA₃ hP u _).2 H)
  | inr H =>
    exact e₄ u (K.trans ku kt) (holds_mono A₂ H₂ u ku) (neg_holds hA₄ hP₁ u (K.trans ku kt) H)

/-- **Excluded middle holds in the sheaf model**, at level `0`. -/
theorem em_holds (hEM : LocEM K) {p : K.P} {ρ : Valuation (𝔐).C p 0} {T : ((𝔐).C.S p).U 0}
    (hT : DenotesTy (𝔐) EM p ρ 0 T) : Tr T p (K.refl p) := by
  obtain ⟨A₁, B₁, hA₁, hB₁, ch₁⟩ := pi_holds hT
  refine (ch₁ p (K.refl p)).2 fun s k y => ?_
  obtain ⟨_, c₁⟩ := sort_codeEq hA₁ k
  have hP := isProp_of_el zero_lt_one' c₁ y
  obtain ⟨A₂, B₂, hA₂, hB₂, ch₂⟩ := pi_holds (hB₁ s k y)
  refine (ch₂ s (K.refl s)).2 fun t kt y₂ => ?_
  obtain ⟨_, c₂⟩ := sort_codeEq hA₂ kt
  exact em_body hEM (iP := Fin.succ fz) (iQ := fz) (hB₂ t kt y₂) (IsProp.res zero_lt_one' kt hP)
    (isProp_of_el zero_lt_one' c₂ y₂)

/-- A code that excluded middle denotes has level `0`. -/
theorem em_level {p : K.P} {ρ : Valuation (𝔐).C p 0} {ℓ : Nat} {T : ((𝔐).C.S p).U ℓ}
    (hT : DenotesTy (𝔐) EM p ρ ℓ T) : 0 = ℓ := by
  obtain ⟨_, _, _, _, r⟩ := pi_inv hT
  exact r.level

/-- **The type `∀ R : Sort 0, R` holds at a stage exactly when the empty sieve covers it.** -/
theorem falseTy_holds_iff {m : Nat} {p : K.P} {ρ : Valuation (𝔐).C p m} {T : ((𝔐).C.S p).U 0}
    (hT : DenotesTy (𝔐) (falseTy : Tm m) p ρ 0 T) : Tr T p (K.refl p) ↔ Bot p := by
  refine ⟨fun H => ?_, fun b => holds_of_bot _ p (K.refl p) b⟩
  obtain ⟨A₀, B₀, hA, hB, ch⟩ := pi_holds hT
  obtain ⟨_, c⟩ := sort_codeEq hA (K.refl p)
  obtain ⟨y, hy⟩ := exists_isProp zero_lt_one' c (emptyCode (modelLevel.{v, u} K) p 0)
  exact (var_holds (hB p (K.refl p) y) hy p (K.refl p)).1 ((ch p (K.refl p)).1 H p (K.refl p) y)

end Sheaf

/-! ### A derivation of excluded middle as a proposition -/

section Derivation

/-- A derivation of a type within one universe. -/
abbrev TyDer {n : Nat} (Γ : Ctx n) (A : Tm n) (l : Nat) : Type :=
  { d : Der Γ A A (.sort l) // d.Within 1 }

/-- `Sort 0 : Sort 1`. -/
def dSort {n : Nat} (Γ : Ctx n) : TyDer Γ (.sort 0) 1 :=
  ⟨.sortDF 0, Nat.le_refl 1⟩

/-- A product into the propositions is a proposition. -/
def dPi {n : Nat} {Γ : Ctx n} (l₁ : Nat) {A : Tm n} {B : Tm (n + 1)} (dA : TyDer Γ A l₁)
    (dB : TyDer (Γ.snoc A) B 0) : TyDer Γ (.pi l₁ 0 A B) 0 :=
  ⟨.piDF l₁ 0 dA.1 dB.1 dB.1, dA.2, dB.2, dB.2⟩

/-- The contexts of the subterms of excluded middle. -/
abbrev ctx₂ : Ctx 2 := (Ctx.nil.snoc (.sort 0)).snoc (.sort 0)

abbrev ctx₃ : Ctx 3 := ctx₂.snoc (.pi 0 0 (.var (Fin.succ fz)) (.var (Fin.succ fz)))

abbrev ctx₄ : Ctx 4 :=
  ctx₃.snoc (.pi 0 0 (.pi 0 0 (.var (Fin.succ (Fin.succ fz))) falseTy) (.var (Fin.succ (Fin.succ fz))))

/-- `∀ R : Sort 0, R` is a proposition. -/
def dFalseTy {n : Nat} (Γ : Ctx n) : TyDer Γ falseTy 0 :=
  dPi 1 (dSort Γ) ⟨(Der.var fz 1 (Der.sortDF 0) : Der (Γ.snoc (.sort 0)) (.var fz) (.var fz) (.sort 0)), Nat.le_refl 1⟩

def dP₂ : TyDer ctx₂ (.var (Fin.succ fz)) 0 :=
  ⟨(Der.var (Fin.succ fz) 1 (Der.sortDF 0) : Der ctx₂ _ _ (.sort 0)), Nat.le_refl 1⟩

def dQ₂ : TyDer (ctx₂.snoc (.var (Fin.succ fz))) (.var (Fin.succ fz)) 0 :=
  ⟨(Der.var (Fin.succ fz) 1 (Der.sortDF 0) : Der (ctx₂.snoc (.var (Fin.succ fz))) _ _ (.sort 0)), Nat.le_refl 1⟩

def dP₃ : TyDer ctx₃ (.var (Fin.succ (Fin.succ fz))) 0 :=
  ⟨(Der.var (Fin.succ (Fin.succ fz)) 1 (Der.sortDF 0) : Der ctx₃ _ _ (.sort 0)), Nat.le_refl 1⟩

def dQ₃ : TyDer (ctx₃.snoc (.pi 0 0 (.var (Fin.succ (Fin.succ fz))) falseTy)) (.var (Fin.succ (Fin.succ fz))) 0 :=
  ⟨(Der.var (Fin.succ (Fin.succ fz)) 1 (Der.sortDF 0) :
    Der (ctx₃.snoc (.pi 0 0 (.var (Fin.succ (Fin.succ fz))) falseTy)) _ _ (.sort 0)), Nat.le_refl 1⟩

def dQ₄ : TyDer ctx₄ (.var (Fin.succ (Fin.succ fz))) 0 :=
  ⟨(Der.var (Fin.succ (Fin.succ fz)) 1 (Der.sortDF 0) : Der ctx₄ _ _ (.sort 0)), Nat.le_refl 1⟩

/-- **Excluded middle is a proposition of the theory with one universe**: a derivation of `EM : Sort 0`. -/
def dEM : TyDer Ctx.nil EM 0 :=
  dPi 1 (dSort _) (dPi 1 (dSort _) (dPi 0 (dPi 0 dP₂ dQ₂) (dPi 0 (dPi 0 (dPi 0 dP₃ (dFalseTy _)) dQ₃) dQ₄)))

end Derivation

end SheafSound

/-! ### The theorems -/

section EMGeneral

variable {K : BasePreorder.{v}} [Topology K] {Goal : Prop} {hG : ∀ p : K.P, Bot p → Goal}
  {W : FullW (modelCore.{v, u} K)}

/-- **Excluded middle in the sheaf model.** Suppose that for every monotone family `P` of propositions on the stages
below a stage, `P ∨ (P ⇒ Bot)` holds on a cover. Then every code that the closed type `EM` denotes, at every stage,
has an element. -/
theorem em_inhabited
    (hEM : ∀ (q : K.P) (P : ∀ s, K.le s q → Prop),
      (∀ s (k : K.le s q), P s k → ∀ t (kt : K.le t s), P t (K.trans kt k)) →
      Loc q (fun s k => P s k ∨ ∀ t (kt : K.le t s), P t (K.trans kt k) → Bot t))
    (p : K.P) (ρ : Valuation (sheafFullCoreOf.{v, u} K Goal hG W).C p 0) (ℓ : Nat)
    (T : ((sheafFullCoreOf.{v, u} K Goal hG W).C.S p).U ℓ)
    (hT : DenotesTy (sheafFullCoreOf.{v, u} K Goal hG W) EM p ρ ℓ T) :
    Nonempty (((sheafFullCoreOf.{v, u} K Goal hG W).C.S p).El T) := by
  have e := SheafSound.em_level hT
  subst e
  exact ⟨GU.proof (X := modelLevel.{v, u} K) T (SheafSound.em_holds hEM hT)⟩

/-- **`EM : Sort 0` is derivable within one universe.** -/
def em_derivable : Der Ctx.nil EM EM (.sort 0) := SheafSound.dEM.1

theorem em_derivable_within : em_derivable.Within 1 := SheafSound.dEM.2

/-- **Excluded middle denotes a code with an element**, at every stage of the sheaf model, under the hypothesis of
`em_inhabited` on the topology. -/
theorem sheaf_em
    (hEM : ∀ (q : K.P) (P : ∀ s, K.le s q → Prop),
      (∀ s (k : K.le s q), P s k → ∀ t (kt : K.le t s), P t (K.trans kt k)) →
      Loc q (fun s k => P s k ∨ ∀ t (kt : K.le t s), P t (K.trans kt k) → Bot t))
    (p : K.P) :
    ∃ T : ((sheafFullCoreOf.{v, u} K Goal hG W).C.S p).U 0,
      DenotesTy (sheafFullCoreOf.{v, u} K Goal hG W) EM p (emptyValuation p) 0 T ∧
      Nonempty (((sheafFullCoreOf.{v, u} K Goal hG W).C.S p).El T) := by
  obtain ⟨T, _, hT, _, _⟩ := soundness_ty (sheafFullCoreOf.{v, u} K Goal hG W) em_derivable em_derivable_within p
    (emptyValuation p) (valid_nil p _)
  exact ⟨T, hT, em_inhabited hEM p _ 0 T hT⟩

end EMGeneral

section EMInstances

variable (K : BasePreorder.{v})

/-- **Excluded middle in the sheaf model for the double-negation topology**: every code that `EM` denotes has an
element. -/
theorem nn_em (W : FullW (@modelCore.{v, u} K Topology.nn)) (p : K.P)
    (ρ : Valuation (sheafNN.{v, u} K W).C p 0) (ℓ : Nat) (T : ((sheafNN.{v, u} K W).C.S p).U ℓ)
    (hT : DenotesTy (sheafNN.{v, u} K W) EM p ρ ℓ T) : Nonempty (((sheafNN.{v, u} K W).C.S p).El T) :=
  @em_inhabited.{v, u} K Topology.nn False (fun p => bot_nn_false p) W
    (fun _ P mono => @Loc.mono K Topology.nn _ _ _
      (fun _ _ H => H.elim Or.inl fun n => Or.inr fun t kt pt => (n t kt pt).elim) (loc_em_nn P mono))
    p ρ ℓ T hT

/-- Excluded middle denotes a code with an element, at every stage, for the double-negation topology. -/
theorem nn_em_sound (W : FullW (@modelCore.{v, u} K Topology.nn)) (p : K.P) :
    ∃ T : ((sheafNN.{v, u} K W).C.S p).U 0, DenotesTy (sheafNN.{v, u} K W) EM p (emptyValuation p) 0 T ∧
      Nonempty (((sheafNN.{v, u} K W).C.S p).El T) := by
  obtain ⟨T, _, hT, _, _⟩ := soundness_ty (sheafNN.{v, u} K W) em_derivable em_derivable_within p
    (emptyValuation p) (valid_nil p _)
  exact ⟨T, hT, nn_em.{v, u} K W p _ 0 T hT⟩

/-- **Excluded middle in the sheaf model for Friedman's topology of `A`**: every code that `EM` denotes has an
element. -/
theorem friedman_em (A : Prop) (W : FullW (@modelCore.{v, u} K (Topology.friedman A))) (p : K.P)
    (ρ : Valuation (sheafFriedman.{v, u} K A W).C p 0) (ℓ : Nat) (T : ((sheafFriedman.{v, u} K A W).C.S p).U ℓ)
    (hT : DenotesTy (sheafFriedman.{v, u} K A W) EM p ρ ℓ T) :
    Nonempty (((sheafFriedman.{v, u} K A W).C.S p).El T) :=
  @em_inhabited.{v, u} K (Topology.friedman A) A (fun p => (bot_friedman_iff A p).1) W
    (fun _ P mono => @Loc.mono K (Topology.friedman A) _ _ _
      (fun _ _ H => H.elim Or.inl fun n => Or.inr fun t kt pt => (bot_friedman_iff A t).2 (n t kt pt))
      (loc_em_friedman A P mono))
    p ρ ℓ T hT

/-- Excluded middle denotes a code with an element, at every stage, for Friedman's topology. -/
theorem friedman_em_sound (A : Prop) (W : FullW (@modelCore.{v, u} K (Topology.friedman A))) (p : K.P) :
    ∃ T : ((sheafFriedman.{v, u} K A W).C.S p).U 0,
      DenotesTy (sheafFriedman.{v, u} K A W) EM p (emptyValuation p) 0 T ∧
      Nonempty (((sheafFriedman.{v, u} K A W).C.S p).El T) := by
  obtain ⟨T, _, hT, _, _⟩ := soundness_ty (sheafFriedman.{v, u} K A W) em_derivable em_derivable_within p
    (emptyValuation p) (valid_nil p _)
  exact ⟨T, hT, friedman_em.{v, u} K A W p _ 0 T hT⟩

end EMInstances

end SheafModel
