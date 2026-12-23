/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.Coding.ExactSatisfaction
import Constructible.WellOrder.Universe.SuccessorStep

/-!
# Exact satisfaction sets and the step formulas, inside a universe

The general form of `Constructible.Coding.ExactSatisfaction`: relative to `[Truth]` and over a universe
`M : Univ V S` with numerals `N : M.NatStages`. The module defines the exact satisfaction set (`NatStages.SatExact`)
and the exact triple set (`NatStages.IsDefTripleSet`) of a set `A`, proves their uniqueness, and gives the meaning of
the step formulas in a stage holding the parameters: `succStepF` (`NatStages.sat_succStepF`), `defTripleStepF`
(`NatStages.sat_defTripleStepF`), `valStepF` (`NatStages.sat_valStepF`), `satStepF` (`NatStages.sat_satStepF`) and
`defStepF` (`NatStages.sat_defStepF`). The formulas are those of `Constructible.Coding.ExactSatisfaction`.

Each step formula says that the members of a set `X` are the `p` with a property `P`. Both `p ∈ X` and `P p` place `p`
in the stage (`sat_allIff`), so the proof does not distinguish whether `p` lies in the stage.
-/

set_option linter.concreteInstances false

universe u

namespace Constructible.Univ

open Hierarchy (Form succStepF succSetF renSt succSetF_vlt defTripleStepF defTripleF renDS defTripleF_vlt
  delta0_defTripleF valStepF renVS valF_vlt defStepF renDF defF_vlt satStepF renTS renKV pairKVF satT_vlt pairKVF_vlt)
open Hierarchy.L (valF delta0_valF defF delta0_defF satT satG delta0_satG)
open Truth Constructible.Rel

variable [Truth] {V S : Type u} {M : Univ V S}

/-- **"`X` is the set defined by `ψ`" as a formula**: in a stage holding `X`, if `ψ` at `p :: X :: l` means
`P p` for `p` in the stage, and `P` holds only in the stage, then `∀ p (p ∈ X ↔ ψ)` means that the members of
`X` are the `p` with `P p`. -/
theorem sat_allIff {δ : V} {X : S} {l : List S} {ψ : Form} {P : S → Prop} (hXδ : M.stageLt δ X)
    (step : ∀ p, M.stageLt δ p → (SatR (M.stageLt δ) M.mem Eq ψ (p :: X :: l) ↔ P p))
    (hP : ∀ p, P p → M.stageLt δ p) :
    SatR (M.stageLt δ) M.mem Eq (.all (.iff (.mem 0 1) ψ)) (X :: l) ↔ ∀ p, M.mem p X ↔ P p := by
  have e : ∀ p, SatR (M.stageLt δ) M.mem Eq (.iff (.mem 0 1) ψ) (p :: X :: l) ↔
      (M.mem p X ↔ SatR (M.stageLt δ) M.mem Eq ψ (p :: X :: l)) := fun p =>
    (SatR_iff _ _ _).trans (iff_congr (SatR_mem_at rfl rfl) Iff.rfl)
  refine (SatR_all _ _).trans ⟨fun h p => ⟨fun hp => ?_, fun hp => ?_⟩, fun h p hp => ?_⟩
  · have hpδ := M.trans_stage hXδ hp
    exact (step p hpδ).1 (((e p).1 (h p hpδ)).1 hp)
  · have hpδ := hP p hp
    exact ((e p).1 (h p hpδ)).2 ((step p hpδ).2 hp)
  · exact (e p).2 ((h p).trans (step p hp).symm)

/-- `F` is the sequence of the exact order sets below `μ`: its members are pairs `(L_v ∩ Ord, R_v)` with
`v < μ` and `R_v` exactly the order on `L_v`, one for every `v < μ`. -/
def IsLtSeq (M : Univ V S) (μ : V) (F : S) : Prop :=
  (∀ q, M.mem q F → J (∃ v R, M.o.lt v μ ∧ M.IsPair q (M.ordL v) R ∧ M.ExactLt v R)) ∧
    ∀ v, M.o.lt v μ → J (∃ R, M.Rel F (M.ordL v) R)

/-- **The sequence of the exact order sets is unique.** -/
theorem isLtSeq_unique (noLast : ∀ v, J (∃ w, M.o.lt v w)) {μ : V} {F F' : S} (h : M.IsLtSeq μ F)
    (h' : M.IsLtSeq μ F') : F = F' := by
  have half : ∀ {F F' : S}, M.IsLtSeq μ F → M.IsLtSeq μ F' → ∀ q, M.mem q F → M.mem q F' := by
    intro F F' h h' q hq
    jobtain ⟨v, R, hvμ, hpair, hR⟩ := h.1 q hq
    jobtain ⟨R', hrel⟩ := h'.2 v hvμ
    jobtain ⟨q', hq'F, hpair'⟩ := hrel
    jobtain ⟨v', R'', -, hpair'', hR''⟩ := h'.1 q' hq'F
    obtain ⟨hvv, e⟩ := M.pair_inj noLast hpair' hpair''
    subst e
    have e := M.ordL_injective hvv
    subst e
    have e : R = R' := exactLt_unique hR hR''
    subst e
    have e : q = q' := M.pair_unique hpair hpair'
    subst e
    exact hq'F
  exact M.ext F F' fun q => ⟨half h h' q, half h' h q⟩

/-- **The limit step from the sequence**: at a limit `μ`, the sequence of the exact order sets below `μ` yields
one at `μ` (`exists_exactLt_seq`). -/
theorem exists_exactLt_of_isLtSeq (noLast : ∀ v, J (∃ w, M.o.lt v w)) {μ : V} (hμ : M.o.IsLimit μ) {F : S}
    (h : M.IsLtSeq μ F) : J (∃ U : S, M.ExactLt μ U) :=
  exists_exactLt_seq noLast hμ h.1 h.2

namespace NatStages

variable (N : M.NatStages)

/-- `T` is exactly the satisfaction set of `(A, ∈)`: its members are the pairs `(⌜ψ⌝, s)` with `s` the valuation
code of a list `v` over `A` and `(A, ∈) ⊨ ψ[v]`. -/
def SatExact (A T : S) : Prop :=
  ∀ p, M.mem p T ↔ J (∃ ψ d s v, N.IsCode d ψ ∧ N.IsValCode s v ∧ (∀ x ∈ v, M.mem x A) ∧
    M.IsPair p d s ∧ M.SatIn A ψ v)

/-- **The exact satisfaction set is unique.** -/
theorem satExact_unique {A T T' : S} (h : N.SatExact A T) (h' : N.SatExact A T') : T = T' :=
  M.ext T T' fun p => (h p).trans (h' p).symm

/-- `DT` is exactly the set of the defining triples of `Def(A)` (the set of `exists_defTripleSet`). -/
def IsDefTripleSet (A DT : S) : Prop :=
  ∀ p, M.mem p DT ↔ J (∃ x c a q φ av, M.IsPair q x c ∧ M.IsPair p q a ∧ N.IsCode c φ ∧
    N.IsValCode a av ∧ (∀ y ∈ av, M.mem y A) ∧
      ∀ z, M.mem z x ↔ M.mem z A ∧ M.SatIn A φ (z :: av))

/-- **The triple set is unique.** -/
theorem isDefTripleSet_unique {A DT DT' : S} (h : N.IsDefTripleSet A DT) (h' : N.IsDefTripleSet A DT') : DT = DT' :=
  M.ext DT DT' fun p => (h p).trans (h' p).symm

/-- **The code set is unique.** -/
theorem codeSet_unique {K K' : S} (h : ∀ c, M.mem c K ↔ J (∃ φ, N.IsCode c φ))
    (h' : ∀ c, M.mem c K' ↔ J (∃ φ, N.IsCode c φ)) : K = K' :=
  M.ext K K' fun c => (h c).trans (h' c).symm

/-- **The code order set is unique.** -/
theorem codeOrderSet_unique {E E' : S}
    (h : ∀ p, M.mem p E ↔ J (∃ φ ψ c d, N.IsCode c φ ∧ N.IsCode d ψ ∧ M.IsPair p c d ∧ formLt φ ψ))
    (h' : ∀ p, M.mem p E' ↔ J (∃ φ ψ c d, N.IsCode c φ ∧ N.IsCode d ψ ∧ M.IsPair p c d ∧ formLt φ ψ)) :
    E = E' :=
  M.ext E E' fun p => (h p).trans (h' p).symm

/-- **The valuation set is unique.** -/
theorem valSet_unique {A X X' : S}
    (h : ∀ s, M.mem s X ↔ J (∃ v : List S, (∀ x ∈ v, M.mem x A) ∧ N.IsValCode s v))
    (h' : ∀ s, M.mem s X' ↔ J (∃ v : List S, (∀ x ∈ v, M.mem x A) ∧ N.IsValCode s v)) : X = X' :=
  M.ext X X' fun s => (h s).trans (h' s).symm

variable (noLast : ∀ v, J (∃ w, M.o.lt v w))

include noLast

/-- **"`R'` is the successor step of `R`" as a formula**: in a limit stage `L_δ` above `ω` and `w + 1` holding
the data, `succStepF` holds of `R'` iff `R'` is exactly the order on `L_{w+1}`. -/
theorem sat_succStepF {w w' δ : V} (hs : M.o.IsSucc w w') (hδ : M.o.IsLimit δ)
    (hom : M.o.lt N.om δ) (hwδ : M.o.lt w' δ) {DT E R R' : S}
    (hDT : ∀ p, M.mem p DT ↔ J (∃ x c a q φ av, M.IsPair q x c ∧ M.IsPair p q a ∧ N.IsCode c φ ∧
      N.IsValCode a av ∧ (∀ y ∈ av, M.mem y (M.stageSet w)) ∧
        ∀ z, M.mem z x ↔ M.mem z (M.stageSet w) ∧ M.SatIn (M.stageSet w) φ (z :: av)))
    (hcode : ∀ v : List S, (∀ x ∈ v, M.mem x (M.stageSet w)) → J (∃ s, N.IsValCode s v))
    (hE : ∀ p, M.mem p E ↔ J (∃ φ ψ c d, N.IsCode c φ ∧ N.IsCode d ψ ∧ M.IsPair p c d ∧ formLt φ ψ))
    (hR : ∀ x y, M.stageLt w x → M.stageLt w y → (M.Rel R x y ↔ M.lt x y))
    (hDTδ : M.stageLt δ DT) (hEδ : M.stageLt δ E) (hRδ : M.stageLt δ R) (hR'δ : M.stageLt δ R') :
    M.Sat δ succStepF [R', M.stageSet w', M.stageSet w, DT, E, R] ↔ M.ExactLt w' R' := by
  have key := N.sat_succSetF noLast hs hom hwδ hDT hcode hE hR hDTδ hEδ hRδ
  have up : ∀ {z : S}, M.stageLt w' z → M.stageLt δ z := fun h => M.stageLt_mono (M.o.le_of_lt hwδ) h
  refine sat_allIff (P := fun p => J (∃ x y, M.stageLt w' x ∧ M.stageLt w' y ∧ M.IsPair p x y ∧ M.lt x y))
    hR'δ (fun p hp => ?_) (fun p hp => ?_)
  · exact (SatR_rename_lt succSetF 6 renSt [p, M.stageSet w', M.stageSet w, DT, E, R] _ succSetF_vlt
      (fun i hi => by
        match i, hi with
        | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl)).trans
      (key p hp)
  · jobtain ⟨x, y, hx, hy, hpair, -⟩ := hp
    jobtain ⟨p', hpair', hp'δ⟩ := M.lim_pair hδ (up hx) (up hy)
    exact M.pair_unique hpair' hpair ▸ hp'δ

/-- **"`DT` is the triple set of `A`" as a formula**: in a limit stage holding the parameters, with the
satisfaction relation `T`, the valuations `X`, the codes `K` and `D = Def(A)`, `defTripleStepF` holds of `DT` iff `DT`
is the exact triple set of `A` (`IsDefTripleSet`). -/
theorem sat_defTripleStepF {δ : V} (hδ : M.o.IsLimit δ) {A T X K D DT : S}
    (hT : ∀ ψ d s v, N.IsCode d ψ → N.IsValCode s v → (∀ x ∈ v, M.mem x A) →
      (M.Rel T d s ↔ M.SatIn A ψ v))
    (hX : ∀ s, M.mem s X ↔ J (∃ v : List S, (∀ x ∈ v, M.mem x A) ∧ N.IsValCode s v))
    (hcode : ∀ v : List S, (∀ x ∈ v, M.mem x A) → J (∃ s, N.IsValCode s v))
    (hK : ∀ c, M.mem c K ↔ J (∃ φ, N.IsCode c φ)) (hD : ∀ y, M.mem y D ↔ M.DefMem A y)
    (hctx : ∀ z ∈ [DT, D, A, T, X, K, N.omega, N.numeral 0], M.stageLt δ z) :
    M.Sat δ defTripleStepF [DT, D, A, T, X, K, N.omega, N.numeral 0] ↔ N.IsDefTripleSet A DT := by
  have hDTδ : M.stageLt δ DT := hctx DT (by simp)
  have hDδ : M.stageLt δ D := hctx D (by simp)
  have hKδ : M.stageLt δ K := hctx K (by simp)
  have hXδ : M.stageLt δ X := hctx X (by simp)
  refine sat_allIff (P := fun p => J (∃ x c a q φ av, M.IsPair q x c ∧ M.IsPair p q a ∧ N.IsCode c φ ∧
    N.IsValCode a av ∧ (∀ y ∈ av, M.mem y A) ∧ ∀ z, M.mem z x ↔ M.mem z A ∧ M.SatIn A φ (z :: av)))
    hDTδ (fun p hp => ?_) (fun p hp => ?_)
  · have h8 : ∀ z ∈ [p, D, A, T, X, K, N.omega, N.numeral 0], M.stageLt δ z :=
      cons_stageLt p _ hp fun z hz => hctx z (List.mem_cons_of_mem _ hz)
    exact (SatR_rename_lt defTripleF 8 renDS [p, D, A, T, X, K, N.omega, N.numeral 0] _ defTripleF_vlt (fun i hi => by
        match i, hi with
        | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl
        | 6, _ => rfl | 7, _ => rfl)).trans
      ((M.reflects_delta0 delta0_defTripleF δ _ h8).trans (N.sat_defTripleF_iff noLast hT hX hcode hK hD p))
  · jobtain ⟨x, c, a, q, φ, av, hq, hp, hφ, ha, hav, hx⟩ := hp
    have hxδ := M.trans_stage hDδ ((hD x).2 (ret ⟨φ, av, hav, hx⟩))
    have hcδ := M.trans_stage hKδ ((hK c).2 (ret ⟨φ, hφ⟩))
    have haδ := M.trans_stage hXδ ((hX a).2 (ret ⟨av, hav, ha⟩))
    jobtain ⟨q', hq', hq'δ⟩ := M.lim_pair hδ hxδ hcδ
    have e : q' = q := M.pair_unique hq' hq
    subst e
    jobtain ⟨p', hp', hp'δ⟩ := M.lim_pair hδ hq'δ haδ
    exact M.pair_unique hp' hp ▸ hp'δ

/-- The meaning of `valF`: the valuation codes of lists over `A`. -/
theorem sat_valF_iff (s A : S) :
    M.SatU valF [s, N.omega, A] ↔ J (∃ v : List S, (∀ x ∈ v, M.mem x A) ∧ N.IsValCode s v) := by
  refine (N.sat_valF noLast s A).trans ⟨fun h => ?_, fun h => ?_⟩
  · jobtain ⟨k, hk⟩ := h
    exact map (fun ⟨v, _, hvA, hcode⟩ => ⟨v, hvA, hcode⟩) (N.isFun_valCode noLast hk)
  · jobtain ⟨v, hvA, hcode⟩ := h
    exact ret ⟨v.length, N.valCode_isFun noLast hcode hvA⟩

/-- **"`X` is the set of valuation codes over `A`" as a formula**, in a limit stage above `ω` holding `X` and
`A`. -/
theorem sat_valStepF {δ : V} (hδ : M.o.IsLimit δ) (hom : M.o.lt N.om δ) {X A : S}
    (hXδ : M.stageLt δ X) (hAδ : M.stageLt δ A) :
    M.Sat δ valStepF [X, N.omega, A] ↔
      ∀ s, M.mem s X ↔ J (∃ v : List S, (∀ x ∈ v, M.mem x A) ∧ N.IsValCode s v) := by
  have hωδ : M.stageLt δ N.omega := N.omega_stage hom
  refine sat_allIff (P := fun s => J (∃ v : List S, (∀ x ∈ v, M.mem x A) ∧ N.IsValCode s v))
    hXδ (fun s hs => ?_) (fun s hs => ?_)
  · have h3 : ∀ z ∈ [s, N.omega, A], M.stageLt δ z :=
      cons_stageLt s _ hs (cons_stageLt _ _ hωδ (cons_stageLt _ _ hAδ fun _ h => nomatch h))
    exact (SatR_rename_lt valF 3 renVS [s, N.omega, A] _ valF_vlt (fun i hi => by
        match i, hi with
        | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl)).trans
      ((M.reflects_delta0 delta0_valF δ _ h3).trans (N.sat_valF_iff noLast s A))
  · jobtain ⟨v, hvA, hcode⟩ := hs
    jobtain ⟨s₀, hs₀, hs₀δ⟩ := N.exists_valCode hδ hom v (fun x hx => M.trans_stage hAδ (hvA x hx))
    exact N.valCode_unique hs₀ hcode ▸ hs₀δ

/-- The meaning of `pairKVF`: `p = (d, s)` with `d ∈ K` and `s ∈ X`. -/
theorem sat_pairKVF (p K X : S) :
    M.SatU pairKVF [p, K, X] ↔ J (∃ d, M.mem d K ∧ ∃ s, M.mem s X ∧ M.IsPair p d s) :=
  satJ_bex rfl fun _ => satJ_bex rfl fun _ => satJ_of (M.sat_fPair noLast rfl rfl rfl)

/-- **"`T` is the satisfaction set of `A`" as a formula**: in a limit stage `L_δ` above `ω` holding `T`, `K`
(the formula codes), `X` (the valuation codes over `A`) and `A`, `satStepF` holds of `T` iff `T` is the exact
satisfaction set of `A` (`SatExact`). -/
theorem sat_satStepF {δ : V} (hδ : M.o.IsLimit δ) (hom : M.o.lt N.om δ) {T K X A : S}
    (hK : ∀ c, M.mem c K ↔ J (∃ φ, N.IsCode c φ))
    (hX : ∀ s, M.mem s X ↔ J (∃ v : List S, (∀ x ∈ v, M.mem x A) ∧ N.IsValCode s v))
    (hTδ : M.stageLt δ T) (hKδ : M.stageLt δ K) (hXδ : M.stageLt δ X) (hAδ : M.stageLt δ A) :
    M.Sat δ satStepF [T, K, X, A, N.omega, N.numeral 0, N.numeral 1, N.numeral 2, N.numeral 3, N.numeral 4] ↔
      N.SatExact A T := by
  have hωδ : M.stageLt δ N.omega := N.omega_stage hom
  have hN := N.numeral_stage_om hom
  have hcode : ∀ v : List S, (∀ x ∈ v, M.mem x A) → J (∃ s, N.IsValCode s v) := fun v hv =>
    map (fun ⟨s, hs, _⟩ => ⟨s, hs⟩) (N.exists_valCode hδ hom v (fun x hx => M.trans_stage hAδ (hv x hx)))
  let ps : List S := [X, A, N.omega, N.numeral 0, N.numeral 1, N.numeral 2, N.numeral 3, N.numeral 4]
  have hps : ∀ x ∈ ps, M.stageLt δ x := by
    intro x hx
    simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hXδ
    · exact hAδ
    · exact hωδ
    all_goals exact hN _
  have hR := M.reflects_delta0 delta0_satG δ
  refine sat_allIff (P := fun p => J (∃ ψ d s v, N.IsCode d ψ ∧ N.IsValCode s v ∧ (∀ x ∈ v, M.mem x A) ∧
    M.IsPair p d s ∧ M.SatIn A ψ v)) hTδ (fun p hp => ?_) (fun p hp => ?_)
  · have hp3 : ∀ z ∈ [p, K, X], M.stageLt δ z :=
      cons_stageLt p _ hp (cons_stageLt _ _ hKδ (cons_stageLt _ _ hXδ fun _ h => nomatch h))
    have hkv : SatR (M.stageLt δ) M.mem Eq (Form.rename renKV pairKVF)
        (p :: [T, K, X, A, N.omega, N.numeral 0, N.numeral 1, N.numeral 2, N.numeral 3, N.numeral 4]) ↔
        J (∃ d, M.mem d K ∧ ∃ s, M.mem s X ∧ M.IsPair p d s) :=
      (SatR_rename_lt pairKVF 3 renKV [p, K, X] _ pairKVF_vlt (fun i hi => by
        match i, hi with
        | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl)).trans
      ((M.reflects_delta0 (φ := pairKVF) (Form.delta0_bex (Form.delta0_bex (Form.delta0_fPair 2 1 0))) δ _
        hp3).trans (sat_pairKVF noLast p K X))
    have hsatT : SatR (M.stageLt δ) M.mem Eq (Form.rename renTS satT)
        (p :: [T, K, X, A, N.omega, N.numeral 0, N.numeral 1, N.numeral 2, N.numeral 3, N.numeral 4]) ↔
        J (∃ C, M.stageLt δ C ∧ J (∃ t, M.stageLt δ t ∧
          (M.CorrectSem t C X A N.omega (N.numeral 0) (N.numeral 1) (N.numeral 2) (N.numeral 3) (N.numeral 4) ∧
            J (∃ d, M.mem d C ∧ ∃ s, M.mem s X ∧ M.IsPair p d s ∧ M.Rel t d s)))) := by
      refine (SatR_rename_lt satT 9 renTS (p :: ps) _ satT_vlt (fun i hi => by
        match i, hi with
        | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl
        | 6, _ => rfl | 7, _ => rfl | 8, _ => rfl)).trans ?_
      refine J_congr (exists_congr fun C => and_congr_right fun hC => J_congr (exists_congr fun t =>
        and_congr_right fun ht => ?_))
      have hval : ∀ x ∈ t :: C :: p :: ps, M.stageLt δ x :=
        cons_stageLt t _ ht (cons_stageLt C _ hC (cons_stageLt p _ hp hps))
      exact (hR _ hval).trans (N.sat_satG noLast t C p X A)
    refine (and_congr hsatT hkv).trans ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨h1, h2⟩ := h
      jobtain ⟨C, _, h1⟩ := h1
      jobtain ⟨t, _, hc, h1⟩ := h1
      jobtain ⟨d', hd'C, s', _, hpds', hrel⟩ := h1
      jobtain ⟨d, hdK, s, hsX, hpds⟩ := h2
      obtain ⟨e1, e2⟩ := M.pair_inj noLast hpds hpds'
      subst e1 e2
      jobtain ⟨ψ, hψ⟩ := (hK d).1 hdK
      jobtain ⟨v, hvA, hsv⟩ := (hX s).1 hsX
      exact ret ⟨ψ, d, s, v, hψ, hsv, hvA, hpds,
        (N.correct_sound noLast hX hcode hc ψ d hψ hd'C s v hsv hvA).1 hrel⟩
    · have h2 : J (∃ d, M.mem d K ∧ ∃ s, M.mem s X ∧ M.IsPair p d s) := by
        jobtain ⟨ψ, d, s, v, hψ, hsv, hvA, hpds, -⟩ := h
        exact ret ⟨d, (hK d).2 (ret ⟨ψ, hψ⟩), s, (hX s).2 (ret ⟨v, hvA, hsv⟩), hpds⟩
      refine ⟨?_, h2⟩
      jobtain ⟨ψ, d, s, v, hψ, hsv, hvA, hpds, hsat⟩ := h
      jobtain ⟨t, C, hinv, htδ, hCδ, hdC⟩ := N.exists_exact noLast hX hcode hδ hom hAδ hXδ ψ d hψ
      have hc := N.isExactOn_correct noLast hX hcode hinv
      have hrel := (N.correct_sound noLast hX hcode hc ψ d hψ hdC s v hsv hvA).2 hsat
      have hsX : M.mem s X := (hX s).2 (ret ⟨v, hvA, hsv⟩)
      exact ret ⟨C, hCδ, ret ⟨t, htδ, hc, ret ⟨d, hdC, s, hsX, hpds, hrel⟩⟩⟩
  · jobtain ⟨ψ, d, s, v, hψ, hsv, hvA, hpds, -⟩ := hp
    have hdδ := M.trans_stage hKδ ((hK d).2 (ret ⟨ψ, hψ⟩))
    have hsδ := M.trans_stage hXδ ((hX s).2 (ret ⟨v, hvA, hsv⟩))
    jobtain ⟨p', hp', hp'δ⟩ := M.lim_pair hδ hdδ hsδ
    exact M.pair_unique hp' hpds ▸ hp'δ

/-- **"`D = Def(A)`" as a formula, for any `T`, `X`, `K`** with the properties of the satisfaction relation,
the valuations and the codes of `A`: in a stage holding the parameters and the members of `Def(A)`, `defStepF`
holds of `D` iff `D = Def(A)`. -/
theorem sat_defStepF {δ : V} {A T X K D : S}
    (hT : ∀ ψ d s v, N.IsCode d ψ → N.IsValCode s v → (∀ x ∈ v, M.mem x A) →
      (M.Rel T d s ↔ M.SatIn A ψ v))
    (hX : ∀ s, M.mem s X ↔ J (∃ v : List S, (∀ x ∈ v, M.mem x A) ∧ N.IsValCode s v))
    (hcode : ∀ v : List S, (∀ x ∈ v, M.mem x A) → J (∃ s, N.IsValCode s v))
    (hK : ∀ c, M.mem c K ↔ J (∃ φ, N.IsCode c φ))
    (hctx : ∀ z ∈ [D, A, T, X, K, N.omega, N.numeral 0], M.stageLt δ z)
    (hdef : ∀ y, M.DefMem A y → M.stageLt δ y) :
    M.Sat δ defStepF [D, A, T, X, K, N.omega, N.numeral 0] ↔ ∀ y, M.mem y D ↔ M.DefMem A y := by
  have hDδ : M.stageLt δ D := hctx D (by simp)
  refine sat_allIff (P := fun y => M.DefMem A y) hDδ (fun y hy => ?_) hdef
  have h7 : ∀ z ∈ [y, A, T, X, K, N.omega, N.numeral 0], M.stageLt δ z :=
    cons_stageLt y _ hy fun z hz => hctx z (List.mem_cons_of_mem _ hz)
  exact (SatR_rename_lt defF 7 renDF [y, A, T, X, K, N.omega, N.numeral 0] _ defF_vlt (fun i hi => by
      match i, hi with
      | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl
      | 6, _ => rfl)).trans
    ((M.reflects_delta0 delta0_defF δ _ h7).trans
      ((M.sat_defF noLast y A T X K N.omega (N.numeral 0)).trans (N.defSem_iff noLast hT hX hcode hK y)))

end NatStages

end Constructible.Univ
