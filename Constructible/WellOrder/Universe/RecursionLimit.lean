/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.WellOrder.RecursionLimit
import Constructible.WellOrder.Universe.RecursionComplete

/-!
# Collecting the recursion of the order at a limit, inside a universe

The general form of `Constructible.WellOrder.RecursionLimit`: relative to `[Truth]` and over a universe
`M : Univ V S` with numerals `N : M.NatStages`. `NatStages.sat_seqMemF` and `NatStages.sat_seqUnionF` give the
meaning, in a stage holding the parameters, of the formulas `seqMemF` and `seqUnionF` of that module, with the
quantifiers over `H, b, γ, z, A, R` relativized to the stage and under the modality.
-/

set_option linter.concreteInstances false

universe u

namespace Constructible.Univ.NatStages

open Hierarchy (Form seqMemF seqUnionF renMem ltSeqF ltSeqF_vlt)
open Truth Constructible.Rel

variable [Truth] {V S : Type u} {M : Univ V S} (N : M.NatStages) (noLast : ∀ v, J (∃ w, M.o.lt v w))

variable {δ : V} {K E q bv : S} (hctx : ∀ x ∈ q :: bv :: N.ltPars K E, M.stageLt δ x)

include noLast hctx in
theorem sat_seqMemF :
    M.Sat δ seqMemF (q :: bv :: N.ltPars K E) ↔
      J (∃ H, M.stageLt δ H ∧ ∃ b, M.stageLt δ b ∧ ∃ γ, M.stageLt δ γ ∧ ∃ z, M.stageLt δ z ∧
        ∃ A, M.stageLt δ A ∧ ∃ R, M.stageLt δ R ∧
          N.SeqSem (M.stageLt δ) K E H b ∧ M.mem γ bv ∧ M.IsPair q γ z ∧ M.Rel H γ z ∧
            M.IsPair z A R) := by
  refine jex_congr_of_modal fun H h1 => jex_congr_of_modal fun b h2 => jex_congr_of_modal fun γ h3 =>
    jex_congr_of_modal fun z h4 => jex_congr_of_modal fun A h5 => jex_congr fun R h6 => ?_
  have hv := cons_stage h6 (cons_stage h5 (cons_stage h4 (cons_stage h3 (cons_stage h2
    (cons_stage h1 hctx)))))
  have hHb : ∀ x ∈ H :: b :: N.ltPars K E, M.stageLt δ x :=
    cons_stage h1 (cons_stage h2 fun x hx => hctx x (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ hx)))
  exact and_congr
    ((SatR_rename_lt ltSeqF 10 renMem (H :: b :: N.ltPars K E) _ ltSeqF_vlt (fun i hi => by
      match i, hi with
      | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl
      | 6, _ => rfl | 7, _ => rfl | 8, _ => rfl | 9, _ => rfl)).trans (N.sat_ltSeqF noLast hHb))
    (and_congr (SatR_mem_at rfl rfl) (and_congr (sat_fPair_domain noLast hv rfl rfl rfl)
      (and_congr (sat_fRel_domain noLast hv rfl rfl rfl) (sat_fPair_domain noLast hv rfl rfl rfl))))

include noLast hctx in
theorem sat_seqUnionF :
    M.Sat δ seqUnionF (q :: bv :: N.ltPars K E) ↔
      J (∃ H, M.stageLt δ H ∧ ∃ b, M.stageLt δ b ∧ ∃ γ, M.stageLt δ γ ∧ ∃ z, M.stageLt δ z ∧
        ∃ A, M.stageLt δ A ∧ ∃ R, M.stageLt δ R ∧
          N.SeqSem (M.stageLt δ) K E H b ∧ M.mem γ bv ∧ M.Rel H γ z ∧ M.IsPair z A R ∧
            M.mem q R) := by
  refine jex_congr_of_modal fun H h1 => jex_congr_of_modal fun b h2 => jex_congr_of_modal fun γ h3 =>
    jex_congr_of_modal fun z h4 => jex_congr_of_modal fun A h5 => jex_congr fun R h6 => ?_
  have hv := cons_stage h6 (cons_stage h5 (cons_stage h4 (cons_stage h3 (cons_stage h2
    (cons_stage h1 hctx)))))
  have hHb : ∀ x ∈ H :: b :: N.ltPars K E, M.stageLt δ x :=
    cons_stage h1 (cons_stage h2 fun x hx => hctx x (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ hx)))
  exact and_congr
    ((SatR_rename_lt ltSeqF 10 renMem (H :: b :: N.ltPars K E) _ ltSeqF_vlt (fun i hi => by
      match i, hi with
      | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl
      | 6, _ => rfl | 7, _ => rfl | 8, _ => rfl | 9, _ => rfl)).trans (N.sat_ltSeqF noLast hHb))
    (and_congr (SatR_mem_at rfl rfl) (and_congr (sat_fRel_domain noLast hv rfl rfl rfl)
      (and_congr (sat_fPair_domain noLast hv rfl rfl rfl) (SatR_mem_at rfl rfl))))

end Constructible.Univ.NatStages
