/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.WellOrder.Recursion
import Constructible.WellOrder.Universe.StepFormula

/-!
# The recursion of `(L_γ, <_L ∩ L_γ²)` along the stages as one formula, inside a universe

The general form of `Constructible.WellOrder.Recursion`: relative to `[Truth]` and over a universe
`M : Univ V S` with numerals `N : M.NatStages`. `NatStages.SeqSem` is the meaning of the formula `ltSeqF` of
`Constructible.WellOrder.Recursion`, with its unbounded quantifiers over a domain `D`. `NatStages.sat_ltSeqF`: in a
stage `L_δ` holding the parameters, `ltSeqF` means `SeqSem`.

In `SeqSem` the existence statements are under the modality, and "`γ` is no successor of a member" is
`J (∃ γ', …) → J False`.
-/

set_option linter.concreteInstances false

universe u

namespace Constructible.Univ

open Hierarchy (Form ltStepF renSq seqSuccF seqIsSuccF seqUnF seqLimF seqStepF seqTotF ltSeqF ltStepF_vlt ren1
  fOrd fOrd_vlt)
open Truth Constructible.Rel

variable [Truth] {V S : Type u} {M : Univ V S}

/-- If `P x ↔ Q x` for all `x` in `D`, then the statements `J (∃ x, D x ∧ P x)` and `J (∃ x, D x ∧ Q x)` are
equivalent. -/
theorem jex_congr {α : Type u} {D P Q : α → Prop} (h : ∀ x, D x → (P x ↔ Q x)) :
    J (∃ x, D x ∧ P x) ↔ J (∃ x, D x ∧ Q x) :=
  J_congr (exists_congr fun x => and_congr_right fun hx => h x hx)

/-- If `P x ↔ J (Q x)` for all `x` in `D`, then the statements `J (∃ x, D x ∧ P x)` and `J (∃ x, D x ∧ Q x)` are
equivalent. -/
theorem jex_congr_of_modal {α : Type u} {D P Q : α → Prop} (h : ∀ x, D x → (P x ↔ J (Q x))) :
    J (∃ x, D x ∧ P x) ↔ J (∃ x, D x ∧ Q x) :=
  ⟨fun k => bind k fun ⟨x, hx, hp⟩ => map (fun q => ⟨x, hx, q⟩) ((h x hx).1 hp),
    map fun ⟨x, hx, q⟩ => ⟨x, hx, (h x hx).2 (ret q)⟩⟩

section Meaning

variable {δ : V}

theorem cons_stage {x : S} {l : List S} (hx : M.stageLt δ x) (hl : ∀ y ∈ l, M.stageLt δ y) :
    ∀ y ∈ x :: l, M.stageLt δ y := cons_stageLt x l hx hl

theorem sat_fRel_domain (noLast : ∀ v, J (∃ w, M.o.lt v w)) {v : List S} (hv : ∀ x ∈ v, M.stageLt δ x)
    {ig ia ib : Nat} {g a c : S} (hg : v[ig]? = some g) (ha : v[ia]? = some a) (hc : v[ib]? = some c) :
    M.Sat δ (Hierarchy.L.fRel ig ia ib) v ↔ M.Rel g a c :=
  sat_fRel_stage noLast v ig ia ib g a c hv hg ha hc

theorem sat_fPair_domain (noLast : ∀ v, J (∃ w, M.o.lt v w)) {v : List S} (hv : ∀ x ∈ v, M.stageLt δ x)
    {ip ix iy : Nat} {p x y : S} (hp : v[ip]? = some p) (hx : v[ix]? = some x) (hy : v[iy]? = some y) :
    M.Sat δ (Form.fPair ip ix iy) v ↔ M.IsPair p x y :=
  sat_fPair_stage noLast v ip ix iy p x y hv hp hx hy

theorem sat_fSuccF_domain {v : List S} (hv : ∀ x ∈ v, M.stageLt δ x) {ia ib : Nat} {a c : S}
    (ha : v[ia]? = some a) (hc : v[ib]? = some c) :
    M.Sat δ (Form.fSuccF ia ib) v ↔ M.IsSuccSet a c :=
  (M.reflects_delta0 (Form.delta0_fSuccF ia ib) δ v hv).trans (M.sat_fSuccF ha hc)

end Meaning

namespace NatStages

variable (N : M.NatStages)

/-- The meaning of `ltSeqF`, with its unbounded quantifiers over `D`. -/
def SeqSem (D : S → Prop) (K E H b : S) : Prop :=
  M.IsOrd b ∧ (∀ γ, D γ → M.mem γ b → J (∃ z, D z ∧ ∃ A, D A ∧ ∃ R, D R ∧ M.Rel H γ z ∧
    M.IsPair z A R)) ∧
    ∀ γ, D γ → ∀ z, D z → ∀ A, D A → ∀ R, D R → M.Rel H γ z → M.IsPair z A R →
      M.mem γ b ∧
      (∀ γ', D γ' → ∀ z', D z' → ∀ A', D A' → ∀ R', D R' →
        M.mem γ' γ → M.IsSuccSet γ' γ → M.Rel H γ' z' → M.IsPair z' A' R' →
          SatR D M.mem Eq ltStepF ([R, A, A', R'] ++ N.ltPars K E)) ∧
      ((J (∃ γ', D γ' ∧ M.mem γ' γ ∧ M.IsSuccSet γ' γ) → J False) →
        (∀ x, D x → (M.mem x A ↔ J (∃ γ', D γ' ∧ ∃ z', D z' ∧ ∃ A', D A' ∧ ∃ R', D R' ∧
          M.mem γ' γ ∧ M.Rel H γ' z' ∧ M.IsPair z' A' R' ∧ M.mem x A'))) ∧
        (∀ x, D x → (M.mem x R ↔ J (∃ γ', D γ' ∧ ∃ z', D z' ∧ ∃ A', D A' ∧ ∃ R', D R' ∧
          M.mem γ' γ ∧ M.Rel H γ' z' ∧ M.IsPair z' A' R' ∧ M.mem x R'))))

variable (noLast : ∀ v, J (∃ w, M.o.lt v w))

section Tot

variable {δ : V} {K E H b : S} (hctx : ∀ x ∈ H :: b :: N.ltPars K E, M.stageLt δ x)

include noLast hctx in
theorem sat_seqTotF :
    M.Sat δ seqTotF (H :: b :: N.ltPars K E) ↔
      ∀ γ, M.stageLt δ γ → M.mem γ b → J (∃ z, M.stageLt δ z ∧ ∃ A, M.stageLt δ A ∧
        ∃ R, M.stageLt δ R ∧ M.Rel H γ z ∧ M.IsPair z A R) := by
  refine (SatR_all _ _).trans (forall_congr' fun γ => imp_congr_right fun hγ => ?_)
  refine (SatR_imp _ _ _).trans (imp_congr (SatR_mem_at rfl rfl) ?_)
  refine jex_congr_of_modal fun z hz => jex_congr_of_modal fun A hA => jex_congr fun R hR => ?_
  have hv := cons_stage hR (cons_stage hA (cons_stage hz (cons_stage hγ hctx)))
  exact and_congr (sat_fRel_domain noLast hv rfl rfl rfl) (sat_fPair_domain noLast hv rfl rfl rfl)

end Tot

section Step

variable {δ : V} {K E H b R A z γ : S}
  (hctx : ∀ x ∈ R :: A :: z :: γ :: H :: b :: N.ltPars K E, M.stageLt δ x)

include noLast hctx in
theorem sat_seqSuccF :
    M.Sat δ seqSuccF (R :: A :: z :: γ :: H :: b :: N.ltPars K E) ↔
      ∀ γ', M.stageLt δ γ' → ∀ z', M.stageLt δ z' → ∀ A', M.stageLt δ A' → ∀ R', M.stageLt δ R' →
        M.mem γ' γ → M.IsSuccSet γ' γ → M.Rel H γ' z' → M.IsPair z' A' R' →
          M.Sat δ ltStepF ([R, A, A', R'] ++ N.ltPars K E) := by
  refine (SatR_all _ _).trans (forall_congr' fun γ' => imp_congr_right fun h1 => ?_)
  refine (SatR_all _ _).trans (forall_congr' fun z' => imp_congr_right fun h2 => ?_)
  refine (SatR_all _ _).trans (forall_congr' fun A' => imp_congr_right fun h3 => ?_)
  refine (SatR_all _ _).trans (forall_congr' fun R' => imp_congr_right fun h4 => ?_)
  have hv := cons_stage h4 (cons_stage h3 (cons_stage h2 (cons_stage h1 hctx)))
  refine (SatR_imp _ _ _).trans ((imp_congr (and_congr (SatR_mem_at rfl rfl)
    (and_congr (sat_fSuccF_domain hv rfl rfl) (and_congr (sat_fRel_domain noLast hv rfl rfl rfl)
      (sat_fPair_domain noLast hv rfl rfl rfl))))
    (SatR_rename_lt ltStepF 12 renSq ([R, A, A', R'] ++ N.ltPars K E)
      (R' :: A' :: z' :: γ' :: R :: A :: z :: γ :: H :: b :: N.ltPars K E) ltStepF_vlt
      (fun i hi => by
        match i, hi with
        | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl
        | 6, _ => rfl | 7, _ => rfl | 8, _ => rfl | 9, _ => rfl | 10, _ => rfl | 11, _ => rfl))).trans ?_)
  exact ⟨fun h a b c d => h ⟨a, b, c, d⟩, fun h ⟨a, b, c, d⟩ => h a b c d⟩

include hctx in
theorem sat_seqIsSuccF :
    M.Sat δ seqIsSuccF (R :: A :: z :: γ :: H :: b :: N.ltPars K E) ↔
      J (∃ γ', M.stageLt δ γ' ∧ M.mem γ' γ ∧ M.IsSuccSet γ' γ) :=
  jex_congr fun _ h1 => and_congr (SatR_mem_at rfl rfl) (sat_fSuccF_domain (cons_stage h1 hctx) rfl rfl)

include noLast hctx in
theorem sat_seqUnionStage :
    M.Sat δ (seqUnF 2 1) (R :: A :: z :: γ :: H :: b :: N.ltPars K E) ↔
      ∀ x, M.stageLt δ x → (M.mem x A ↔ J (∃ γ', M.stageLt δ γ' ∧ ∃ z', M.stageLt δ z' ∧
        ∃ A', M.stageLt δ A' ∧ ∃ R', M.stageLt δ R' ∧
          M.mem γ' γ ∧ M.Rel H γ' z' ∧ M.IsPair z' A' R' ∧ M.mem x A')) := by
  refine (SatR_all _ _).trans (forall_congr' fun x => imp_congr_right fun hx => ?_)
  refine (SatR_iff _ _ _).trans (iff_congr (SatR_mem_at rfl rfl) ?_)
  refine jex_congr_of_modal fun γ' h1 => jex_congr_of_modal fun z' h2 => jex_congr_of_modal fun A' h3 =>
    jex_congr fun R' h4 => ?_
  have hv := cons_stage h4 (cons_stage h3 (cons_stage h2 (cons_stage h1 (cons_stage hx hctx))))
  exact and_congr (SatR_mem_at rfl rfl) (and_congr (sat_fRel_domain noLast hv rfl rfl rfl)
    (and_congr (sat_fPair_domain noLast hv rfl rfl rfl) (SatR_mem_at rfl rfl)))

include noLast hctx in
theorem sat_seqUnionOrder :
    M.Sat δ (seqUnF 1 0) (R :: A :: z :: γ :: H :: b :: N.ltPars K E) ↔
      ∀ x, M.stageLt δ x → (M.mem x R ↔ J (∃ γ', M.stageLt δ γ' ∧ ∃ z', M.stageLt δ z' ∧
        ∃ A', M.stageLt δ A' ∧ ∃ R', M.stageLt δ R' ∧
          M.mem γ' γ ∧ M.Rel H γ' z' ∧ M.IsPair z' A' R' ∧ M.mem x R')) := by
  refine (SatR_all _ _).trans (forall_congr' fun x => imp_congr_right fun hx => ?_)
  refine (SatR_iff _ _ _).trans (iff_congr (SatR_mem_at rfl rfl) ?_)
  refine jex_congr_of_modal fun γ' h1 => jex_congr_of_modal fun z' h2 => jex_congr_of_modal fun A' h3 =>
    jex_congr fun R' h4 => ?_
  have hv := cons_stage h4 (cons_stage h3 (cons_stage h2 (cons_stage h1 (cons_stage hx hctx))))
  exact and_congr (SatR_mem_at rfl rfl) (and_congr (sat_fRel_domain noLast hv rfl rfl rfl)
    (and_congr (sat_fPair_domain noLast hv rfl rfl rfl) (SatR_mem_at rfl rfl)))

end Step

section Whole

variable {δ : V} {K E H b : S} (hctx : ∀ x ∈ H :: b :: N.ltPars K E, M.stageLt δ x)

include noLast hctx in
theorem sat_seqStepF :
    M.Sat δ seqStepF (H :: b :: N.ltPars K E) ↔
      ∀ γ, M.stageLt δ γ → ∀ z, M.stageLt δ z → ∀ A, M.stageLt δ A → ∀ R, M.stageLt δ R →
        M.Rel H γ z → M.IsPair z A R →
        M.mem γ b ∧
        (∀ γ', M.stageLt δ γ' → ∀ z', M.stageLt δ z' → ∀ A', M.stageLt δ A' →
          ∀ R', M.stageLt δ R' →
          M.mem γ' γ → M.IsSuccSet γ' γ → M.Rel H γ' z' → M.IsPair z' A' R' →
            M.Sat δ ltStepF ([R, A, A', R'] ++ N.ltPars K E)) ∧
        ((J (∃ γ', M.stageLt δ γ' ∧ M.mem γ' γ ∧ M.IsSuccSet γ' γ) → J False) →
          (∀ x, M.stageLt δ x → (M.mem x A ↔ J (∃ γ', M.stageLt δ γ' ∧ ∃ z', M.stageLt δ z' ∧
            ∃ A', M.stageLt δ A' ∧ ∃ R', M.stageLt δ R' ∧
            M.mem γ' γ ∧ M.Rel H γ' z' ∧ M.IsPair z' A' R' ∧ M.mem x A'))) ∧
          (∀ x, M.stageLt δ x → (M.mem x R ↔ J (∃ γ', M.stageLt δ γ' ∧ ∃ z', M.stageLt δ z' ∧
            ∃ A', M.stageLt δ A' ∧ ∃ R', M.stageLt δ R' ∧
            M.mem γ' γ ∧ M.Rel H γ' z' ∧ M.IsPair z' A' R' ∧ M.mem x R')))) := by
  refine (SatR_all _ _).trans (forall_congr' fun γ => imp_congr_right fun h1 => ?_)
  refine (SatR_all _ _).trans (forall_congr' fun z => imp_congr_right fun h2 => ?_)
  refine (SatR_all _ _).trans (forall_congr' fun A => imp_congr_right fun h3 => ?_)
  refine (SatR_all _ _).trans (forall_congr' fun R => imp_congr_right fun h4 => ?_)
  have hv := cons_stage h4 (cons_stage h3 (cons_stage h2 (cons_stage h1 hctx)))
  have hlim : M.Sat δ seqLimF (R :: A :: z :: γ :: H :: b :: N.ltPars K E) ↔
      ((J (∃ γ', M.stageLt δ γ' ∧ M.mem γ' γ ∧ M.IsSuccSet γ' γ) → J False) →
        (∀ x, M.stageLt δ x → (M.mem x A ↔ J (∃ γ', M.stageLt δ γ' ∧ ∃ z', M.stageLt δ z' ∧
          ∃ A', M.stageLt δ A' ∧ ∃ R', M.stageLt δ R' ∧
          M.mem γ' γ ∧ M.Rel H γ' z' ∧ M.IsPair z' A' R' ∧ M.mem x A'))) ∧
        (∀ x, M.stageLt δ x → (M.mem x R ↔ J (∃ γ', M.stageLt δ γ' ∧ ∃ z', M.stageLt δ z' ∧
          ∃ A', M.stageLt δ A' ∧ ∃ R', M.stageLt δ R' ∧
          M.mem γ' γ ∧ M.Rel H γ' z' ∧ M.IsPair z' A' R' ∧ M.mem x R')))) :=
    (SatR_imp _ _ _).trans (imp_congr (imp_congr (N.sat_seqIsSuccF hv) Iff.rfl)
      (and_congr (N.sat_seqUnionStage noLast hv) (N.sat_seqUnionOrder noLast hv)))
  refine (SatR_imp _ _ _).trans ((imp_congr (and_congr (sat_fRel_domain noLast hv rfl rfl rfl)
    (sat_fPair_domain noLast hv rfl rfl rfl))
    (and_congr (SatR_mem_at rfl rfl) (and_congr (N.sat_seqSuccF noLast hv) hlim))).trans ?_)
  exact ⟨fun h a b => h ⟨a, b⟩, fun h ⟨a, b⟩ => h a b⟩

include noLast hctx in
/-- **The meaning of `ltSeqF`** in a stage holding its parameters. -/
theorem sat_ltSeqF :
    M.Sat δ ltSeqF (H :: b :: N.ltPars K E) ↔ N.SeqSem (M.stageLt δ) K E H b := by
  have hb : M.stageLt δ b := hctx b (by simp)
  have hord : M.Sat δ (Form.rename ren1 fOrd) (H :: b :: N.ltPars K E) ↔ M.IsOrd b :=
    (SatR_rename_lt fOrd 1 ren1 [b] _ fOrd_vlt (fun i hi => by
      match i, hi with
      | 0, _ => rfl)).trans (M.sat_fOrd_iff δ hb)
  exact and_congr hord (and_congr (N.sat_seqTotF noLast hctx) (N.sat_seqStepF noLast hctx))

end Whole

end NatStages

end Constructible.Univ
