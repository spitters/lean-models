/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.StageFormula.FromStage
import Constructible.Condensation.StageClosed

/-!
# Completeness of `y = L_b` started at `L_c`

The statements are relative to `[Truth]` and over a universe `M : Univ V S` with numerals
`N : M.NatStages`; the classical `L.isSucc_of_succSet` is recovered at `Univ.classic em o`.

Fix a stage `c` above `ω` whose `L_c` contains the codes of all formulas. For `c ≤ v`, `F_v` is the
function `⟨L_w | c ≤ w ≤ v⟩` as a set of pairs `(ordL w, L_w)`.

* `isSucc_of_succSet`: the successor relation of ordinals of stages is that of the stages;
* `IsSeqOn P F`: `F` is the function `⟨L_w | P w⟩`; `seq_insert`: such a function is extended by one stage
  in a limit stage;
* `stageEqFrom_complete_of`: in a limit stage `L_λ`, `c ≤ v < λ`, containing `F_v`, the statement
  `N.StageEqFromSem` holds at `(L_v, ordL v)`: the witnesses of each step (valuation set and
  satisfaction relation of `L_w`) lie eight successor stages above `L_w`, below `λ`.

Counterpart: Devlin, *Constructibility*, II.2 (the function `α ↦ L_α` is `Σ₁` over limit levels
`L_λ`, `λ > ω`, completeness direction); Jech, *Set Theory*, Lemma 13.14.
-/

set_option linter.concreteInstances false

universe u

namespace Constructible.Univ

open Hierarchy (Form)
open Truth Constructible.Rel

variable [Truth] {V S : Type u} (M : Univ V S)

theorem not_lt_of_le {c w : V} (h : M.o.le c w) : M.o.lt w c → J False := fun k =>
  M.o.irrefl _ (M.o.lt_of_le_of_lt h k)

/-- Every stage below a limit `μ` has a successor below `μ`. -/
theorem exists_succ_lt {μ x : V} (hl : M.o.IsLimit μ) (hx : M.o.lt x μ) :
    J (∃ y, M.o.IsSucc x y ∧ M.o.lt y μ) := by
  jobtain ⟨x', hxx', hx'⟩ := hl x hx
  exact map (fun ⟨y, hy, hyx'⟩ => ⟨y, hy, M.o.lt_of_le_of_lt hyx' hx'⟩) (M.exists_isSucc hxx')

/-- The successor relation of the ordinals of stages is that of the stages. -/
theorem isSucc_of_succSet {v w : V} (h : M.IsSuccSet (M.ordL v) (M.ordL w)) : M.o.IsSucc v w := by
  refine ⟨(M.ordL_mem_iff v w).1 ((h _).2 (ret (Or.inr rfl))), fun x hx => ?_⟩
  jcases (h _).1 ((M.ordL_mem_iff x w).2 hx) with h1 | h1
  · exact M.o.le_of_lt ((M.ordL_mem_iff x v).1 h1)
  · exact ret (Or.inr (M.ordL_injective h1))

/-! ## The functions `⟨L_w | P w⟩` -/

/-- `F` is the function `⟨L_w | P w⟩`, as a set of pairs `(ordL w, L_w)`. -/
def IsSeqOn (P : V → Prop) (F : S) : Prop :=
  ∀ p, M.mem p F ↔ J (∃ w, P w ∧ M.IsPair p (M.ordL w) (M.stageSet w))

variable {M}

theorem rel_seqOn (noLast : ∀ v, J (∃ w, M.o.lt v w)) {P : V → Prop} {F : S} (hF : M.IsSeqOn P F) (γ z : S) :
    M.Rel F γ z ↔ J (∃ w, P w ∧ γ = M.ordL w ∧ z = M.stageSet w) := by
  constructor
  · intro h
    jobtain ⟨p, hp, hpair⟩ := h
    exact map (fun ⟨w, hw, hpw⟩ => ⟨w, hw, M.pair_inj noLast hpair hpw⟩) ((hF p).1 hp)
  · intro h
    jobtain ⟨w, hw, rfl, rfl⟩ := h
    exact map (fun ⟨p, hp⟩ => ⟨p, (hF p).2 (ret ⟨w, hw, hp⟩), hp⟩) (M.exists_pair noLast (M.ordL w) (M.stageSet w))

/-- **The function is extended by one stage** in a limit stage. -/
theorem seq_insert {μ v : V} (hμ : M.o.IsLimit μ) (hvμ : M.o.lt v μ) {P Q : V → Prop} {G : S}
    (hG : M.IsSeqOn P G) (hGμ : M.stageLt μ G) (h : ∀ w, J (Q w) ↔ J (P w ∨ w = v)) :
    J (∃ F, M.IsSeqOn Q F ∧ M.stageLt μ F) := by
  jobtain ⟨q, hq, hqμ⟩ := M.lim_pair hμ (M.ordL_stage hvμ) (M.stageSet_stage hvμ)
  jobtain ⟨F, hF, hFμ⟩ := M.lim_insert hμ hGμ hqμ
  refine ret ⟨F, fun p => (hF p).trans ⟨fun k => ?_, fun k => ?_⟩, hFμ⟩
  · jcases k with k | rfl
    · jobtain ⟨w, hw, hp⟩ := (hG p).1 k
      exact map (fun hw => ⟨w, hw, hp⟩) ((h w).2 (ret (Or.inl hw)))
    · exact map (fun hw => ⟨v, hw, hq⟩) ((h v).2 (ret (Or.inr rfl)))
  · jobtain ⟨w, hw, hp⟩ := k
    jcases (h w).1 (ret hw) with hw | rfl
    · exact ret (Or.inl ((hG p).2 (ret ⟨w, hw, hp⟩)))
    · exact ret (Or.inr (M.pair_unique hp hq))

theorem seqOn_empty {F : S} (hF : ∀ p, M.mem p F → J False) : M.IsSeqOn (fun _ => False) F := fun p =>
  ⟨fun h => absurd' (hF p h), fun h => absurd' (map (fun ⟨_, h, _⟩ => h) h)⟩

variable (M)

/-- `F` is the function `⟨L_w | c ≤ w ≤ v⟩`. -/
abbrev IsFSeq (c v : V) (F : S) : Prop := M.IsSeqOn (fun w => M.o.le c w ∧ M.o.le w v) F

namespace NatStages

variable {M} (N : M.NatStages) (noLast : ∀ v, J (∃ w, M.o.lt v w))

include noLast

/-- **The witnesses of one step exist below a limit**: for `c ≤ w'`, `w' + 1 < λ`, the statement
`L_{w'+1} = Def(L_{w'})` holds in `L_λ`. -/
theorem defEqSem_stage {c w' w μ : V} (hcom : M.o.lt N.om c)
    (hKc : ∀ ψ d, N.IsCode d ψ → M.stageLt c d) {K : S} (hK : ∀ d, M.mem d K ↔ J (∃ φ, N.IsCode d φ))
    (hl : M.o.IsLimit μ) (hcw : M.o.le c w') (hs : M.o.IsSucc w' w) (hwl : M.o.lt w μ) :
    N.DefEqSem (M.stageLt μ) K (M.stageSet w) (M.stageSet w') := by
  have hw'l : M.o.lt w' μ := M.o.trans hs.1 hwl
  jobtain ⟨s₁, h₁, l₁⟩ := M.exists_succ_lt hl hw'l
  jobtain ⟨s₂, h₂, l₂⟩ := M.exists_succ_lt hl l₁
  jobtain ⟨s₃, h₃, l₃⟩ := M.exists_succ_lt hl l₂
  jobtain ⟨s₄, h₄, l₄⟩ := M.exists_succ_lt hl l₃
  jobtain ⟨s₅, h₅, l₅⟩ := M.exists_succ_lt hl l₄
  jobtain ⟨s₆, h₆, l₆⟩ := M.exists_succ_lt hl l₅
  jobtain ⟨s₇, h₇, l₇⟩ := M.exists_succ_lt hl l₆
  jobtain ⟨s₈, h₈, l₈⟩ := M.exists_succ_lt hl l₇
  have hcs₁ : M.o.le c s₁ := M.o.le_of_lt (M.o.lt_of_le_of_lt hcw h₁.1)
  have hom : M.o.lt N.om s₁ := M.o.lt_of_lt_of_le hcom hcs₁
  have hA : M.stageLt s₁ (M.stageSet w') := M.stageSet_stage h₁.1
  jobtain ⟨X, hX, hXst⟩ := N.valSet_succ4 noLast h₂ h₃ h₄ h₅ hom hA
  jobtain ⟨T, hT, hTst⟩ := N.exists_satSet_fin noLast h₂ h₃ h₄ h₅ h₆ h₇ h₈ hom hA
    (fun ψ d hd => M.stageLt_mono hcs₁ (hKc ψ d hd))
  have homl : M.o.lt N.om μ := M.o.trans hom l₁
  exact N.defEqSem_complete noLast hK hX
    (fun l hl' => map (fun ⟨s, hs, _⟩ => ⟨s, hs⟩) (N.exists_valCode hl homl l fun x hx =>
      M.trans_stage (M.stageSet_stage hw'l) (hl' x hx)))
    hT (M.stageSet_succ hs) (M.stageLt_mono (M.o.le_of_lt l₅) hXst)
    (M.stageLt_mono (M.o.le_of_lt l₈) hTst)

/-- **Completeness of `y = L_β` started at `L_c`**: in a limit stage `L_λ` containing `F_v`
(`c ≤ v < λ`), `N.StageEqFromSem` holds at `(L_v, ordL v)`. -/
theorem stageEqFrom_complete_of {c v μ : V} (hcom : M.o.lt N.om c)
    (hKc : ∀ ψ d, N.IsCode d ψ → M.stageLt c d) {K : S} (hK : ∀ d, M.mem d K ↔ J (∃ φ, N.IsCode d φ))
    (hl : M.o.IsLimit μ) (hcv : M.o.le c v) (hvl : M.o.lt v μ) {F : S} (hF : M.IsFSeq c v F)
    (hFl : M.stageLt μ F) :
    N.StageEqFromSem (M.stageLt μ) K (M.ordL c) (M.stageSet c) (M.stageSet v) (M.ordL v) := by
  have := M.eqS_closed
  have hR := rel_seqOn noLast hF
  jobtain ⟨v₁, hv₁, hv₁l⟩ := M.exists_succ_lt hl hvl
  refine ⟨M.isOrd_ordL v, ret ⟨M.ordL v₁, M.ordL_stage hv₁l, F, hFl, M.ordL_succ hv₁,
    fun γ hγ hγc => ?_, fun γ z _ hrel => ?_, (hR _ _).2 (ret ⟨v, ⟨hcv, M.o.le_refl v⟩, rfl, rfl⟩)⟩⟩
  · jobtain ⟨w, hw, rfl⟩ := M.exists_of_mem_ordL hγ
    exact ret ⟨_, (hR _ _).2 (ret ⟨w, ⟨M.le_of_not_lt fun h => hγc ((M.ordL_mem_iff w c).2 h), hv₁.2 w hw⟩,
      rfl, rfl⟩)⟩
  · jobtain ⟨w, ⟨hcw, hwv⟩, rfl, rfl⟩ := (hR _ _).1 hrel
    refine ⟨fun h => M.not_lt_of_le hcw ((M.ordL_mem_iff w c).1 h), fun e => by rw [M.ordL_injective e],
      fun γ' z' _ hsucc hrel' => ?_, fun ⟨hlim, hcw⟩ x => ?_⟩
    · jobtain ⟨w', ⟨hcw', _⟩, rfl, rfl⟩ := (hR _ _).1 hrel'
      exact N.defEqSem_stage noLast hcom hKc hK hl hcw' (M.isSucc_of_succSet hsucc) (M.o.lt_of_le_of_lt hwv hvl)
    · have hlw : M.o.IsLimit w := (M.ordL_limit w).2 hlim.2
      have hcw' : M.o.lt c w := (M.ordL_mem_iff c w).1 hcw
      refine (M.stageSet_limit hlw x).trans ⟨fun h => ?_, fun h => ?_⟩
      · jobtain ⟨w₂, hw₂, hx⟩ := h
        jobtain ⟨w₃, hw₃, h₂₃, hc₃⟩ := M.o.exists_max_lt hw₂ hcw'
        exact ret ⟨M.ordL w₃, M.stageSet w₃, (M.ordL_mem_iff w₃ w).2 hw₃,
          (hR _ _).2 (ret ⟨w₃, ⟨hc₃, M.o.le_of_lt (M.o.lt_of_lt_of_le hw₃ hwv)⟩, rfl, rfl⟩),
          M.stageSet_mono h₂₃ hx⟩
      · jobtain ⟨γ', z', hγ', hrel', hxz'⟩ := h
        jobtain ⟨w₃, _, rfl, rfl⟩ := (hR _ _).1 hrel'
        exact ret ⟨w₃, (M.ordL_mem_iff w₃ w).1 hγ', hxz'⟩

end NatStages

end Constructible.Univ

/-! ## The classical universe -/

namespace Constructible.Hierarchy.L

/-- The successor relation of the ordinals of stages is that of the stages. -/
theorem isSucc_of_succSet {W : Type u} {o : WO W} (em : ∀ p : Prop, p ∨ ¬ p) {v w : W}
    (h : IsSuccSet o (ordL o v) (ordL o w)) : o.IsSucc v w := by
  recover em => (Univ.classic em o).isSucc_of_succSet (v := v) (w := w) (by recover h)

end Constructible.Hierarchy.L
