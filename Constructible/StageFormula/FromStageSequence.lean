/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.StageFormula.FromStageComplete

/-!
# The sequence `⟨L_w | c ≤ w ≤ v⟩` lies in every limit stage above `v`

The statements are relative to `[Truth]` and over a universe `M : Univ V S` with numerals
`N : M.NatStages`.

Fix a stage `c` above `ω` with the set `K` of the codes of formulas in `L_c`.

* `fSeqF`: the formula over `[p, K, ω, 0 … 4, ordL c, L_c]` saying `p = (γ, y)` with `y = L_γ`
  (`stageEqFromF`);
* `stageEqFrom_ge`: `N.StageEqFromSem` at `(y, b)` gives `b ∉ bc`;
* `exists_fSeq`: **for `c ≤ v` and every limit `μ > v`, the function `⟨L_w | c ≤ w ≤ v⟩` is an
  element of `L_μ`**; at a limit `v` its part below `v` is defined over `L_v` by `fSeqF`
  (soundness `stageEqFrom_sound_dom` and completeness `stageEqFrom_complete_of` in `L_v`);
* `stageEqFrom_complete`: **completeness**: in a limit stage `L_μ`, `c ≤ u < μ`, `N.StageEqFromSem` holds at
  `(L_u, ordL u)`; with soundness, `sat_stageEqFromF_iff`: `L_μ ⊨ stageEqFromF[y, b]` iff `b = ordL u`,
  `y = L_u` for some `c ≤ u < μ` (the absoluteness of `β ↦ L_β`);
* `vEqL_stage`: `V = L` holds in `L_μ` (every element lies in some `y` with `stageEqFromF[y, b]`).

Counterpart: Devlin, *Constructibility*, II.2 (`α ↦ L_α` is `Σ₁` over limit levels `L_λ`,
`λ > ω`, both directions); Jech, *Set Theory*, Lemma 13.14; Paulson, Isabelle/ZF
`L_axioms.thy`.
-/

set_option linter.concreteInstances false

universe u

namespace Constructible.Hierarchy

/-- `0 ↦ 0`, `1 ↦ 1`, `j + 2 ↦ j + 3`: `stageEqFromF` read under `[y, γ, p, …]`. -/
def renG : Nat → Nat
  | 0 => 0
  | 1 => 1
  | j + 2 => j + 3

/-- Over `[p, K, ω, 0 … 4, bc, Lc]`: `p = (γ, y)` with `y = L_γ` (started at `bc`). -/
def fSeqF : Form := .ex (.ex (.and (Form.fPair 2 1 0) (Form.rename renG stageEqFromF)))

theorem stageEqFromF_vlt : Form.vlt 11 stageEqFromF = true := by decide

end Constructible.Hierarchy

namespace Constructible.Univ.NatStages

open Hierarchy (Form stageEqFromF renG fSeqF stageEqFromF_vlt)
open Truth Constructible.Rel

variable [Truth] {V S : Type u} {M : Univ V S} (N : M.NatStages)

/-- `N.StageEqFromSem` at `(y, b)` gives `b ∉ bc`. -/
theorem stageEqFrom_ge {D : S → Prop} {K bc Lc y b : S} (h : N.StageEqFromSem D K bc Lc y b) :
    M.mem b bc → J False := by
  obtain ⟨_, h⟩ := h
  jobtain ⟨b', _, f, _, hsucc, _, hstep, hfy⟩ := h
  exact (hstep b y ((hsucc b).2 (ret (Or.inr rfl))) hfy).1

/-- The parameters of `stageEqFromF` at the stage `c`, in a later stage. -/
theorem stageEqFromPar_stage {c v : V} (hcom : M.o.lt N.om c) {K : S} (hKc : M.stageLt c K) (hcv : M.o.lt c v) :
    ∀ x ∈ N.stageEqPar K ++ [M.ordL c, M.stageSet c], M.stageLt v x := by
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · exact forall_cons (M.stageLt_mono (M.o.le_of_lt hcv) hKc) (N.params_stage (M.o.trans hcom hcv)) x hx
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact M.ordL_stage hcv
    · exact M.stageSet_stage hcv

variable (noLast : ∀ v, J (∃ w, M.o.lt v w)) {c : V} (hcom : M.o.lt N.om c) {K : S} (hKc : M.stageLt c K)

include noLast hcom hKc

theorem sat_stageEqFromF_par {v : V} (hcv : M.o.lt c v) {y b : S} (hy : M.stageLt v y) (hb : M.stageLt v b) :
    M.Sat v stageEqFromF (y :: b :: (N.stageEqPar K ++ [M.ordL c, M.stageSet c])) ↔
      N.StageEqFromSem (M.stageLt v) K (M.ordL c) (M.stageSet c) y b :=
  N.sat_stageEqFromF noLast (M.o.trans hcom hcv) hy hb (M.stageLt_mono (M.o.le_of_lt hcv) hKc) (M.ordL_stage hcv)
    (M.stageSet_stage hcv)

/-- The meaning of `fSeqF` in a stage `L_v` above `c`. -/
theorem sat_fSeqF {v : V} (hcv : M.o.lt c v) {p : S} (hp : M.stageLt v p) :
    M.Sat v fSeqF (p :: (N.stageEqPar K ++ [M.ordL c, M.stageSet c])) ↔
      J (∃ γ, M.stageLt v γ ∧ ∃ y, M.stageLt v y ∧ M.IsPair p γ y ∧
        N.StageEqFromSem (M.stageLt v) K (M.ordL c) (M.stageSet c) y γ) :=
  have htr := stage_trans (M := M) v
  satD_ex (forall_cons hp (N.stageEqFromPar_stage hcom hKc hcv)) fun γ hγ => satD_ex hγ fun y hy =>
    satD_J (and_congr (satD_of htr hy (Form.delta0_fPair 2 1 0) (M.sat_fPair noLast rfl rfl rfl))
      (satD_rename_lt 11 (y :: γ :: (N.stageEqPar K ++ [M.ordL c, M.stageSet c])) stageEqFromF_vlt (fun i hi => by
        match i, hi with
        | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl
        | 6, _ => rfl | 7, _ => rfl | 8, _ => rfl | 9, _ => rfl | 10, _ => rfl)
        (N.sat_stageEqFromF_par noLast hcom hKc hcv (hy y List.mem_cons_self) (hγ γ List.mem_cons_self))))

variable (hK : ∀ d, M.mem d K ↔ J (∃ φ, N.IsCode d φ))

include hK

omit hKc in
/-- Soundness in a limit stage: `N.StageEqFromSem` at `(y, b)` gives a stage `u ≥ c` with `b = ordL u`, `y = L_u`. -/
theorem stageEqFrom_sound {v : V} (hlim : M.o.IsLimit v) (hcv : M.o.lt c v) {y b : S} (hb : M.stageLt v b)
    (h : N.StageEqFromSem (M.stageLt v) K (M.ordL c) (M.stageSet c) y b) :
    J (∃ u, M.o.le c u ∧ M.o.lt u v ∧ b = M.ordL u ∧ y = M.stageSet u) := by
  jobtain ⟨u, huv, rfl⟩ := (M.ordAt v).2 b h.1 hb
  refine ret ⟨u, M.le_of_not_lt fun h' => N.stageEqFrom_ge h ((M.ordL_mem_iff u c).2 h'), huv, rfl, ?_⟩
  exact N.stageEqFrom_sound_dom noLast hK (fun w' hw' l hl => N.exists_valCode hlim (M.o.trans hcom hcv) l
    (fun x hx => M.trans_stage (M.stageSet_stage (M.o.trans hw' huv)) (hl x hx))) h

/-- **`⟨L_w | c ≤ w ≤ v⟩` lies in every limit stage above `v`**, for `c` above `ω` with the codes
of formulas `K ∈ L_c`. -/
theorem exists_fSeq (v : V) : M.o.le c v → ∀ μ, M.o.IsLimit μ → M.o.lt v μ →
    J (∃ F, M.IsFSeq c v F ∧ M.stageLt μ F) := by
  have := M.eqV_closed
  have hcodes : ∀ ψ d, N.IsCode d ψ → M.stageLt c d :=
    fun ψ d hd => M.trans_stage hKc ((hK d).2 (ret ⟨ψ, hd⟩))
  refine M.o.wf.induction (C := fun v => M.o.le c v → ∀ μ, M.o.IsLimit μ → M.o.lt v μ →
    J (∃ F, M.IsFSeq c v F ∧ M.stageLt μ F)) v fun v ih hcv μ hμ hvμ => ?_
  jcases hcv with hcv | rfl
  · jcases M.stage_cases v with hmin | ⟨v', hv'⟩ | ⟨hlim, _, _⟩
    · exact absurd' (hmin c hcv)
    · -- successor: the sequence up to `v'`
      jobtain ⟨G, hG, hGμ⟩ := ih v' hv'.1 (hv'.2 c hcv) μ hμ (M.o.trans hv'.1 hvμ)
      refine seq_insert hμ hvμ hG hGμ fun w => ⟨fun h => ?_, fun h => ?_⟩
      · jobtain ⟨h1, h2⟩ := h
        exact map (Or.imp (fun h2 => ⟨h1, hv'.2 w h2⟩) id) h2
      · jcases h with ⟨h1, h2⟩ | rfl
        · exact ret ⟨h1, M.o.le_of_lt (M.o.lt_of_le_of_lt h2 hv'.1)⟩
        · exact ret ⟨M.o.le_of_lt hcv, M.o.le_refl w⟩
    · -- limit: the part below `v` is defined over `L_v`
      jobtain ⟨G, ⟨_, hG⟩, hGst⟩ := M.exists_defines v fSeqF _ (N.stageEqFromPar_stage hcom hKc hcv)
      have hG' : M.IsSeqOn (fun w => M.o.le c w ∧ M.o.lt w v) G := by
        refine fun p => (hG p).trans ⟨fun ⟨hpv, hsat⟩ => ?_, fun h => ?_⟩
        · jobtain ⟨γ, hγ, y, _, hpair, hps⟩ := (N.sat_fSeqF noLast hcom hKc hcv hpv).1 hsat
          jobtain ⟨w, h1, h2, rfl, rfl⟩ := N.stageEqFrom_sound noLast hcom hK hlim hcv hγ hps
          exact ret ⟨w, ⟨h1, h2⟩, hpair⟩
        · jobtain ⟨w, ⟨hcw, hwv⟩, hpair⟩ := h
          jobtain ⟨q', hq', hq'v⟩ := M.lim_pair hlim (M.ordL_stage hwv) (M.stageSet_stage hwv)
          have hpv : M.stageLt v p := M.pair_unique hq' hpair ▸ hq'v
          jobtain ⟨F', hF', hF'v⟩ := ih w hwv hcw v hlim hwv
          exact ⟨hpv, (N.sat_fSeqF noLast hcom hKc hcv hpv).2 (ret ⟨M.ordL w, M.ordL_stage hwv, M.stageSet w,
            M.stageSet_stage hwv, hpair, N.stageEqFrom_complete_of noLast hcom hcodes hK hlim hcw hwv hF' hF'v⟩)⟩
      refine seq_insert hμ hvμ hG' (hGst μ hvμ) fun w => ⟨fun h => ?_, fun h => ?_⟩
      · jobtain ⟨h1, h2⟩ := h
        exact map (Or.imp (fun h2 => ⟨h1, h2⟩) id) h2
      · jcases h with ⟨h1, h2⟩ | rfl
        · exact ret ⟨h1, M.o.le_of_lt h2⟩
        · exact ret ⟨M.o.le_of_lt hcv, M.o.le_refl w⟩
  · -- `v = c`: the single pair
    refine seq_insert hμ hvμ (seqOn_empty N.numeral_zero) (N.numeral_stage_om (M.o.trans hcom hvμ) 0) fun w =>
      ⟨fun h => ?_, fun h => ?_⟩
    · jobtain ⟨h1, h2⟩ := h
      jcases h2 with h2 | rfl
      · exact absurd' (M.not_lt_of_le h1 h2)
      · exact ret (Or.inr rfl)
    · jcases h with h | rfl
      · exact h.elim
      · exact ret ⟨M.o.le_refl w, M.o.le_refl w⟩

/-- **Completeness of `y = L_β` started at `L_c`**: in a limit stage `L_μ` and for `c ≤ u < μ`,
`N.StageEqFromSem` holds at `(L_u, ordL u)`. -/
theorem stageEqFrom_complete {u μ : V} (hμ : M.o.IsLimit μ) (hcu : M.o.le c u) (huμ : M.o.lt u μ) :
    N.StageEqFromSem (M.stageLt μ) K (M.ordL c) (M.stageSet c) (M.stageSet u) (M.ordL u) := by
  jobtain ⟨F, hF, hFμ⟩ := N.exists_fSeq noLast hcom hKc hK u hcu μ hμ huμ
  exact N.stageEqFrom_complete_of noLast hcom (fun ψ d hd => M.trans_stage hKc ((hK d).2 (ret ⟨ψ, hd⟩))) hK
    hμ hcu huμ hF hFμ

/-- **`y = L_β` is defined by `stageEqFromF` in limit stages**: for a limit `μ` above `c`, `y, b ∈ L_μ`,
`L_μ ⊨ stageEqFromF[y, b]` iff `b` is the ordinal of a stage `u ≥ c` and `y = L_u`. -/
theorem sat_stageEqFromF_iff {μ : V} (hμ : M.o.IsLimit μ) (hcμ : M.o.lt c μ) {y b : S} (hy : M.stageLt μ y)
    (hb : M.stageLt μ b) :
    M.Sat μ stageEqFromF (y :: b :: (N.stageEqPar K ++ [M.ordL c, M.stageSet c])) ↔
      J (∃ u, M.o.le c u ∧ M.o.lt u μ ∧ b = M.ordL u ∧ y = M.stageSet u) := by
  refine (N.sat_stageEqFromF_par noLast hcom hKc hcμ hy hb).trans
    ⟨N.stageEqFrom_sound noLast hcom hK hμ hcμ hb, fun h => ?_⟩
  jobtain ⟨u, hcu, huμ, rfl, rfl⟩ := h
  exact N.stageEqFrom_complete noLast hcom hKc hK hμ hcu huμ

/-- **`V = L` in limit stages above `c`**: every element of `L_μ` lies in some `y ∈ L_μ` with
`L_μ ⊨ stageEqFromF[y, b]`. -/
theorem vEqL_stage {μ : V} (hμ : M.o.IsLimit μ) (hcμ : M.o.lt c μ) {x : S} (hx : M.stageLt μ x) :
    J (∃ y b, M.stageLt μ y ∧ M.stageLt μ b ∧
      M.Sat μ stageEqFromF (y :: b :: (N.stageEqPar K ++ [M.ordL c, M.stageSet c])) ∧ M.mem x y) := by
  jobtain ⟨w, hwμ, hxw⟩ := (M.stageSet_limit hμ x).1 ((M.mem_stageSet μ x).2 hx)
  refine map (fun ⟨u, huμ, hwu, hcu⟩ => ⟨M.stageSet u, M.ordL u, M.stageSet_stage huμ, M.ordL_stage huμ, ?_,
    M.stageSet_mono hwu hxw⟩) (M.o.exists_max_lt hwμ hcμ)
  exact (N.sat_stageEqFromF_iff noLast hcom hKc hK hμ hcμ (M.stageSet_stage huμ) (M.ordL_stage huμ)).2
    (ret ⟨u, hcu, huμ, rfl, rfl⟩)

end Constructible.Univ.NatStages
