/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.WellOrder.RecursionComplete

/-!
# Collecting the recursion of `<_L` at a limit

Two formulas over `[q, bv, K, E, ω, 0 … 4]` that collect, at a limit `v`, the values of the
recursion of `<_L` (`ltSeqF`) below `bv = ordL v`:

* `seqMemF`: `q = (γ, (M, R))` with `γ ∈ bv` and `(γ, (M, R))` a value of some `H` satisfying
  `ltSeqF`;
* `seqUnionF`: `q ∈ R` for such a value.

`L.sat_seqMemF`, `L.sat_seqUnionF`: their meaning in a stage holding the parameters, with the
quantifiers over `H, b, γ, z, M, R` relativized to the stage.

Counterpart: Devlin, *Constructibility*, II.3; Jech, *Set Theory*, Theorem 13.18.
-/

namespace Constructible.Hierarchy

universe u

/-- `ltSeqF` at `[H', b', K, E, ω, 0 … 4]` under `[R, M, z, γ, b', H', q, bv, K, E, ω, 0 … 4]`. -/
def renMem : Nat → Nat
  | 0 => 5 | 1 => 4 | j + 2 => j + 8

/-- Over `[q, bv, K, E, ω, 0 … 4]`: `q = (γ, z)`, `z = (M, R)`, `γ ∈ bv`, `(γ, z) ∈ H'` for some
`(H', b')` satisfying `ltSeqF`. -/
def seqMemF : Form :=
  .ex (.ex (.ex (.ex (.ex (.ex (.and (Form.rename renMem ltSeqF) (.and (.mem 3 7)
    (.and (Form.fPair 6 3 2) (.and (L.fRel 5 3 2) (Form.fPair 2 1 0))))))))))

/-- Over `[q, bv, K, E, ω, 0 … 4]`: `q ∈ R` for a value `(γ, (M, R)) ∈ H'`, `γ ∈ bv`, of some
`(H', b')` satisfying `ltSeqF`. -/
def seqUnionF : Form :=
  .ex (.ex (.ex (.ex (.ex (.ex (.and (Form.rename renMem ltSeqF) (.and (.mem 3 7)
    (.and (L.fRel 5 3 2) (.and (Form.fPair 2 1 0) (.mem 6 0))))))))))

theorem ltSeqF_vlt : Form.vlt 10 ltSeqF = true := by decide

variable {W : Type u} {o : WO W}

namespace L

variable (em : ∀ p : Prop, p ∨ ¬ p) (noLast : ∀ v : W, ∃ w, o.lt v w) (S : NatStages o)

section

variable {δ : W} {K E q bv : L o} (hctx : ∀ x ∈ q :: bv :: ltPars S K E, stageLt o δ x)

include em noLast hctx in
theorem sat_seqMemF :
    SatR (stageLt o δ) (mem o) Eq seqMemF (q :: bv :: ltPars S K E) ↔
      ∃ H, stageLt o δ H ∧ ∃ b, stageLt o δ b ∧ ∃ γ, stageLt o δ γ ∧ ∃ z, stageLt o δ z ∧
        ∃ M, stageLt o δ M ∧ ∃ R, stageLt o δ R ∧
          SeqSem S (stageLt o δ) K E H b ∧ mem o γ bv ∧ IsPair o q γ z ∧ Rel o H γ z ∧
            IsPair o z M R := by
  simp only [seqMemF, SatR_ex]
  refine exists_congr fun H => and_congr_right fun h1 => exists_congr fun b =>
    and_congr_right fun h2 => exists_congr fun γ => and_congr_right fun h3 => exists_congr
      fun z => and_congr_right fun h4 => exists_congr fun M => and_congr_right fun h5 =>
        exists_congr fun R => and_congr_right fun h6 => ?_
  have hv := cons_stage h6 (cons_stage h5 (cons_stage h4 (cons_stage h3 (cons_stage h2
    (cons_stage h1 hctx)))))
  have hHb : ∀ x ∈ H :: b :: ltPars S K E, stageLt o δ x :=
    cons_stage h1 (cons_stage h2 fun x hx => hctx x (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ hx)))
  rw [SatR_and, SatR_rename_lt ltSeqF 10 renMem (H :: b :: ltPars S K E) _ ltSeqF_vlt (fun i hi => by
      match i, hi with
      | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl
      | 6, _ => rfl | 7, _ => rfl | 8, _ => rfl | 9, _ => rfl),
    sat_ltSeqF em noLast S hHb, SatR_and, SatR_mem_at rfl rfl, SatR_and,
    sat_fPair_domain em noLast hv rfl rfl rfl, SatR_and, sat_fRel_domain em noLast hv rfl rfl rfl,
    sat_fPair_domain em noLast hv rfl rfl rfl]

include em noLast hctx in
theorem sat_seqUnionF :
    SatR (stageLt o δ) (mem o) Eq seqUnionF (q :: bv :: ltPars S K E) ↔
      ∃ H, stageLt o δ H ∧ ∃ b, stageLt o δ b ∧ ∃ γ, stageLt o δ γ ∧ ∃ z, stageLt o δ z ∧
        ∃ M, stageLt o δ M ∧ ∃ R, stageLt o δ R ∧
          SeqSem S (stageLt o δ) K E H b ∧ mem o γ bv ∧ Rel o H γ z ∧ IsPair o z M R ∧
            mem o q R := by
  simp only [seqUnionF, SatR_ex]
  refine exists_congr fun H => and_congr_right fun h1 => exists_congr fun b =>
    and_congr_right fun h2 => exists_congr fun γ => and_congr_right fun h3 => exists_congr
      fun z => and_congr_right fun h4 => exists_congr fun M => and_congr_right fun h5 =>
        exists_congr fun R => and_congr_right fun h6 => ?_
  have hv := cons_stage h6 (cons_stage h5 (cons_stage h4 (cons_stage h3 (cons_stage h2
    (cons_stage h1 hctx)))))
  have hHb : ∀ x ∈ H :: b :: ltPars S K E, stageLt o δ x :=
    cons_stage h1 (cons_stage h2 fun x hx => hctx x (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ hx)))
  rw [SatR_and, SatR_rename_lt ltSeqF 10 renMem (H :: b :: ltPars S K E) _ ltSeqF_vlt (fun i hi => by
      match i, hi with
      | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl
      | 6, _ => rfl | 7, _ => rfl | 8, _ => rfl | 9, _ => rfl),
    sat_ltSeqF em noLast S hHb, SatR_and, SatR_mem_at rfl rfl, SatR_and,
    sat_fRel_domain em noLast hv rfl rfl rfl, SatR_and, sat_fPair_domain em noLast hv rfl rfl rfl,
    SatR_mem_at rfl rfl]

end

end L

end Constructible.Hierarchy
