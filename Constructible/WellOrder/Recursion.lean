/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.WellOrder.StepFormula

/-!
# The recursion of `(L_γ, <_L ∩ L_γ²)` along the stages as one formula

`ltSeqF` over `[H, b, K, E, ω, 0 … 4]` says: `b` is an ordinal, `H` is total on `b`, and every
`(γ, (M, R)) ∈ H` has `γ ∈ b` and

* (successor) for `γ = γ' ∪ {γ'}` and `(γ', (M', R')) ∈ H`: `ltStepF` holds of
  `(R, M, M', R')`, so `M = Def(M')` and `R` is the successor step of `R'`;
* (zero and limit) if `γ` is no successor `γ' ∪ {γ'}` of a member, `M` and `R` are the unions
  of the `M'`, `R'` with `(γ', (M', R')) ∈ H`, `γ' ∈ γ`.

`L.sat_ltSeqF`: in a stage `L_δ` holding the parameters, `ltSeqF` means `L.SeqSem`.

Counterpart: Devlin, *Constructibility*, II.3 (the sequence `⟨<_α | α < λ⟩` is defined by a
`Σ₁` recursion over limit levels); Jech, *Set Theory*, Theorem 13.18.
-/

namespace Constructible.Hierarchy

universe u

/-- `ltStepF` at `[R, M, M', R', K, E, ω, 0 … 4]` under
`[R', M', z', γ', R, M, z, γ, H, b, K, E, ω, 0 … 4]`. -/
def renSq : Nat → Nat
  | 0 => 4 | 1 => 5 | 2 => 1 | 3 => 0 | j + 4 => j + 10

/-- Over `[R, M, z, γ, H, b, K, E, ω, 0 … 4]`: for `γ' ∈ γ` with `γ = γ' ∪ {γ'}` and
`(γ', (M', R')) ∈ H`, `ltStepF` holds of `(R, M, M', R')`. -/
def seqSuccF : Form :=
  .all (.all (.all (.all (.imp
    (.and (.mem 3 7) (.and (Form.fSuccF 3 7) (.and (L.fRel 8 3 2) (Form.fPair 2 1 0))))
    (Form.rename renSq ltStepF)))))

/-- Over `[R, M, z, γ, H, …]`: `γ = γ' ∪ {γ'}` for some `γ' ∈ γ`. -/
def seqIsSuccF : Form := .ex (.and (.mem 0 4) (Form.fSuccF 0 4))

/-- Over `[R, M, z, γ, H, …]`: the members of `v_i` are the members of the `v_j` of the values
`(M', R')` at `γ' ∈ γ` (`j = 1` for `M'`, `j = 0` for `R'`). -/
def seqUnF (i j : Nat) : Form :=
  .all (.iff (.mem 0 i) (.ex (.ex (.ex (.ex
    (.and (.mem 3 8) (.and (L.fRel 9 3 2) (.and (Form.fPair 2 1 0) (.mem 4 j)))))))))

/-- Over `[R, M, z, γ, H, …]`: the zero and limit clause. -/
def seqLimF : Form := .imp (.neg seqIsSuccF) (.and (seqUnF 2 1) (seqUnF 1 0))

/-- Over `[H, b, K, E, ω, 0 … 4]`: every `(γ, (M, R)) ∈ H` has `γ ∈ b` and the two clauses. -/
def seqStepF : Form :=
  .all (.all (.all (.all (.imp (.and (L.fRel 4 3 2) (Form.fPair 2 1 0))
    (.and (.mem 3 5) (.and seqSuccF seqLimF))))))

/-- Over `[H, b, …]`: `H` is total on `b`, with pairs `(M, R)` as values. -/
def seqTotF : Form :=
  .all (.imp (.mem 0 2) (.ex (.ex (.ex (.and (L.fRel 4 3 2) (Form.fPair 2 1 0))))))

/-- **The recursion of `(L_γ, <_L ∩ L_γ²)` as one formula**, over `[H, b, K, E, ω, 0 … 4]`. -/
def ltSeqF : Form := .and (Form.rename ren1 fOrd) (.and seqTotF seqStepF)

theorem ltStepF_vlt : Form.vlt 12 ltStepF = true := by decide

variable {W : Type u} {o : WO W}

namespace L

variable (em : ∀ p : Prop, p ∨ ¬ p) (noLast : ∀ v : W, ∃ w, o.lt v w) (S : NatStages o)

/-- The meaning of `ltSeqF`, with its unbounded quantifiers over `D`. -/
def SeqSem (D : L o → Prop) (K E H b : L o) : Prop :=
  IsOrd o b ∧ (∀ γ, D γ → mem o γ b → ∃ z, D z ∧ ∃ M, D M ∧ ∃ R, D R ∧ Rel o H γ z ∧
    IsPair o z M R) ∧
    ∀ γ, D γ → ∀ z, D z → ∀ M, D M → ∀ R, D R → Rel o H γ z → IsPair o z M R →
      mem o γ b ∧
      (∀ γ', D γ' → ∀ z', D z' → ∀ M', D M' → ∀ R', D R' →
        mem o γ' γ → IsSuccSet o γ' γ → Rel o H γ' z' → IsPair o z' M' R' →
          SatR D (mem o) Eq ltStepF ([R, M, M', R'] ++ ltPars S K E)) ∧
      ((¬ ∃ γ', D γ' ∧ mem o γ' γ ∧ IsSuccSet o γ' γ) →
        (∀ x, D x → (mem o x M ↔ ∃ γ', D γ' ∧ ∃ z', D z' ∧ ∃ M', D M' ∧ ∃ R', D R' ∧
          mem o γ' γ ∧ Rel o H γ' z' ∧ IsPair o z' M' R' ∧ mem o x M')) ∧
        (∀ x, D x → (mem o x R ↔ ∃ γ', D γ' ∧ ∃ z', D z' ∧ ∃ M', D M' ∧ ∃ R', D R' ∧
          mem o γ' γ ∧ Rel o H γ' z' ∧ IsPair o z' M' R' ∧ mem o x R')))

section Meaning

variable {δ : W} {K E H b : L o} (hctx : ∀ x ∈ H :: b :: ltPars S K E, stageLt o δ x)

theorem cons_stage {x : L o} {l : List (L o)} (hx : stageLt o δ x) (hl : ∀ y ∈ l, stageLt o δ y) :
    ∀ y ∈ x :: l, stageLt o δ y := by
  intro y hy
  rcases List.mem_cons.1 hy with rfl | hy
  · exact hx
  · exact hl y hy

include em noLast in
theorem sat_fRel_domain {v : List (L o)} (hv : ∀ x ∈ v, stageLt o δ x) {ig ia ib : Nat} {g a c : L o}
    (hg : v[ig]? = some g) (ha : v[ia]? = some a) (hc : v[ib]? = some c) :
    SatR (stageLt o δ) (mem o) Eq (L.fRel ig ia ib) v ↔ Rel o g a c := by
  rw [SatR_delta0_absolute _ (mem o) (fun _ _ h1 h2 => trans_stage o h1 h2) (L.delta0_fRel _ _ _) _
    hv, sat_fRel o em noLast hg ha hc]

include em noLast in
theorem sat_fPair_domain {v : List (L o)} (hv : ∀ x ∈ v, stageLt o δ x) {ip ix iy : Nat} {p x y : L o}
    (hp : v[ip]? = some p) (hx : v[ix]? = some x) (hy : v[iy]? = some y) :
    SatR (stageLt o δ) (mem o) Eq (Form.fPair ip ix iy) v ↔ IsPair o p x y := by
  rw [SatR_delta0_absolute _ (mem o) (fun _ _ h1 h2 => trans_stage o h1 h2) (Form.delta0_fPair _ _ _) _
    hv, sat_fPair o em noLast hp hx hy]

include em in
theorem sat_fSuccF_domain {v : List (L o)} (hv : ∀ x ∈ v, stageLt o δ x) {ia ib : Nat} {a c : L o}
    (ha : v[ia]? = some a) (hc : v[ib]? = some c) :
    SatR (stageLt o δ) (mem o) Eq (Form.fSuccF ia ib) v ↔ IsSuccSet o a c := by
  rw [SatR_delta0_absolute _ (mem o) (fun _ _ h1 h2 => trans_stage o h1 h2) (Form.delta0_fSuccF _ _) _
    hv, sat_fSuccF em ha hc]

include em noLast hctx in
theorem sat_seqTotF :
    SatR (stageLt o δ) (mem o) Eq seqTotF (H :: b :: ltPars S K E) ↔
      ∀ γ, stageLt o δ γ → mem o γ b → ∃ z, stageLt o δ z ∧ ∃ M, stageLt o δ M ∧
        ∃ R, stageLt o δ R ∧ Rel o H γ z ∧ IsPair o z M R := by
  rw [seqTotF, SatR_all em]
  refine forall_congr' fun γ => imp_congr_right fun hγ => ?_
  rw [SatR_imp em, SatR_mem_at rfl rfl, SatR_ex]
  refine imp_congr_right fun _ => exists_congr fun z => and_congr_right fun hz => ?_
  rw [SatR_ex]
  refine exists_congr fun M => and_congr_right fun hM => ?_
  rw [SatR_ex]
  refine exists_congr fun R => and_congr_right fun hR => ?_
  have hv := cons_stage hR (cons_stage hM (cons_stage hz (cons_stage hγ hctx)))
  rw [SatR_and, sat_fRel_domain em noLast hv rfl rfl rfl, sat_fPair_domain em noLast hv rfl rfl rfl]

end Meaning

section Step

variable {δ : W} {K E H b R M z γ : L o}
  (hctx : ∀ x ∈ R :: M :: z :: γ :: H :: b :: ltPars S K E, stageLt o δ x)

include em noLast hctx in
theorem sat_seqSuccF :
    SatR (stageLt o δ) (mem o) Eq seqSuccF (R :: M :: z :: γ :: H :: b :: ltPars S K E) ↔
      ∀ γ', stageLt o δ γ' → ∀ z', stageLt o δ z' → ∀ M', stageLt o δ M' → ∀ R', stageLt o δ R' →
        mem o γ' γ → IsSuccSet o γ' γ → Rel o H γ' z' → IsPair o z' M' R' →
          SatR (stageLt o δ) (mem o) Eq ltStepF ([R, M, M', R'] ++ ltPars S K E) := by
  rw [seqSuccF, SatR_all em]
  refine forall_congr' fun γ' => imp_congr_right fun h1 => ?_
  rw [SatR_all em]
  refine forall_congr' fun z' => imp_congr_right fun h2 => ?_
  rw [SatR_all em]
  refine forall_congr' fun M' => imp_congr_right fun h3 => ?_
  rw [SatR_all em]
  refine forall_congr' fun R' => imp_congr_right fun h4 => ?_
  have hv := cons_stage h4 (cons_stage h3 (cons_stage h2 (cons_stage h1 hctx)))
  rw [SatR_imp em, SatR_and, SatR_and, SatR_and, SatR_mem_at rfl rfl, sat_fSuccF_domain em hv rfl rfl,
    sat_fRel_domain em noLast hv rfl rfl rfl, sat_fPair_domain em noLast hv rfl rfl rfl,
    SatR_rename_lt ltStepF 12 renSq ([R, M, M', R'] ++ ltPars S K E)
      (R' :: M' :: z' :: γ' :: R :: M :: z :: γ :: H :: b :: ltPars S K E) ltStepF_vlt
      (fun i hi => by
        match i, hi with
        | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl
        | 6, _ => rfl | 7, _ => rfl | 8, _ => rfl | 9, _ => rfl | 10, _ => rfl | 11, _ => rfl)]
  exact ⟨fun h a b c d => h ⟨a, b, c, d⟩, fun h ⟨a, b, c, d⟩ => h a b c d⟩

include em hctx in
theorem sat_seqIsSuccF :
    SatR (stageLt o δ) (mem o) Eq seqIsSuccF (R :: M :: z :: γ :: H :: b :: ltPars S K E) ↔
      ∃ γ', stageLt o δ γ' ∧ mem o γ' γ ∧ IsSuccSet o γ' γ := by
  rw [seqIsSuccF, SatR_ex]
  refine exists_congr fun γ' => and_congr_right fun h1 => ?_
  rw [SatR_and, SatR_mem_at rfl rfl, sat_fSuccF_domain em (cons_stage h1 hctx) rfl rfl]

include em noLast hctx in
theorem sat_seqUnionStage :
    SatR (stageLt o δ) (mem o) Eq (seqUnF 2 1) (R :: M :: z :: γ :: H :: b :: ltPars S K E) ↔
      ∀ x, stageLt o δ x → (mem o x M ↔ ∃ γ', stageLt o δ γ' ∧ ∃ z', stageLt o δ z' ∧
        ∃ M', stageLt o δ M' ∧ ∃ R', stageLt o δ R' ∧
          mem o γ' γ ∧ Rel o H γ' z' ∧ IsPair o z' M' R' ∧ mem o x M') := by
  rw [seqUnF, SatR_all em]
  refine forall_congr' fun x => imp_congr_right fun hx => ?_
  rw [SatR_iff em, SatR_mem_at rfl rfl]
  refine iff_congr Iff.rfl ?_
  simp only [SatR_ex]
  refine exists_congr fun γ' => and_congr_right fun h1 => exists_congr fun z' =>
    and_congr_right fun h2 => exists_congr fun M' => and_congr_right fun h3 => exists_congr
      fun R' => and_congr_right fun h4 => ?_
  have hv := cons_stage h4 (cons_stage h3 (cons_stage h2 (cons_stage h1 (cons_stage hx hctx))))
  rw [SatR_and, SatR_and, SatR_and, SatR_mem_at rfl rfl, sat_fRel_domain em noLast hv rfl rfl rfl,
    sat_fPair_domain em noLast hv rfl rfl rfl, SatR_mem_at rfl rfl]

include em noLast hctx in
theorem sat_seqUnionOrder :
    SatR (stageLt o δ) (mem o) Eq (seqUnF 1 0) (R :: M :: z :: γ :: H :: b :: ltPars S K E) ↔
      ∀ x, stageLt o δ x → (mem o x R ↔ ∃ γ', stageLt o δ γ' ∧ ∃ z', stageLt o δ z' ∧
        ∃ M', stageLt o δ M' ∧ ∃ R', stageLt o δ R' ∧
          mem o γ' γ ∧ Rel o H γ' z' ∧ IsPair o z' M' R' ∧ mem o x R') := by
  rw [seqUnF, SatR_all em]
  refine forall_congr' fun x => imp_congr_right fun hx => ?_
  rw [SatR_iff em, SatR_mem_at rfl rfl]
  refine iff_congr Iff.rfl ?_
  simp only [SatR_ex]
  refine exists_congr fun γ' => and_congr_right fun h1 => exists_congr fun z' =>
    and_congr_right fun h2 => exists_congr fun M' => and_congr_right fun h3 => exists_congr
      fun R' => and_congr_right fun h4 => ?_
  have hv := cons_stage h4 (cons_stage h3 (cons_stage h2 (cons_stage h1 (cons_stage hx hctx))))
  rw [SatR_and, SatR_and, SatR_and, SatR_mem_at rfl rfl, sat_fRel_domain em noLast hv rfl rfl rfl,
    sat_fPair_domain em noLast hv rfl rfl rfl, SatR_mem_at rfl rfl]

end Step

section Whole

variable {δ : W} {K E H b : L o} (hctx : ∀ x ∈ H :: b :: ltPars S K E, stageLt o δ x)

include em noLast hctx in
theorem sat_seqStepF :
    SatR (stageLt o δ) (mem o) Eq seqStepF (H :: b :: ltPars S K E) ↔
      ∀ γ, stageLt o δ γ → ∀ z, stageLt o δ z → ∀ M, stageLt o δ M → ∀ R, stageLt o δ R →
        Rel o H γ z → IsPair o z M R →
        mem o γ b ∧
        (∀ γ', stageLt o δ γ' → ∀ z', stageLt o δ z' → ∀ M', stageLt o δ M' →
          ∀ R', stageLt o δ R' →
          mem o γ' γ → IsSuccSet o γ' γ → Rel o H γ' z' → IsPair o z' M' R' →
            SatR (stageLt o δ) (mem o) Eq ltStepF ([R, M, M', R'] ++ ltPars S K E)) ∧
        ((¬ ∃ γ', stageLt o δ γ' ∧ mem o γ' γ ∧ IsSuccSet o γ' γ) →
          (∀ x, stageLt o δ x → (mem o x M ↔ ∃ γ', stageLt o δ γ' ∧ ∃ z', stageLt o δ z' ∧
            ∃ M', stageLt o δ M' ∧ ∃ R', stageLt o δ R' ∧
            mem o γ' γ ∧ Rel o H γ' z' ∧ IsPair o z' M' R' ∧ mem o x M')) ∧
          (∀ x, stageLt o δ x → (mem o x R ↔ ∃ γ', stageLt o δ γ' ∧ ∃ z', stageLt o δ z' ∧
            ∃ M', stageLt o δ M' ∧ ∃ R', stageLt o δ R' ∧
            mem o γ' γ ∧ Rel o H γ' z' ∧ IsPair o z' M' R' ∧ mem o x R'))) := by
  rw [seqStepF, SatR_all em]
  refine forall_congr' fun γ => imp_congr_right fun h1 => ?_
  rw [SatR_all em]
  refine forall_congr' fun z => imp_congr_right fun h2 => ?_
  rw [SatR_all em]
  refine forall_congr' fun M => imp_congr_right fun h3 => ?_
  rw [SatR_all em]
  refine forall_congr' fun R => imp_congr_right fun h4 => ?_
  have hv := cons_stage h4 (cons_stage h3 (cons_stage h2 (cons_stage h1 hctx)))
  rw [SatR_imp em, SatR_and, SatR_and, SatR_and, sat_fRel_domain em noLast hv rfl rfl rfl,
    sat_fPair_domain em noLast hv rfl rfl rfl, SatR_mem_at rfl rfl, sat_seqSuccF em noLast S hv, seqLimF,
    SatR_imp em, SatR_neg, sat_seqIsSuccF em S hv, SatR_and, sat_seqUnionStage em noLast S hv,
    sat_seqUnionOrder em noLast S hv]
  exact ⟨fun h a b => h ⟨a, b⟩, fun h ⟨a, b⟩ => h a b⟩

include em noLast hctx in
/-- **The meaning of `ltSeqF`** in a stage holding its parameters. -/
theorem sat_ltSeqF :
    SatR (stageLt o δ) (mem o) Eq ltSeqF (H :: b :: ltPars S K E) ↔ SeqSem S (stageLt o δ) K E H b := by
  have hb : stageLt o δ b := hctx b (by simp)
  have hord : SatR (stageLt o δ) (mem o) Eq (Form.rename ren1 fOrd) (H :: b :: ltPars S K E) ↔
      IsOrd o b := by
    rw [SatR_rename_lt fOrd 1 ren1 [b] _ fOrd_vlt (fun i hi => by
      match i, hi with
      | 0, _ => rfl)]
    have := (sat_stage_iff o δ fOrd [⟨b, hb⟩]).symm
    simp only [List.map_cons, List.map_nil] at this
    rw [this]
    exact sat_fOrd_iff o em δ ⟨b, hb⟩
  rw [ltSeqF, SatR_and, SatR_and, hord, sat_seqTotF em noLast S hctx, sat_seqStepF em noLast S hctx]
  rfl

end Whole

end L

end Constructible.Hierarchy
