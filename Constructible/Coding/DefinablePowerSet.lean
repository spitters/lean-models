/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.Coding.SatisfactionSet

/-!
# The internal definable power set

The statements are relative to `[Truth]` and over a universe `M : Univ V S` with numerals
`N : M.NatStages`; the classical ones are recovered at `Univ.classic em o`.

For `A` in a limit stage `w` above `ω` and a later limit stage `w₂`:

* `closed_isCode`: every member of a code-closed set is the code of a formula (induction along
  the transitive closure of `∈`);
* `exists_codeSet`: the codes of formulas form a set `K`;
* `exists_defSet`: **`Def(A)` is a set**: some `D` has as members exactly the sets
  `{z ∈ A | (A, ∈) ⊨ φ[z, a]}` for formulas `φ` and lists `a` over `A`. `D` is defined by the
  `Δ₀` formula `L.defF` from `A`, the satisfaction relation `T` (`exists_satSet_rel`), the
  valuations `X`, the codes `K`, `ω` and the numeral `0`. The theorem contains **the absoluteness of
  `Def(A)`**: evaluated in any transitive domain containing these parameters, `L.defF` defines the same
  members of `Def(A)` (`Δ₀` absoluteness).

Counterpart: Gödel's `Def`; Devlin, *Constructibility*, II.1 (`Def(M)` is uniformly definable and
absolute for transitive models of a fragment of ZF); Paulson, Isabelle/ZF `DPow_absolute.thy`;
Jech, *Set Theory*, Lemma 13.14.
-/

set_option linter.concreteInstances false

universe u

namespace Constructible.Hierarchy.L

/-- `closedF` read over `C :: c :: [ω, 0 … 4]` (the unused variables `t, V, M` read as `C`). -/
def kRen : Nat → Nat
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 2
  | 5 => 3
  | 6 => 4
  | 7 => 5
  | 8 => 6
  | 9 => 7
  | k + 10 => k + 8

theorem delta0_closedF : Form.Delta0 closedF := by
  unfold closedF
  repeat
    first
    | apply Form.delta0_or
    | apply Form.delta0_bex
    | apply Form.delta0_fPair
    | apply Form.Delta0.and
    | apply Form.Delta0.neg

/-- Over `c :: [ω, 0 … 4]`: `c` is in some code-closed set. -/
def codeF : Form := .ex (.and (Form.rename kRen closedF) (.mem 1 0))

/-- `consF` read over `[s', z, a, c, y, M, T, V, K, ω, 0]`. -/
def defRen : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 9
  | 4 => 5
  | 5 => 10
  | j + 6 => j + 11

/-- Over `[y, M, T, V, K, ω, 0]`: `y ⊆ M`, and for some code `c ∈ K` and valuation `a ∈ V`,
`z ∈ y ↔ (c, z :: a) ∈ T` for `z ∈ M`. -/
def defF : Form :=
  .and (Form.ball 0 (.mem 0 2))
    (Form.bex 4 (Form.bex 4 (Form.ball 3 (.iff (.mem 0 3)
      (Form.bex 6 (.and (Form.rename defRen consF) (fRel 6 3 0)))))))

theorem delta0_defF : Form.Delta0 defF :=
  .and (Form.delta0_ball (.mem _ _)) (Form.delta0_bex (Form.delta0_bex (Form.delta0_ball
    (.and (Form.delta0_imp (.mem _ _) (Form.delta0_bex (.and (Form.delta0_rename delta0_consF _)
      (delta0_fRel _ _ _))))
      (Form.delta0_imp (Form.delta0_bex (.and (Form.delta0_rename delta0_consF _)
      (delta0_fRel _ _ _))) (.mem _ _))))))

end Constructible.Hierarchy.L

namespace Constructible.Univ

open Hierarchy (Form closedF)
open Hierarchy.L (IsImmSub consF kRen delta0_closedF codeF defRen defF delta0_defF)
open Truth Constructible.Rel

variable [Truth] {V S : Type u} (M : Univ V S)

/-- The meaning of `defF`. -/
def DefSem (y A T X K ω n₀ : S) : Prop :=
  (∀ z, M.mem z y → M.mem z A) ∧ J (∃ c, M.mem c K ∧ ∃ a, M.mem a X ∧
    ∀ z, M.mem z A → (M.mem z y ↔ J (∃ s', M.mem s' X ∧ M.ConsSem s' z a ω A n₀ ∧ M.Rel T c s')))

instance (y A T X K ω n₀ : S) : Closed (M.DefSem y A T X K ω n₀) := inferInstanceAs (Closed (_ ∧ J _))

/-- `y ∈ Def(A)`: `y = {z ∈ A | (A, ∈) ⊨ φ[z, a]}` for a formula `φ` and a list `a` over `A`. -/
def DefMem (A y : S) : Prop :=
  J (∃ (φ : Form) (a : List S), (∀ x ∈ a, M.mem x A) ∧ ∀ z, M.mem z y ↔ M.mem z A ∧ M.SatIn A φ (z :: a))

instance (A y : S) : Closed (M.DefMem A y) := inferInstanceAs (Closed (J _))

theorem sat_defF (noLast : ∀ v, J (∃ w, M.o.lt v w)) (y A T X K ω n₀ : S) :
    M.SatU defF [y, A, T, X, K, ω, n₀] ↔ M.DefSem y A T X K ω n₀ :=
  and_congr (satU_ball rfl fun _ => satU_mem rfl rfl)
    (satJ_bex rfl fun c => satJ_bex rfl fun a => satJ_of (satU_ball rfl fun z =>
      satU_iff (satU_mem rfl rfl) (satJ_bex rfl fun s' =>
        satJ_and (satJ_of (satU_rename [s', z, a, ω, A, n₀] (fun j => by
            match j with
            | 0 => rfl
            | 1 => rfl
            | 2 => rfl
            | 3 => rfl
            | 4 => rfl
            | 5 => rfl
            | _ + 6 => rfl) (M.sat_consF noLast ..)))
          (satJ_of (M.sat_fRel noLast rfl rfl rfl)))))

namespace NatStages

variable {M} (N : M.NatStages)

theorem sat_kF (noLast : ∀ v, J (∃ w, M.o.lt v w)) (C c : S) :
    M.SatU (.and (Form.rename kRen closedF) (.mem 1 0))
      [C, c, N.omega, N.numeral 0, N.numeral 1, N.numeral 2, N.numeral 3, N.numeral 4] ↔ N.ClosedS C ∧ M.mem c C :=
  and_congr (satU_rename [C, C, C, C, N.omega, N.numeral 0, N.numeral 1, N.numeral 2, N.numeral 3, N.numeral 4]
    (fun j => by
      match j with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | 3 => rfl
      | 4 => rfl
      | 5 => rfl
      | 6 => rfl
      | 7 => rfl
      | 8 => rfl
      | 9 => rfl
      | _ + 10 => rfl) (M.sat_closedF noLast ..)) (satU_mem rfl rfl)

variable (noLast : ∀ v, J (∃ w, M.o.lt v w))

include noLast

/-- **Members of code-closed sets are codes.** -/
theorem closed_isCode {C : S} (hC : N.ClosedS C) : ∀ c, M.mem c C → J (∃ φ, N.IsCode c φ) := by
  -- the statement for all sets below `c`
  have key : ∀ c, ∀ x, Relation.ReflTransGen M.mem x c → M.mem x C → J (∃ φ, N.IsCode x φ) := by
    intro c
    refine M.mem_wf.induction (C := fun c => ∀ x, Relation.ReflTransGen M.mem x c → M.mem x C →
      J (∃ φ, N.IsCode x φ)) c fun c ih x hx hxC => ?_
    rcases Relation.ReflTransGen.cases_tail hx with rfl | ⟨b, hxb, hbc⟩
    · -- `x ∈ y ∈ c`
      have below2 : ∀ {x y}, M.mem x y → M.mem y c → M.mem x C → J (∃ φ, N.IsCode x φ) :=
        fun hxy hyc => ih _ hyc _ (.single hxy)
      jcases hC c hxC with ⟨u, hu, q, hq, i, hi, j, hj, hcq, hqij⟩ |
        ⟨u, hu, q, hq, i, hi, j, hj, hcq, hqij⟩ | ⟨d', hd'C, hcd'⟩ |
        ⟨u, hu, q, hq, d₁, hd₁, d₂, hd₂, hcq, hqd⟩ | ⟨d', hd'C, hcd'⟩
      · jobtain ⟨i', rfl⟩ := (N.mem_omega i).1 hi
        jobtain ⟨j', rfl⟩ := (N.mem_omega j).1 hj
        exact ret ⟨.mem i' j', ret ⟨q, hcq, hqij⟩⟩
      · jobtain ⟨i', rfl⟩ := (N.mem_omega i).1 hi
        jobtain ⟨j', rfl⟩ := (N.mem_omega j).1 hj
        exact ret ⟨.eq i' j', ret ⟨q, hcq, hqij⟩⟩
      · jobtain ⟨u', hu', hd'u'⟩ := double_mem_pair noLast hcd'
        exact map (fun ⟨φ, hφ⟩ => ⟨.neg φ, ret ⟨d', hcd', hφ⟩⟩) (below2 hd'u' hu' hd'C)
      · -- `d₁ ∈ {d₁} ∈ q ∈ u ∈ c` and `d₂ ∈ {d₁, d₂} ∈ q ∈ u ∈ c`
        jobtain ⟨s₁, hs₁⟩ := M.exists_single noLast d₁
        have hs₁q : M.mem s₁ q := (hqd s₁).2 (ret (Or.inl hs₁))
        jobtain ⟨u₂, hu₂q, hd₂u₂⟩ := double_mem_pair noLast hqd
        jobtain ⟨φ₁, hφ₁⟩ := ih u hu d₁ (.head ((hs₁ d₁).2 rfl) (.head hs₁q (.single hq))) hd₁
        jobtain ⟨φ₂, hφ₂⟩ := ih u hu d₂ (.head hd₂u₂ (.head hu₂q (.single hq))) hd₂
        exact ret ⟨.and φ₁ φ₂, ret ⟨q, d₁, d₂, hcq, hqd, hφ₁, hφ₂⟩⟩
      · jobtain ⟨u', hu', hd'u'⟩ := double_mem_pair noLast hcd'
        exact map (fun ⟨φ, hφ⟩ => ⟨.ex φ, ret ⟨d', hcd', hφ⟩⟩) (below2 hd'u' hu' hd'C)
    · exact ih b hbc x hxb hxC
  exact fun c => key c c .refl

/-- **Every code lies in a code-closed set** of a limit stage containing the numerals. -/
theorem exists_closed_num {w : V} (hw : M.o.IsLimit w) (hnum : ∀ k, M.stageLt w (N.numeral k)) :
    ∀ φ c, N.IsCode c φ → J (∃ C, N.ClosedS C ∧ M.mem c C ∧ M.stageLt w C) := by
  have := M.eqS_closed
  have hcw := N.code_stage_num hw hnum
  refine N.code_induction fun φ c hc ih => ?_
  -- a closed set with the immediate subcodes
  have hsub : J (∃ C₀, N.ClosedS C₀ ∧ M.stageLt w C₀ ∧
      ∀ χ d', N.IsCode d' χ → IsImmSub χ φ → M.mem d' C₀) := by
    cases φ with
    | mem i j => exact ret ⟨N.numeral 0, N.closed_zero, hnum 0, fun _ _ _ h => absurd h id⟩
    | eq i j => exact ret ⟨N.numeral 0, N.closed_zero, hnum 0, fun _ _ _ h => absurd h id⟩
    | neg φ =>
      jobtain ⟨d', _, hd'⟩ := hc
      refine map (fun ⟨C₁, hC₁, hd'C₁, hC₁w⟩ => ⟨C₁, hC₁, hC₁w, fun χ d'' hd'' hχ => ?_⟩) (ih φ d' hd' rfl)
      subst hχ
      rw [N.code_unique χ d'' d' hd'' hd']
      exact hd'C₁
    | and φ₁ φ₂ =>
      jobtain ⟨q, d₁, d₂, _, _, hd₁, hd₂⟩ := hc
      jobtain ⟨C₁, hC₁, hd₁C₁, hC₁w⟩ := ih φ₁ d₁ hd₁ (Or.inl rfl)
      jobtain ⟨C₂, hC₂, hd₂C₂, hC₂w⟩ := ih φ₂ d₂ hd₂ (Or.inr rfl)
      jobtain ⟨C₀, hC₀, hC₀w⟩ := M.lim_union hw hC₁w hC₂w
      refine ret ⟨C₀, N.closed_union hC₀ hC₁ hC₂, hC₀w, fun χ d'' hd'' hχ => ?_⟩
      rcases hχ with rfl | rfl
      · rw [N.code_unique χ d'' d₁ hd'' hd₁]
        exact (hC₀ d₁).2 (ret (Or.inl hd₁C₁))
      · rw [N.code_unique χ d'' d₂ hd'' hd₂]
        exact (hC₀ d₂).2 (ret (Or.inr hd₂C₂))
    | ex φ =>
      jobtain ⟨d', _, hd'⟩ := hc
      refine map (fun ⟨C₁, hC₁, hd'C₁, hC₁w⟩ => ⟨C₁, hC₁, hC₁w, fun χ d'' hd'' hχ => ?_⟩) (ih φ d' hd' rfl)
      subst hχ
      rw [N.code_unique χ d'' d' hd'' hd']
      exact hd'C₁
  jobtain ⟨C₀, hC₀, hC₀w, hsub⟩ := hsub
  jobtain ⟨C, hC, hCw⟩ := M.lim_insert hw hC₀w (hcw φ c hc)
  have hC₀C : ∀ z, M.mem z C₀ → M.mem z C := fun z hz => (hC z).2 (ret (Or.inl hz))
  refine ret ⟨C, N.closedS_iff.2 fun z hz => ?_, (hC c).2 (ret (Or.inr rfl)), hCw⟩
  jcases (hC z).1 hz with hz | rfl
  · exact N.closed_elem_mono hC₀C (hC₀ z hz)
  · exact N.closed_of_code noLast φ hc (fun χ d' hd' hχ => hC₀C d' (hsub χ d' hd' hχ))

/-- Every code lies in a code-closed set of a limit stage above `ω`. -/
theorem exists_closed {w : V} (hw : M.o.IsLimit w) (hom : M.o.lt N.om w) :
    ∀ φ c, N.IsCode c φ → J (∃ C, N.ClosedS C ∧ M.mem c C ∧ M.stageLt w C) :=
  N.exists_closed_num noLast hw (N.numeral_stage_om hom)

/-! ## The set of codes -/

/-- `codeF` means "is a code" in a stage `L_w` that contains `ω`, at or above a limit stage containing the
numerals. -/
theorem sat_codeF_num {w₀ w : V} (hw₀ : M.o.IsLimit w₀) (hnum : ∀ k, M.stageLt w₀ (N.numeral k))
    (hw₀w : M.o.le w₀ w) (hω : M.stageLt w N.omega) {c : S} (hc : M.stageLt w c) :
    M.Sat w codeF (c :: [N.omega, N.numeral 0, N.numeral 1, N.numeral 2, N.numeral 3, N.numeral 4]) ↔
      J (∃ φ, N.IsCode c φ) := by
  let ps : List S := [N.omega, N.numeral 0, N.numeral 1, N.numeral 2, N.numeral 3, N.numeral 4]
  have hps : ∀ x ∈ ps, M.stageLt w x := by
    intro x hx
    simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hω
    all_goals exact M.stageLt_mono hw₀w (hnum _)
  have hR := M.reflects_delta0 (φ := .and (Form.rename kRen closedF) (.mem 1 0))
    (.and (Form.delta0_rename delta0_closedF kRen) (.mem 1 0)) w
  have sem : ∀ C, M.stageLt w C →
      (M.Sat w (.and (Form.rename kRen closedF) (.mem 1 0)) (C :: c :: ps) ↔ N.ClosedS C ∧ M.mem c C) := by
    intro C hC
    refine (hR _ fun x hx => ?_).trans (N.sat_kF noLast C c)
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · exact hC
    · exact hc
    · exact hps x (by simpa [ps] using hx)
  constructor
  · intro h
    jobtain ⟨C, hCw, h⟩ := h
    have h' := (sem C hCw).1 h
    exact N.closed_isCode noLast h'.1 c h'.2
  · intro h
    jobtain ⟨φ, hφ⟩ := h
    refine map (fun ⟨C, hC, hcC, hCw⟩ => ?_) (N.exists_closed_num noLast hw₀ hnum φ c hφ)
    exact ⟨C, M.stageLt_mono hw₀w hCw, (sem C (M.stageLt_mono hw₀w hCw)).2 ⟨hC, hcC⟩⟩

/-- **The codes of formulas form a set**, defined over a stage containing `ω`, at or above a limit stage
containing the numerals. -/
theorem exists_codeSet_num {w₀ w : V} (hw₀ : M.o.IsLimit w₀) (hnum : ∀ k, M.stageLt w₀ (N.numeral k))
    (hw₀w : M.o.le w₀ w) (hω : M.stageLt w N.omega) :
    J (∃ K, (∀ c, M.mem c K ↔ J (∃ φ, N.IsCode c φ)) ∧ ∀ w', M.o.lt w w' → M.stageLt w' K) := by
  jobtain ⟨K, hK, hKst⟩ := M.exists_defines w codeF
    [N.omega, N.numeral 0, N.numeral 1, N.numeral 2, N.numeral 3, N.numeral 4] (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hω
    all_goals exact M.stageLt_mono hw₀w (hnum _))
  refine ret ⟨K, fun c => (hK.2 c).trans ⟨fun ⟨hc, h⟩ => (N.sat_codeF_num noLast hw₀ hnum hw₀w hω hc).1 h,
    fun h => ?_⟩, hKst⟩
  have hc : M.stageLt w c := by
    jobtain ⟨φ, hφ⟩ := h
    exact M.stageLt_mono hw₀w (N.code_stage_num hw₀ hnum φ c hφ)
  exact ⟨hc, (N.sat_codeF_num noLast hw₀ hnum hw₀w hω hc).2 h⟩

/-- The codes of formulas form a set, in every stage above a limit stage above `ω`. -/
theorem exists_codeSet {w : V} (hw : M.o.IsLimit w) (hom : M.o.lt N.om w) :
    J (∃ K, (∀ c, M.mem c K ↔ J (∃ φ, N.IsCode c φ)) ∧ ∀ w', M.o.lt w w' → M.stageLt w' K) :=
  N.exists_codeSet_num noLast hw (N.numeral_stage_om hom) (M.o.le_refl w) (N.omega_stage hom)

/-! ## `Def(A)` -/

/-- With the satisfaction relation `T`, the valuations `X` and the codes `K` of `A`, the meaning of
`defF` is membership in `Def(A)`. -/
theorem defSem_iff {A T X K : S}
    (hT : ∀ ψ d s v, N.IsCode d ψ → N.IsValCode s v → (∀ x ∈ v, M.mem x A) →
      (M.Rel T d s ↔ M.SatIn A ψ v))
    (hX : ∀ s, M.mem s X ↔ J (∃ v : List S, (∀ x ∈ v, M.mem x A) ∧ N.IsValCode s v))
    (hcode : ∀ v : List S, (∀ x ∈ v, M.mem x A) → J (∃ s, N.IsValCode s v))
    (hK : ∀ c, M.mem c K ↔ J (∃ φ, N.IsCode c φ)) (y : S) :
    M.DefSem y A T X K N.omega (N.numeral 0) ↔ M.DefMem A y := by
  -- for `z ∈ A`, the clause at `z` is satisfaction of `φ` at `z :: a`
  have key : ∀ (φ : Form) (c a : S) (av : List S), N.IsCode c φ → N.IsValCode a av →
      (∀ x ∈ av, M.mem x A) → ∀ z, M.mem z A →
        (J (∃ s', M.mem s' X ∧ M.ConsSem s' z a N.omega A (N.numeral 0) ∧ M.Rel T c s') ↔
          M.SatIn A φ (z :: av)) := by
    intro φ c a av hc ha hav z hz
    have hzav := cons_mem hz hav
    constructor
    · intro h
      jobtain ⟨s', _, hcons, hrel⟩ := h
      exact (hT φ c s' (z :: av) hc ((N.consF_iff noLast ha hav).1 hcons) hzav).1 hrel
    · intro hsat
      exact map (fun ⟨s', hs'⟩ => ⟨s', (hX s').2 (ret ⟨_, hzav, hs'⟩), (N.consF_iff noLast ha hav).2 hs',
        (hT φ c s' (z :: av) hc hs' hzav).2 hsat⟩) (hcode (z :: av) hzav)
  constructor
  · rintro ⟨hsub, h⟩
    jobtain ⟨c, hc, a, ha, h⟩ := h
    jobtain ⟨φ, hφ⟩ := (hK c).1 hc
    jobtain ⟨av, hav, hav'⟩ := (hX a).1 ha
    refine ret ⟨φ, av, hav, fun z => ⟨fun hz => ?_, fun ⟨hzA, hsat⟩ => ?_⟩⟩
    · exact ⟨hsub z hz, (key φ c a av hφ hav' hav z (hsub z hz)).1 ((h z (hsub z hz)).1 hz)⟩
    · exact (h z hzA).2 ((key φ c a av hφ hav' hav z hzA).2 hsat)
  · intro h
    jobtain ⟨φ, av, hav, hy⟩ := h
    refine ⟨fun z hz => ((hy z).1 hz).1, ?_⟩
    jobtain ⟨c, hc⟩ := N.exists_code noLast φ
    jobtain ⟨a, ha⟩ := hcode av hav
    refine ret ⟨c, (hK c).2 (ret ⟨φ, hc⟩), a, (hX a).2 (ret ⟨av, hav, ha⟩), fun z hzA => ?_⟩
    rw [hy z, key φ c a av hc ha hav z hzA]
    exact ⟨fun h => h.2, fun h => ⟨hzA, h⟩⟩

omit noLast in
/-- A member of `Def(A)` lies in every stage above a stage that contains `A`. -/
theorem _root_.Constructible.Univ.defMem_stage {w w' : V} (hww' : M.o.lt w w') {A y : S} (hA : M.stageLt w A)
    (hy : M.DefMem A y) : M.stageLt w' y := by
  jobtain ⟨φ, av, hav, hyz⟩ := hy
  have hAav : ∀ x ∈ A :: av, M.stageLt w x := by
    intro x hx
    cases hx with
    | head => exact hA
    | tail _ hx => exact M.trans_stage hA (hav x hx)
  -- `y` is defined over `L_w` by `defPhi`
  refine M.stageLt_of_defines (φ := Form.defPhi φ) (a := A :: av) ⟨hAav, fun z => (hyz z).trans ?_⟩ hww'
  have e : M.Sat w (Form.defPhi φ) (z :: A :: av) ↔ M.mem z A ∧ M.SatIn A φ (z :: av) :=
    M.defPhi_absolute (M.stageLt w) (fun _ _ h1 h2 => M.trans_stage h1 h2) φ A hA av z
  exact ⟨fun h => ⟨M.trans_stage hA h.1, e.2 h⟩, fun h => e.1 h.2⟩

/-- **`Def(A)` is a set, and it is absolute**: for `A` in a limit stage `w` above `ω`, a later limit
stage `w₂` and a stage `w₃` above it, there are a set `D` whose members are exactly the members of
`Def(A)`, and parameters `T, X, K` such that `defF` defines the members of `Def(A)` in every
transitive domain containing `A`, `T`, `X`, `K`, `ω` and `0`. -/
theorem exists_defSet {w w₂ w₃ : V} (hw : M.o.IsLimit w) (hw₂ : M.o.IsLimit w₂) (hww₂ : M.o.lt w w₂)
    (hw₂₃ : M.o.lt w₂ w₃) (hom : M.o.lt N.om w) {A : S} (hA : M.stageLt w A) :
    J (∃ T X K D : S, (∀ y, M.mem y D ↔ M.DefMem A y) ∧
      ∀ Q : S → Prop, (∀ y z, Q y → M.mem z y → Q z) → Q A → Q T → Q X → Q K →
        Q N.omega → Q (N.numeral 0) → ∀ y, Q y →
          (SatR Q M.mem Eq defF [y, A, T, X, K, N.omega, N.numeral 0] ↔ M.DefMem A y)) := by
  jobtain ⟨T, hT, hTst⟩ := N.exists_satSet_rel noLast hw hw₂ hww₂ hom hA
  jobtain ⟨X, hX, hXst⟩ := N.exists_valSet noLast hw hom hA
  jobtain ⟨K, hK, hKst⟩ := N.exists_codeSet noLast hw hom
  have hcode := N.valCode_of_stage hw hom hA
  have hww₃ : M.o.lt w w₃ := M.o.trans hww₂ hw₂₃
  let ps : List S := [A, T, X, K, N.omega, N.numeral 0]
  -- `defF` over a transitive domain containing the parameters
  have sem : ∀ Q : S → Prop, (∀ y z, Q y → M.mem z y → Q z) → (∀ x ∈ ps, Q x) → ∀ y, Q y →
      (SatR Q M.mem Eq defF (y :: ps) ↔ M.DefMem A y) := by
    intro Q htr hQ y hy
    refine (SatR_delta0_absolute Q M.mem htr delta0_defF _ fun x hx => ?_).trans
      ((M.sat_defF noLast y A T X K _ _).trans (N.defSem_iff noLast hT hX hcode hK y))
    cases hx with
    | head => exact hy
    | tail _ hx => exact hQ x hx
  have hps : ∀ x ∈ ps, M.stageLt w₃ x := by
    intro x hx
    simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact M.stageLt_mono (M.o.le_of_lt hww₃) hA
    · exact hTst w₃ hw₂₃
    · exact hXst w₃ hww₃
    · exact hKst w₃ hww₃
    · exact N.omega_stage (M.o.trans hom hww₃)
    · exact N.numeral_stage_om (M.o.trans hom hww₃) 0
  jobtain ⟨D, hD, _⟩ := M.exists_defines w₃ defF ps hps
  have hsem := sem (M.stageLt w₃) (fun _ _ h1 h2 => M.trans_stage h1 h2) hps
  refine ret ⟨T, X, K, D, fun y => (hD.2 y).trans ⟨fun ⟨hy, h⟩ => (hsem y hy).1 h, fun h => ?_⟩, ?_⟩
  · have hy := defMem_stage hww₃ hA h
    exact ⟨hy, (hsem y hy).2 h⟩
  · intro Q htr hQA hQT hQX hQK hQω hQ0 y hy
    refine sem Q htr (fun x hx => ?_) y hy
    simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hQA
    · exact hQT
    · exact hQX
    · exact hQK
    · exact hQω
    · exact hQ0

end NatStages

end Constructible.Univ

/-! ## The classical universe -/

namespace Constructible.Hierarchy

variable {W : Type u} {o : WO W}

namespace L

/-- The meaning of `defF`. -/
def DefSem (y M T V K ω n₀ : L o) : Prop :=
  (∀ z, mem o z y → mem o z M) ∧ ∃ c, mem o c K ∧ ∃ a, mem o a V ∧
    ∀ z, mem o z M → (mem o z y ↔ ∃ s', mem o s' V ∧ ConsSem s' z a ω M n₀ ∧ Rel o T c s')

/-- `y ∈ Def(M)`: `y = {z ∈ M | (M, ∈) ⊨ φ[z, a]}` for a formula `φ` and a list `a` over `M`. -/
def DefMem (M y : L o) : Prop :=
  ∃ (φ : Form) (a : List (L o)), (∀ x ∈ a, mem o x M) ∧ ∀ z, mem o z y ↔ mem o z M ∧ SatIn o M φ (z :: a)

variable (em : ∀ p : Prop, p ∨ ¬ p) (noLast : ∀ v : W, ∃ w, o.lt v w) (S : NatStages o)

include em noLast

/-- **The codes of formulas form a set** (in every stage above a limit stage above `ω`). -/
theorem exists_codeSet {w : W} (hw : o.IsLimit w) (hom : o.lt S.om w) :
    ∃ K, (∀ c, mem o c K ↔ ∃ φ, IsCode S c φ) ∧ ∀ w', o.lt w w' → stageLt o w' K := by
  recover em => (S.toUniv em).exists_codeSet noLast (w := w) hw hom

theorem sat_defF (y M T V K ω n₀ : L o) :
    SatR (fun _ => True) (mem o) Eq defF [y, M, T, V, K, ω, n₀] ↔ DefSem y M T V K ω n₀ := by
  recover em => (Univ.classic em o).sat_defF noLast y M T V K ω n₀

/-- With the satisfaction relation `T`, the valuations `V` and the codes `K` of `M`, the meaning of
`defF` is membership in `Def(M)`. -/
theorem defSem_iff {M T V K : L o}
    (hT : ∀ ψ d s v, IsCode S d ψ → IsValCode S s v → (∀ x ∈ v, mem o x M) →
      (Rel o T d s ↔ SatIn o M ψ v))
    (hV : ∀ s, mem o s V ↔ ∃ v : List (L o), (∀ x ∈ v, mem o x M) ∧ IsValCode S s v)
    (hcode : ∀ v : List (L o), (∀ x ∈ v, mem o x M) → ∃ s, IsValCode S s v)
    (hK : ∀ c, mem o c K ↔ ∃ φ, IsCode S c φ) (y : L o) :
    DefSem y M T V K (omega S) (numeral S 0) ↔ DefMem M y := by
  recover em => (S.toUniv em).defSem_iff noLast (A := M) (T := T) (X := V) (K := K) (by recover hT)
    (by recover hV) (by recover hcode) (by recover hK) y

/-- **`Def(M)` is a set of `L W`, and it is absolute**: for `M` in a limit stage `w` above `ω`, a
later limit stage `w₂` and a stage `w₃` above it, there are a set `D` whose members are exactly the
members of `Def(M)`, and parameters `T, V, K` such that `defF` defines the members of `Def(M)` in
every transitive domain of `L W` containing `M`, `T`, `V`, `K`, `ω` and `0`. -/
theorem exists_defSet {w w₂ w₃ : W} (hw : o.IsLimit w) (hw₂ : o.IsLimit w₂) (hww₂ : o.lt w w₂)
    (hw₂₃ : o.lt w₂ w₃) (hom : o.lt S.om w) {M : L o} (hM : stageLt o w M) :
    ∃ T V K D : L o, (∀ y, mem o y D ↔ DefMem M y) ∧
      ∀ N : L o → Prop, (∀ y z, N y → mem o z y → N z) → N M → N T → N V → N K →
        N (omega S) → N (numeral S 0) → ∀ y, N y →
          (SatR N (mem o) Eq defF [y, M, T, V, K, omega S, numeral S 0] ↔ DefMem M y) := by
  recover em => (S.toUniv em).exists_defSet noLast (w := w) (w₂ := w₂) (w₃ := w₃) hw hw₂ hww₂ hw₂₃ hom
    (A := M) hM

end L

end Constructible.Hierarchy
