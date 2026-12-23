/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.Coding.SatisfactionStage

/-!
# The statement `y = L_β` relative to a domain, and its soundness

The statements are relative to `[Truth]` and over a universe `M : Univ V S` with numerals
`N : M.NatStages`; the classical `L.stage_cases` is recovered at `Univ.classic em o`.

`N.StageEqSem D K y b` is the statement "`y = L_b`" evaluated with its unbounded quantifiers ranging over
a domain `D` (a transitive class of the universe, in the application a stage `L_δ`), with the set `K` of the
codes of formulas, `ω` and the numerals `0 … 4` as parameters: `b` is an ordinal, and some relation
`f ∈ D`, total on `b ∪ {b}`, has `f(0) = ∅`, `f(γ + 1) = Def(f(γ))` (witnessed by a valuation set `X ∈ D`,
exact relative to `D`, and a correct relation `T ∈ D`, `N.DefEqSem`), `f(λ) = ⋃_{γ<λ} f(γ)`, and
`f(b) = y`.

* `defEqSem_sound`: in a limit stage `L_δ` above `ω` containing `A`, the witnesses of
  `N.DefEqSem` compute `Def(A)`;
* `stageEq_sound`: **soundness of `y = L_β`**: if `N.StageEqSem` holds in a limit stage `L_δ` above `ω`
  for `y` and the ordinal of a stage `u < δ`, then `y = L_u`.

The formula of `N.StageEqSem` is `stageEqF` (`Constructible.StageFormula.DefinableStep`). Completeness, for the
recursion started at a stage `L_c` above the codes of formulas, is `stageEqFrom_complete`
(`Constructible.StageFormula.FromStageSequence`).

Counterpart: Devlin, *Constructibility*, II.2 (the function `α ↦ L_α` is `Σ₁` over `L_λ` for limit
`λ > ω`, soundness direction); Paulson, Isabelle/ZF `Normal.thy`, `L_axioms.thy`.
-/

set_option linter.concreteInstances false

universe u

namespace Constructible.Univ

open Hierarchy (Form)
open Truth Constructible.Rel

variable [Truth] {V S : Type u} (M : Univ V S)

/-- A stage is the least one, a successor, or a nonzero limit. -/
theorem stage_cases (v : V) :
    J ((∀ v', M.o.lt v' v → J False) ∨ (∃ v', M.o.IsSucc v' v) ∨ (M.o.IsLimit v ∧ ∃ v', M.o.lt v' v)) := by
  jcases Truth.em (J (∃ v', M.o.lt v' v)) with h0 | h0
  · jobtain ⟨v₀, hv₀⟩ := h0
    jcases Truth.em (∃ v', M.o.lt v' v ∧ ∀ v'', M.o.lt v' v'' → M.o.lt v'' v → J False) with h | h
    · obtain ⟨v', hv', hmax⟩ := h
      refine ret (Or.inr (Or.inl ⟨v', hv', fun x hx => ?_⟩))
      jcases M.o.tri x v' with h1 | h1 | h1
      · exact M.o.le_of_lt h1
      · exact ret (Or.inr h1)
      · exact absurd' (hmax x h1 hx)
    · refine ret (Or.inr (Or.inr ⟨fun v' hv' => ?_, v₀, hv₀⟩))
      jcases Truth.em (∃ v'', M.o.lt v' v'' ∧ M.o.lt v'' v) with h' | h'
      · exact ret h'
      · exact absurd' (h ⟨v', hv', fun v'' h1 h2 => h' ⟨v'', h1, h2⟩⟩)
  · exact ret (Or.inl fun v' hv' => h0 (ret ⟨v', hv'⟩))

/-- The members of `ordL v` are the ordinals of the earlier stages. -/
theorem exists_of_mem_ordL {v : V} {x : S} (h : M.mem x (M.ordL v)) : J (∃ w, M.o.lt w v ∧ x = M.ordL w) := by
  obtain ⟨h1, h2⟩ := (M.mem_ordL v x).1 h
  exact (M.ordAt v).2 x h2 h1

/-- The ordinals of the stages up to `u` are members of `ordL u ∪ {ordL u}`. -/
theorem mem_succSet_of_le {u v : V} {b : S} (hs : M.IsSuccSet (M.ordL u) b) (h : M.o.le v u) :
    M.mem (M.ordL v) b := by
  jcases h with h | rfl
  · exact (hs _).2 (ret (Or.inl ((M.ordL_mem_iff v u).2 h)))
  · exact (hs _).2 (ret (Or.inr rfl))

/-- The stage sets increase. -/
theorem stageSet_mono {v w : V} (h : M.o.le v w) {x : S} (hx : M.mem x (M.stageSet v)) :
    M.mem x (M.stageSet w) :=
  (M.mem_stageSet w x).2 (M.stageLt_mono h ((M.mem_stageSet v x).1 hx))

/-- `γ` is nonempty and closed under successor sets. -/
abbrev IsLimSet (γ : S) : Prop :=
  J (∃ x, M.mem x γ) ∧ ∀ γ', M.mem γ' γ → J (∃ γ'', M.mem γ'' γ ∧ M.IsSuccSet γ' γ'')

/-- `z` is the union of the values of `f` on `γ`. -/
abbrev IsUnionOf (f γ z : S) : Prop :=
  ∀ x, M.mem x z ↔ J (∃ γ' z', M.mem γ' γ ∧ M.Rel f γ' z' ∧ M.mem x z')

theorem isLimSet_ordL {v v₀ : V} (hl : M.o.IsLimit v) (hv₀ : M.o.lt v₀ v) : M.IsLimSet (M.ordL v) :=
  ⟨ret ⟨M.ordL v₀, (M.ordL_mem_iff v₀ v).2 hv₀⟩, (M.ordL_limit v).1 hl⟩

/-- The limit step of soundness: the union of values that are stages, cofinal below `v`, is `L_v`. -/
theorem union_sound {f z : S} {v : V} (hlim : M.o.IsLimit v) (hz : M.IsUnionOf f (M.ordL v) z)
    (ih : ∀ w, M.o.lt w v → ∀ z', M.Rel f (M.ordL w) z' → z' = M.stageSet w)
    (hcof : ∀ w, M.o.lt w v → J (∃ w', M.o.le w w' ∧ M.o.lt w' v ∧ J (∃ z', M.Rel f (M.ordL w') z'))) :
    z = M.stageSet v := by
  refine M.ext _ _ fun x => (hz x).trans (Iff.trans ⟨fun h => ?_, fun h => ?_⟩ (M.stageSet_limit hlim x).symm)
  · jobtain ⟨γ', z', hγ', hrel, hxz'⟩ := h
    jobtain ⟨w, hw, rfl⟩ := M.exists_of_mem_ordL hγ'
    rw [ih w hw z' hrel] at hxz'
    exact ret ⟨w, hw, hxz'⟩
  · jobtain ⟨w, hw, hx⟩ := h
    jobtain ⟨w', hww', hw', hz'⟩ := hcof w hw
    jobtain ⟨z', hz'⟩ := hz'
    refine ret ⟨M.ordL w', z', (M.ordL_mem_iff w' v).2 hw', hz', ?_⟩
    rw [ih w' hw' z' hz']
    exact M.stageSet_mono hww' hx

namespace NatStages

variable {M} (N : M.NatStages)

/-- `z = Def(A)`, witnessed in the domain `D`. -/
def DefEqSem (D : S → Prop) (K z A : S) : Prop :=
  J (∃ X, D X ∧ ∃ T, D T ∧ (∀ s, M.mem s X → J (∃ n, M.mem n N.omega ∧ M.IsFun s n A)) ∧
    (∀ s, D s → J (∃ n, M.mem n N.omega ∧ M.IsFun s n A) → M.mem s X) ∧
    M.CorrectSem T K X A N.omega (N.numeral 0) (N.numeral 1) (N.numeral 2) (N.numeral 3) (N.numeral 4) ∧
    (∀ y', M.mem y' z → M.DefSem y' A T X K N.omega (N.numeral 0)) ∧
    ∀ c, M.mem c K → ∀ a, M.mem a X → J (∃ y', M.mem y' z ∧ (∀ x, M.mem x y' → M.mem x A) ∧
      ∀ x, M.mem x A → (M.mem x y' ↔ J (∃ s', M.mem s' X ∧
        M.ConsSem s' x a N.omega A (N.numeral 0) ∧ M.Rel T c s'))))

instance (D : S → Prop) (K z A : S) : Closed (N.DefEqSem D K z A) := inferInstanceAs (Closed (J _))

/-- The clause of the recursion at successors: `f(γ' ∪ {γ'}) = Def(f(γ'))`. -/
abbrev SuccClause (D : S → Prop) (K f b' γ z : S) : Prop :=
  ∀ γ' z', M.mem γ' b' → M.IsSuccSet γ' γ → M.Rel f γ' z' → N.DefEqSem D K z z'

/-- `y = L_b`, with its unbounded quantifiers over `D`. -/
def StageEqSem (D : S → Prop) (K y b : S) : Prop :=
  M.IsOrd b ∧ J (∃ b', D b' ∧ ∃ f, D f ∧ M.IsSuccSet b b' ∧ (∀ γ, M.mem γ b' → J (∃ z, M.Rel f γ z)) ∧
    (∀ γ z, M.mem γ b' → M.Rel f γ z →
      ((∀ x, M.mem x γ → J False) → ∀ x, M.mem x z → J False) ∧
      N.SuccClause D K f b' γ z ∧ (M.IsLimSet γ → M.IsUnionOf f γ z)) ∧
    M.Rel f b y)

instance (D : S → Prop) (K y b : S) : Closed (N.StageEqSem D K y b) := inferInstanceAs (Closed (_ ∧ J _))

variable (noLast : ∀ v, J (∃ w, M.o.lt v w))

include noLast

/-- **The witnesses of `DefEqSem` compute `Def(A)`** in any domain `D` that contains a valuation
code of every list of elements of `A`. -/
theorem defEqSem_sound_dom {D : S → Prop} {K z A : S}
    (hK : ∀ c, M.mem c K ↔ J (∃ φ, N.IsCode c φ))
    (hcodeδ : ∀ v : List S, (∀ x ∈ v, M.mem x A) → J (∃ s, N.IsValCode s v ∧ D s))
    (h : N.DefEqSem D K z A) (y' : S) : M.mem y' z ↔ M.DefMem A y' := by
  jobtain ⟨X, _, T, _, hX1, hX2, hc, hden, henum⟩ := h
  have hcode : ∀ v : List S, (∀ x ∈ v, M.mem x A) → J (∃ s, N.IsValCode s v) := fun v hv =>
    map (fun ⟨s, hs, _⟩ => ⟨s, hs⟩) (hcodeδ v hv)
  have hX : ∀ s, M.mem s X ↔ J (∃ v : List S, (∀ x ∈ v, M.mem x A) ∧ N.IsValCode s v) := by
    intro s
    constructor
    · intro hs
      jobtain ⟨n, hn, hf⟩ := hX1 s hs
      jobtain ⟨k, rfl⟩ := (N.mem_omega n).1 hn
      exact map (fun ⟨v, _, hvA, hcv⟩ => ⟨v, hvA, hcv⟩) (N.isFun_valCode noLast hf)
    · intro h
      jobtain ⟨v, hvA, hcv⟩ := h
      jobtain ⟨s₀, hs₀, hs₀δ⟩ := hcodeδ v hvA
      have hsδ : D s := (N.valCode_unique hs₀ hcv) ▸ hs₀δ
      exact hX2 s hsδ (ret ⟨N.numeral v.length, (N.mem_omega _).2 (ret ⟨_, rfl⟩), N.valCode_isFun noLast hcv hvA⟩)
  have hT : ∀ ψ d s v, N.IsCode d ψ → N.IsValCode s v → (∀ x ∈ v, M.mem x A) →
      (M.Rel T d s ↔ M.SatIn A ψ v) := fun ψ d s v hd hs hv =>
    N.correct_sound noLast hX hcode hc ψ d hd ((hK d).2 (ret ⟨ψ, hd⟩)) s v hs hv
  have hiff := N.defSem_iff noLast hT hX hcode hK
  constructor
  · intro hy'
    exact (hiff y').1 (hden y' hy')
  · intro h
    jobtain ⟨φ, av, hav, hy⟩ := h
    jobtain ⟨c, hcφ⟩ := N.exists_code noLast φ
    jobtain ⟨a, ha⟩ := hcode av hav
    jobtain ⟨y'', hy''z, hsub, hy''⟩ := henum c ((hK c).2 (ret ⟨φ, hcφ⟩)) a ((hX a).2 (ret ⟨av, hav, ha⟩))
    -- `y''` is the set defined by `φ` with `av`
    have e : y'' = y' := by
      refine M.ext _ _ fun x => Iff.trans ⟨fun hx => ?_, fun ⟨hxA, hsat⟩ => ?_⟩ (hy x).symm
      · have hxA := hsub x hx
        jobtain ⟨s', _, hcons, hrel⟩ := (hy'' x hxA).1 hx
        exact ⟨hxA, (hT φ c s' (x :: av) hcφ ((N.consF_iff noLast ha hav).1 hcons) (cons_mem hxA hav)).1 hrel⟩
      · have hxav := cons_mem hxA hav
        exact (hy'' x hxA).2 (map (fun ⟨s', hs'⟩ => ⟨s', (hX s').2 (ret ⟨_, hxav, hs'⟩),
          (N.consF_iff noLast ha hav).2 hs', (hT φ c s' (x :: av) hcφ hs' hxav).2 hsat⟩) (hcode (x :: av) hxav))
    exact e ▸ hy''z

/-- **The witnesses of `DefEqSem` compute `Def(A)`** in a limit stage `L_δ` above `ω`. -/
theorem defEqSem_sound {δ : V} (hδ : M.o.IsLimit δ) (hom : M.o.lt N.om δ) {K z A : S}
    (hK : ∀ c, M.mem c K ↔ J (∃ φ, N.IsCode c φ)) (hA : M.stageLt δ A)
    (h : N.DefEqSem (M.stageLt δ) K z A) (y' : S) : M.mem y' z ↔ M.DefMem A y' :=
  N.defEqSem_sound_dom noLast hK
    (fun v hv => N.exists_valCode hδ hom v (fun x hx => M.trans_stage hA (hv x hx))) h y'

/-- The successor step of soundness. -/
theorem succ_sound {D : S → Prop} {K f b' z : S} {v v' : V}
    (hK : ∀ c, M.mem c K ↔ J (∃ φ, N.IsCode c φ))
    (hcodeD : ∀ l : List S, (∀ x ∈ l, M.mem x (M.stageSet v')) → J (∃ s, N.IsValCode s l ∧ D s))
    (hS : N.SuccClause D K f b' (M.ordL v) z) (hs : M.o.IsSucc v' v) (hb' : M.mem (M.ordL v') b')
    (htot : J (∃ z', M.Rel f (M.ordL v') z'))
    (ih : ∀ z', M.Rel f (M.ordL v') z' → z' = M.stageSet v') : z = M.stageSet v := by
  have := M.eqS_closed
  jobtain ⟨z', hz'⟩ := htot
  obtain rfl := ih z' hz'
  exact M.ext _ _ fun x => (N.defEqSem_sound_dom noLast hK hcodeD
    (hS (M.ordL v') (M.stageSet v') hb' (M.ordL_succ hs) hz') x).trans (M.stageSet_succ hs x).symm

/-- **Soundness of `y = L_β` in a domain**: if `StageEqSem` holds in a domain `D` that contains a
valuation code of every list of elements of each `L_v` with `v < u`, for `y` and the ordinal of the
stage `u`, then `y = L_u`. -/
theorem stageEq_sound_dom {D : S → Prop} {K : S}
    (hK : ∀ c, M.mem c K ↔ J (∃ φ, N.IsCode c φ)) {y : S} {u : V}
    (hcodeD : ∀ v', M.o.lt v' u → ∀ l : List S, (∀ x ∈ l, M.mem x (M.stageSet v')) →
      J (∃ s, N.IsValCode s l ∧ D s))
    (h : N.StageEqSem D K y (M.ordL u)) : y = M.stageSet u := by
  have := M.eqS_closed
  obtain ⟨_, h⟩ := h
  jobtain ⟨b', _, f, _, hsucc, htot, hstep, hfy⟩ := h
  have memb' : ∀ v, M.o.le v u → M.mem (M.ordL v) b' := fun v => M.mem_succSet_of_le hsucc
  have claim : ∀ v, M.o.le v u → ∀ z, M.Rel f (M.ordL v) z → z = M.stageSet v := by
    intro v
    refine M.o.wf.induction (C := fun v => M.o.le v u → ∀ z, M.Rel f (M.ordL v) z → z = M.stageSet v) v
      fun v ih hvu z hz => ?_
    obtain ⟨h0, hS, hL⟩ := hstep (M.ordL v) z (memb' v hvu) hz
    have below : ∀ w, M.o.lt w v → M.o.le w u := fun w hw => M.o.le_of_lt (M.o.lt_of_lt_of_le hw hvu)
    jcases M.stage_cases v with hmin | ⟨v', hv'⟩ | ⟨hlim, v₀, hv₀⟩
    · exact M.ext _ _ fun x => ⟨fun hx => absurd' (h0 (fun x hx => M.ordL_zero v hmin x hx) x hx),
        fun hx => absurd' (M.stageSet_least hmin x hx)⟩
    · exact N.succ_sound noLast hK (hcodeD v' (M.o.lt_of_lt_of_le hv'.1 hvu)) hS hv' (memb' v' (below v' hv'.1))
        (htot _ (memb' v' (below v' hv'.1))) (ih v' hv'.1 (below v' hv'.1))
    · exact M.union_sound hlim (hL (M.isLimSet_ordL hlim hv₀)) (fun w hw => ih w hw (below w hw))
        fun w hw => ret ⟨w, M.o.le_refl w, hw, htot _ (memb' w (below w hw))⟩
  exact claim u (M.o.le_refl u) y hfy

/-- **Soundness of `y = L_β`**: if `StageEqSem` holds in a limit stage `L_δ` above `ω` for `y` and the
ordinal of a stage `u < δ`, then `y = L_u`. -/
theorem stageEq_sound {δ : V} (hδ : M.o.IsLimit δ) (hom : M.o.lt N.om δ) {K : S}
    (hK : ∀ c, M.mem c K ↔ J (∃ φ, N.IsCode c φ)) {y : S} {u : V} (hu : M.o.lt u δ)
    (h : N.StageEqSem (M.stageLt δ) K y (M.ordL u)) : y = M.stageSet u :=
  N.stageEq_sound_dom noLast hK (fun _ hv' l hl => N.exists_valCode hδ hom l
    (fun x hx => M.trans_stage (M.stageSet_stage (M.o.trans hv' hu)) (hl x hx))) h

end NatStages

end Constructible.Univ

/-! ## The classical universe -/

namespace Constructible.Hierarchy.L

/-- A stage is the least one, a successor, or a nonzero limit. -/
theorem stage_cases {W : Type u} {o : WO W} (em : ∀ p : Prop, p ∨ ¬ p) (v : W) :
    (∀ v', ¬ o.lt v' v) ∨ (∃ v', o.IsSucc v' v) ∨ (o.IsLimit v ∧ ∃ v', o.lt v' v) := by
  recover em => (Univ.classic em o).stage_cases v

end Constructible.Hierarchy.L
