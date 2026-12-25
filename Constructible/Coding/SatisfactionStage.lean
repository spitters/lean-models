/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.Coding.FixedFormula

/-!
# Exact satisfaction relations a fixed number of stages above `A`

The statements are relative to `[Truth]` and over a universe `M : Univ V S` with numerals
`N : M.NatStages`; the classical ones are recovered at `Univ.classic em o`.

Let `X` be the set of the codes of the lists over `A`. For a formula `φ`, the relation
`t_φ = {(⌜ψ⌝, ⌜v⌝) | ψ a subformula of φ, v a list over A, (A, ∈) ⊨ ψ[v]}` is
defined over a stage containing `A`, `X`, `ω`, the numerals and the codes of the subformulas by the
finite disjunction of the unfoldings `tarskiUnfold ψ` (`subformulaSatF`, `sat_subformulaSatF`).
Let `v₀ < v₁ < … < v₇` be successive stages, with `A`, `ω` and the codes of all formulas in `L_{v₀}`.

* `exists_exact_of_form`: **some `t ∈ L_{v₆}` and `C ∈ L_{v₁}` satisfy the invariant `IsExactOn` of
  `Constructible.Coding.SatisfactionSet`, and `C` contains the code of `φ`**. In the proof `t` is `t_φ`
  and `C` is the set of the codes of the subformulas of `φ`.
* `exists_satSet_fin`: the satisfaction relation of `A` is a set in `L_{v₇}`.

Counterpart: Devlin, *Constructibility*, I.9 and II.2 (the satisfaction relation of `L_α` lies in
`L_{α+n}` for a fixed `n`, through its fixed-formula fragments).
-/

set_option linter.concreteInstances false

universe u

namespace Constructible.Hierarchy

/-- The subformulas of `φ`, `φ` first. -/
def Form.subs : Form → List Form
  | .mem i j => [.mem i j]
  | .eq i j => [.eq i j]
  | .neg φ => .neg φ :: Form.subs φ
  | .and φ ψ => .and φ ψ :: (Form.subs φ ++ Form.subs ψ)
  | .ex φ => .ex φ :: Form.subs φ

theorem Form.self_mem_subs (φ : Form) : φ ∈ φ.subs := by
  cases φ <;> simp [Form.subs]

theorem Form.subs_trans : ∀ (φ ψ χ : Form), ψ ∈ φ.subs → χ ∈ ψ.subs → χ ∈ φ.subs := by
  intro φ
  induction φ with
  | mem i j => intro ψ χ h h'; simp only [Form.subs, List.mem_singleton] at h; subst h; exact h'
  | eq i j => intro ψ χ h h'; simp only [Form.subs, List.mem_singleton] at h; subst h; exact h'
  | neg φ ih =>
    intro ψ χ h h'
    simp only [Form.subs, List.mem_cons] at h ⊢
    rcases h with rfl | h
    · simpa [Form.subs] using h'
    · exact Or.inr (ih ψ χ h h')
  | and φ₁ φ₂ ih₁ ih₂ =>
    intro ψ χ h h'
    simp only [Form.subs, List.mem_cons, List.mem_append] at h ⊢
    rcases h with rfl | h | h
    · simpa [Form.subs] using h'
    · exact Or.inr (Or.inl (ih₁ ψ χ h h'))
    · exact Or.inr (Or.inr (ih₂ ψ χ h h'))
  | ex φ ih =>
    intro ψ χ h h'
    simp only [Form.subs, List.mem_cons] at h ⊢
    rcases h with rfl | h
    · simpa [Form.subs] using h'
    · exact Or.inr (ih ψ χ h h')

/-- The immediate subformulas of a subformula are subformulas. -/
theorem Form.immSub_mem_subs {φ ψ χ : Form} (h : ψ ∈ φ.subs) (hχ : L.IsImmSub χ ψ) :
    χ ∈ φ.subs := by
  apply Form.subs_trans φ ψ χ h
  cases ψ with
  | mem i j => exact absurd hχ id
  | eq i j => exact absurd hχ id
  | neg ψ => subst hχ; simp [Form.subs, Form.self_mem_subs]
  | and ψ₁ ψ₂ =>
    rcases hχ with rfl | rfl
    · simp [Form.subs, Form.self_mem_subs]
    · simp [Form.subs, Form.self_mem_subs]
  | ex ψ => subst hχ; simp [Form.subs, Form.self_mem_subs]

theorem Form.numBound_subs : ∀ (φ ψ : Form), ψ ∈ φ.subs → ψ.numBound ≤ φ.numBound := by
  intro φ
  induction φ with
  | mem i j => intro ψ h; simp only [Form.subs, List.mem_singleton] at h; subst h; exact Nat.le_refl _
  | eq i j => intro ψ h; simp only [Form.subs, List.mem_singleton] at h; subst h; exact Nat.le_refl _
  | neg φ ih =>
    intro ψ h
    simp only [Form.subs, List.mem_cons] at h
    rcases h with rfl | h
    · exact Nat.le_refl _
    · exact ih ψ h
  | and φ₁ φ₂ ih₁ ih₂ =>
    intro ψ h
    simp only [Form.subs, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h | h
    · exact Nat.le_refl _
    · exact Nat.le_trans (ih₁ ψ h) (Nat.le_max_left _ _)
    · exact Nat.le_trans (ih₂ ψ h) (Nat.le_max_right _ _)
  | ex φ ih =>
    intro ψ h
    simp only [Form.subs, List.mem_cons] at h
    rcases h with rfl | h
    · exact Nat.le_refl _
    · exact ih ψ h

theorem Form.one_le_numBound : ∀ φ : Form, 1 ≤ φ.numBound := by
  intro φ
  induction φ with
  | mem i j => exact Nat.le_trans (Nat.succ_le_succ (Nat.zero_le i)) (Nat.le_max_left _ _)
  | eq i j => exact Nat.le_trans (Nat.succ_le_succ (Nat.zero_le i)) (Nat.le_max_left _ _)
  | neg φ ih => exact ih
  | and φ ψ ih _ => exact Nat.le_trans ih (Nat.le_max_left _ _)
  | ex φ ih => exact ih

/-- The disjunction over a list of subformulas: `p = (c_r, s)` and the unfolding of the `r`-th
formula, the codes `c_r` at the variables `off, off + 1, …`. -/
def subformulaSatF : List Form → Nat → Form
  | [], _ => .neg (.eq 0 0)
  | ψ :: l, off => .or (.and (Form.fPair 1 off 0) (tarskiUnfold ψ 2)) (subformulaSatF l (off + 1))

theorem delta0_subformulaSatF : ∀ (l : List Form) (off : Nat), Form.Delta0 (subformulaSatF l off) := by
  intro l
  induction l with
  | nil => intro off; exact .neg (.eq _ _)
  | cons ψ l ih => intro off; exact Form.delta0_or (.and (Form.delta0_fPair _ _ _) (delta0_tarskiUnfold ψ 2)) (ih _)

end Constructible.Hierarchy

namespace Constructible.Univ

open Hierarchy (Form subformulaSatF delta0_subformulaSatF tarskiUnfold)
open Truth Constructible.Rel

variable [Truth] {V S : Type u} {M : Univ V S}

/-- Two lists with the same entries under the modality are equal under the modality. -/
theorem list_ext_J : ∀ v v' : List S, (∀ (i : Nat) (a : S), J (v[i]? = some a) ↔ J (v'[i]? = some a)) → J (v = v')
  | [], [], _ => ret rfl
  | [], x :: v', h => map (fun h => by simp at h) ((h 0 x).2 (ret rfl))
  | x :: v, [], h => map (fun h => by simp at h) ((h 0 x).1 (ret rfl))
  | x :: v, x' :: v', h => by
    jobtain h0 := (h 0 x).1 (ret rfl)
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h0
    subst h0
    exact map (congrArg _) (list_ext_J v v' fun i a => by simpa using h (i + 1) a)

omit [Truth] in
/-- The positions of the parameters. -/
theorem getElem?_params (s p A X ω : S) (nums cs : List S) :
    (∀ i, (s :: p :: ([A, X, ω] ++ nums ++ cs))[5 + i]? = (nums ++ cs)[i]?) := by
  intro i
  rw [show 5 + i = i + 3 + 2 by omega]
  rfl

namespace NatStages

variable (N : M.NatStages) (noLast : ∀ v, J (∃ w, M.o.lt v w))

include noLast

/-- Two lists with the same valuation code are equal. -/
theorem valCode_inj {s : S} {v v' : List S} (h : N.IsValCode s v) (h' : N.IsValCode s v') : J (v = v') :=
  list_ext_J v v' fun i a => (N.rel_valCode noLast h i a).symm.trans (N.rel_valCode noLast h' i a)

/-- **The disjunction of the unfoldings**: over `s :: p :: P` with `A, X, ω, 0, …, B - 1` at `2, …`
and the codes of the formulas of `l` from `off`, `subformulaSatF l off` says that `p = (c, s)` for the code `c`
of some `ψ ∈ l` with `(A, ∈) ⊨ ψ[v]`. -/
theorem sat_subformulaSatF {A X : S} (hX : ∀ s, M.mem s X ↔ J (∃ v : List S, (∀ x ∈ v, M.mem x A) ∧ N.IsValCode s v))
    (hcode : ∀ v : List S, (∀ x ∈ v, M.mem x A) → J (∃ s, N.IsValCode s v))
    (B : Nat) (e : List S) (s p : S) (v : List S)
    (he0 : e[0]? = some s) (he1 : e[1]? = some p) (he2 : e[2]? = some A)
    (he3 : e[3]? = some X) (he4 : e[4]? = some N.omega) (he5 : e[5]? = some (N.numeral 0))
    (hN : ∀ i, i < B → e[5 + i]? = some (N.numeral i))
    (hs : N.IsValCode s v) (hv : ∀ x ∈ v, M.mem x A) :
    ∀ (l : List Form) (off : Nat), (∀ ψ ∈ l, ψ.numBound ≤ B) →
      (∀ r ψ, l[r]? = some ψ → ∃ c, e[off + r]? = some c ∧ N.IsCode c ψ) →
      (M.SatU (subformulaSatF l off) e ↔
        J (∃ r ψ c, l[r]? = some ψ ∧ e[off + r]? = some c ∧ N.IsCode c ψ ∧ M.IsPair p c s ∧
          M.SatIn A ψ v)) := by
  intro l
  induction l with
  | nil =>
    intro off _ _
    constructor
    · intro h
      exact absurd' (h ((satU_eq he0 he0).2 rfl))
    · intro h _
      exact map (fun ⟨r, ψ, _, h, _⟩ => absurd h (by simp)) h
  | cons ψ l ih =>
    intro off hB hc
    obtain ⟨c₀, hc₀, hc₀ψ⟩ := hc 0 ψ rfl
    rw [Nat.add_zero] at hc₀
    have hhat : M.SatU (tarskiUnfold ψ 2) e ↔ M.SatIn A ψ v :=
      N.sat_tarskiUnfold noLast hX hcode ψ 2 e s v he0 he2 he3 he4 he5
        (fun i hi => hN i (Nat.lt_of_lt_of_le hi (hB ψ List.mem_cons_self))) hs hv
    refine (satJ_or (satJ_and (M.satJ_fPair noLast he1 hc₀ he0) (satJ_of hhat))
      (ih (off + 1) (fun χ hχ => hB χ (List.mem_cons_of_mem _ hχ)) (fun r χ hr => by
        obtain ⟨c, hcr, hcχ⟩ := hc (r + 1) χ (by simpa using hr)
        exact ⟨c, by rw [show off + 1 + r = off + (r + 1) by omega]; exact hcr, hcχ⟩))).trans (J_congr ?_)
    constructor
    · rintro (⟨hp, hsat⟩ | ⟨r, χ, c, hr, hcr, hcχ, hp, hsat⟩)
      · exact ⟨0, ψ, c₀, rfl, by rw [Nat.add_zero]; exact hc₀, hc₀ψ, hp, hsat⟩
      · exact ⟨r + 1, χ, c, by simpa using hr,
          by rw [show off + (r + 1) = off + 1 + r by omega]; exact hcr, hcχ, hp, hsat⟩
    · rintro ⟨r, χ, c, hr, hcr, hcχ, hp, hsat⟩
      cases r with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hr
        subst hr
        rw [Nat.add_zero, hc₀] at hcr
        cases hcr
        exact Or.inl ⟨hp, hsat⟩
      | succ r =>
        exact Or.inr ⟨r, χ, c, by simpa using hr,
          by rw [show off + 1 + r = off + (r + 1) by omega]; exact hcr, hcχ, hp, hsat⟩

/-- Codes for a list of formulas. -/
theorem exists_codes : ∀ l : List Form, J (∃ cs : List S, cs.length = l.length ∧
    ∀ (r : Nat) (ψ : Form), l[r]? = some ψ → ∃ c, cs[r]? = some c ∧ N.IsCode c ψ) := by
  intro l
  induction l with
  | nil => exact ret ⟨[], rfl, fun r ψ h => by simp at h⟩
  | cons ψ l ih =>
    jobtain ⟨cs, hlen, hcs⟩ := ih
    jobtain ⟨c, hc⟩ := N.exists_code noLast ψ
    refine ret ⟨c :: cs, by simp [hlen], fun r χ h => ?_⟩
    cases r with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      exact ⟨c, rfl, hc⟩
    | succ r =>
      obtain ⟨c', hc', hc'χ⟩ := hcs r χ (by simpa using h)
      exact ⟨c', by simpa using hc', hc'χ⟩

/-- **An exact relation lies a fixed number of stages above `A`**: for successive stages `v₀ < … < v₆`
with `A`, `ω` and the codes of all formulas in `L_{v₀}`, a code in `L_{v₃}` for every list over `A`, and the
set `X` of these codes in `L_{v₄}`, there are `t ∈ L_{v₆}` and `C ∈ L_{v₁}` with the invariant `IsExactOn`, and
`C` contains the code of `φ`. -/
theorem exists_exact_of_form {v₀ v₁ v₂ v₃ v₄ v₅ v₆ : V} (h₁ : M.o.IsSucc v₀ v₁) (h₂ : M.o.IsSucc v₁ v₂)
    (h₃ : M.o.IsSucc v₂ v₃) (h₄ : M.o.IsSucc v₃ v₄) (h₅ : M.o.IsSucc v₄ v₅) (h₆ : M.o.IsSucc v₅ v₆)
    (hom : M.o.lt N.om v₀) {A X : S} (hA : M.stageLt v₀ A)
    (hX : ∀ s, M.mem s X ↔ J (∃ v : List S, (∀ x ∈ v, M.mem x A) ∧ N.IsValCode s v)) (hXst : M.stageLt v₄ X)
    (hcode3 : ∀ v : List S, (∀ x ∈ v, M.mem x A) → J (∃ s, N.IsValCode s v ∧ M.stageLt v₃ s))
    (hK : ∀ ψ c, N.IsCode c ψ → M.stageLt v₀ c) (φ : Form) :
    J (∃ t C : S, N.IsExactOn A X t C ∧ (∀ c, N.IsCode c φ → M.mem c C) ∧ M.stageLt v₆ t ∧ M.stageLt v₁ C) := by
  have := M.eqS_closed
  have hcode : ∀ v : List S, (∀ x ∈ v, M.mem x A) → J (∃ s, N.IsValCode s v) := fun v hv =>
    map (fun ⟨s, hs, _⟩ => ⟨s, hs⟩) (hcode3 v hv)
  jobtain ⟨cs, hcslen, hcs⟩ := N.exists_codes noLast φ.subs
  let B := φ.numBound
  let nums : List S := (List.range B).map N.numeral
  let P : List S := [A, X, N.omega] ++ nums ++ cs
  have hnums : nums.length = B := (List.length_map _).trans List.length_range
  -- the positions in `s :: p :: P`
  have hNum : ∀ (s p : S) (i : Nat), i < B → (s :: p :: P)[5 + i]? = some (N.numeral i) := by
    intro s p i hi
    rw [getElem?_params s p A X N.omega nums cs i, List.getElem?_append_left (by omega)]
    exact List.getElem?_map.trans (congrArg (Option.map N.numeral) (List.getElem?_range hi))
  have hCode : ∀ (s p : S) (r : Nat), (s :: p :: P)[5 + B + r]? = cs[r]? := by
    intro s p r
    rw [show 5 + B + r = 5 + (B + r) by omega, getElem?_params s p A X N.omega nums cs,
      List.getElem?_append_right (by omega), hnums, Nat.add_sub_cancel_left]
  have hB1 : 0 < B := Form.one_le_numBound φ
  -- every member of `cs` codes a subformula
  have hcsSub : ∀ c ∈ cs, ∃ ψ, ψ ∈ φ.subs ∧ N.IsCode c ψ := by
    intro c hc
    obtain ⟨r, hr⟩ := List.mem_iff_getElem?.1 hc
    have hlen : r < φ.subs.length := hcslen ▸ (List.getElem?_eq_some_iff.1 hr).1
    obtain ⟨c', hc', hc'ψ⟩ := hcs r _ (List.getElem?_eq_getElem hlen)
    rw [hr] at hc'
    cases hc'
    exact ⟨_, List.getElem_mem hlen, hc'ψ⟩
  -- every subformula has its code in `cs`
  have hsubCs : ∀ ψ ∈ φ.subs, ∀ c, N.IsCode c ψ → c ∈ cs := by
    intro ψ hψ c hc
    obtain ⟨r, hr⟩ := List.mem_iff_getElem?.1 hψ
    obtain ⟨c', hc', hc'ψ⟩ := hcs r ψ hr
    rw [N.code_unique ψ c c' hc hc'ψ]
    exact List.mem_of_getElem? hc'
  have hcsK : ∀ c ∈ cs, M.stageLt v₀ c := by
    intro c hc
    obtain ⟨ψ, _, hcψ⟩ := hcsSub c hc
    exact hK ψ c hcψ
  have lt03 : M.o.lt v₀ v₃ := M.o.trans (M.o.trans h₁.1 h₂.1) h₃.1
  have lt05 : M.o.lt v₀ v₅ := M.o.trans (M.o.trans lt03 h₄.1) h₅.1
  have hP : ∀ x ∈ P, M.stageLt v₅ x := by
    intro x hx
    simp only [P, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with ((rfl | rfl | rfl) | hx) | hx
    · exact M.stageLt_mono (M.o.le_of_lt lt05) hA
    · exact M.stageLt_mono (M.o.le_of_lt h₅.1) hXst
    · exact N.omega_stage (M.o.trans hom lt05)
    · obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
      exact N.numeral_stage_om (M.o.trans hom lt05) i
    · exact M.stageLt_mono (M.o.le_of_lt lt05) (hcsK x hx)
  let tF : Form := Form.bex 2 (subformulaSatF φ.subs (5 + B))
  jobtain ⟨t, ht, htst⟩ := M.exists_defines v₅ tF P hP
  have hR := M.reflects_delta0 (Form.delta0_bex (delta0_subformulaSatF φ.subs (5 + B)) : Form.Delta0 tF) v₅
  have hmem : ∀ p, M.mem p t ↔ J (∃ (s : S) (v : List S) (ψ : Form) (c : S),
      (∀ x ∈ v, M.mem x A) ∧ N.IsValCode s v ∧ c ∈ cs ∧ N.IsCode c ψ ∧ M.IsPair p c s ∧ M.SatIn A ψ v) := by
    intro p
    have hsatT : ∀ (s : S) (v : List S), (∀ x ∈ v, M.mem x A) → N.IsValCode s v →
        (M.SatU (subformulaSatF φ.subs (5 + B)) (s :: p :: P) ↔
          J (∃ (r : Nat) (ψ : Form) (c : S), φ.subs[r]? = some ψ ∧ (s :: p :: P)[5 + B + r]? = some c ∧
            N.IsCode c ψ ∧ M.IsPair p c s ∧ M.SatIn A ψ v)) := fun s v hvA hsv =>
      N.sat_subformulaSatF noLast hX hcode B (s :: p :: P) s p v rfl rfl rfl rfl rfl
        (by simpa using hNum s p 0 hB1) (fun i hi => hNum s p i hi) hsv hvA φ.subs (5 + B)
        (fun ψ hψ => Form.numBound_subs φ ψ hψ) (fun r ψ hr => by
          obtain ⟨c, hc, hcψ⟩ := hcs r ψ hr
          exact ⟨c, by rw [hCode]; exact hc, hcψ⟩)
    have semp : M.SatU tF (p :: P) ↔ J (∃ (s : S) (v : List S) (ψ : Form) (c : S),
        (∀ x ∈ v, M.mem x A) ∧ N.IsValCode s v ∧ c ∈ cs ∧ N.IsCode c ψ ∧ M.IsPair p c s ∧ M.SatIn A ψ v) := by
      refine (SatR_bex (y := X) rfl).trans ⟨fun h => ?_, fun h => ?_⟩
      · jobtain ⟨s, _, hsX, h⟩ := h
        jobtain ⟨v, hvA, hsv⟩ := (hX s).1 hsX
        jobtain ⟨r, ψ, c, _, hc, hcψ, hp, hsat⟩ := (hsatT s v hvA hsv).1 h
        rw [hCode] at hc
        exact ret ⟨s, v, ψ, c, hvA, hsv, List.mem_of_getElem? hc, hcψ, hp, hsat⟩
      · jobtain ⟨s, v, ψ, c, hvA, hsv, hc, hcψ, hp, hsat⟩ := h
        obtain ⟨χ, hχ, hcχ⟩ := hcsSub c hc
        jobtain rfl := N.code_inj noLast χ ψ c hcχ hcψ
        obtain ⟨r, hr⟩ := List.mem_iff_getElem?.1 hχ
        obtain ⟨c', hc', hc'χ⟩ := hcs r χ hr
        rw [N.code_unique χ c c' hcχ hc'χ] at hp
        exact ret ⟨s, trivial, (hX s).2 (ret ⟨v, hvA, hsv⟩),
          (hsatT s v hvA hsv).2 (ret ⟨r, χ, c', hr, by rw [hCode]; exact hc', hc'χ, hp, hsat⟩)⟩
    have hval : M.stageLt v₅ p → ∀ x ∈ p :: P, M.stageLt v₅ x := by
      intro hp x hx
      cases hx with
      | head => exact hp
      | tail _ hx => exact hP x hx
    rw [ht.2 p]
    constructor
    · rintro ⟨hp, h⟩
      exact semp.1 ((hR _ (hval hp)).1 h)
    · intro h
      have hp5 : M.stageLt v₅ p := by
        jobtain ⟨s, v, ψ, c, hvA, hsv, hc, hcψ, hp, hsat⟩ := h
        jobtain ⟨s₀, hs₀, hs₀st⟩ := hcode3 v hvA
        have hs3 : M.stageLt v₃ s := (N.valCode_unique hs₀ hsv) ▸ hs₀st
        have hc3 : M.stageLt v₃ c := M.stageLt_mono (M.o.le_of_lt lt03) (hK ψ c hcψ)
        jobtain ⟨p', hp', hp'st⟩ := M.pair_succ2 h₄ h₅ hc3 hs3
        exact (M.pair_unique hp hp') ▸ hp'st
      exact ⟨hp5, (hR _ (hval hp5)).2 (semp.2 h)⟩
  jobtain ⟨C, hC, hCst⟩ := M.finset_succ h₁ cs hcsK
  refine ret ⟨t, C, ⟨N.closedS_iff.2 ?_, ?_, ?_, ?_⟩,
    fun c hc => (hC c).2 (ret (hsubCs φ (Form.self_mem_subs φ) c hc)), htst v₆ h₆.1, hCst⟩
  · intro d hd
    jobtain hd := (hC d).1 hd
    obtain ⟨ψ, hψ, hdψ⟩ := hcsSub d hd
    exact N.closed_of_code noLast ψ hdψ (fun χ d' hd' hχ =>
      (hC d').2 (ret (hsubCs χ (Form.immSub_mem_subs hψ hχ) d' hd')))
  · intro d hd
    jobtain hd := (hC d).1 hd
    obtain ⟨ψ, _, hdψ⟩ := hcsSub d hd
    exact ret ⟨ψ, hdψ⟩
  · intro p hp
    exact map (fun ⟨s, v, ψ, c, hvA, hsv, hc, hcψ, hpp, _⟩ =>
      ⟨c, s, (hC c).2 (ret hc), (hX s).2 (ret ⟨v, hvA, hsv⟩), hpp⟩) ((hmem p).1 hp)
  · intro d χ hd hdχ s v hs hv
    constructor
    · intro h
      jobtain ⟨p, hp, hpds⟩ := h
      jobtain ⟨s', v', ψ, c, _, hsv', _, hcψ, hpp, hsat⟩ := (hmem p).1 hp
      obtain ⟨rfl, rfl⟩ := M.pair_inj noLast hpds hpp
      jobtain rfl := N.code_inj noLast χ ψ d hdχ hcψ
      jobtain rfl := N.valCode_inj noLast hs hsv'
      exact hsat
    · intro hsat
      jobtain hd := (hC d).1 hd
      exact map (fun ⟨p, hp⟩ => ⟨p, (hmem p).2 (ret ⟨s, v, χ, d, hv, hs, hd, hdχ, hp, hsat⟩), hp⟩)
        (M.exists_pair noLast d s)

/-- **The satisfaction relation of `A` is a set seven successor stages above `A`**: for successive
stages `v₀ < … < v₇` with `A`, `ω` and every code of a formula in `L_{v₀}`, some `T ∈ L_{v₇}`
contains `(d, s)`, for `d` the code of `ψ` and `s` the code of `v` over `A`, exactly when
`(A, ∈) ⊨ ψ[v]`. -/
theorem exists_satSet_fin {v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ : V} (h₁ : M.o.IsSucc v₀ v₁)
    (h₂ : M.o.IsSucc v₁ v₂) (h₃ : M.o.IsSucc v₂ v₃) (h₄ : M.o.IsSucc v₃ v₄) (h₅ : M.o.IsSucc v₄ v₅)
    (h₆ : M.o.IsSucc v₅ v₆) (h₇ : M.o.IsSucc v₆ v₇) (hom : M.o.lt N.om v₀) {A : S}
    (hA : M.stageLt v₀ A) (hK : ∀ ψ c, N.IsCode c ψ → M.stageLt v₀ c) :
    J (∃ T, (∀ ψ d s v, N.IsCode d ψ → N.IsValCode s v → (∀ x ∈ v, M.mem x A) →
      (M.Rel T d s ↔ M.SatIn A ψ v)) ∧ M.stageLt v₇ T) := by
  jobtain ⟨X, hX, hXst⟩ := N.valSet_succ4 noLast h₁ h₂ h₃ h₄ hom hA
  have hcode3 : ∀ v : List S, (∀ x ∈ v, M.mem x A) → J (∃ s, N.IsValCode s v ∧ M.stageLt v₃ s) := fun v hv =>
    N.valCode_succ3 h₁ h₂ h₃ hom v (fun x hx => M.trans_stage hA (hv x hx))
  have lt16 : M.o.lt v₁ v₆ := M.o.trans (M.o.trans (M.o.trans (M.o.trans h₂.1 h₃.1) h₄.1) h₅.1) h₆.1
  have lt06 : M.o.lt v₀ v₆ := M.o.trans h₁.1 lt16
  have le46 : M.o.le v₄ v₆ := M.o.le_of_lt (M.o.trans h₅.1 h₆.1)
  refine map (fun ⟨T, hT, hTst⟩ => ⟨T, hT, hTst v₇ h₇.1⟩) (N.exists_satSet_of noLast hX
    (fun v hv => map (fun ⟨s, hs, _⟩ => ⟨s, hs⟩) (hcode3 v hv)) (M.o.trans hom lt06)
    (M.stageLt_mono (M.o.le_of_lt lt06) hA) (M.stageLt_mono le46 hXst) fun ψ d hd => ?_)
  exact map (fun ⟨t, C, hinv, hdC, htst, hCst⟩ =>
      ⟨t, C, hinv, htst, M.stageLt_mono (M.o.le_of_lt lt16) hCst, hdC d hd⟩)
    (N.exists_exact_of_form noLast h₁ h₂ h₃ h₄ h₅ h₆ hom hA hX hXst hcode3 hK ψ)

end NatStages

end Constructible.Univ

/-! ## The classical universe -/

namespace Constructible.Hierarchy

variable {W : Type u} {o : WO W}

namespace L

variable (em : ∀ p : Prop, p ∨ ¬ p) (noLast : ∀ v : W, ∃ w, o.lt v w) (S : NatStages o)

include em noLast

/-- Two lists with the same valuation code are equal. -/
theorem valCode_inj {s : L o} {v v' : List (L o)} (h : IsValCode S s v) (h' : IsValCode S s v') :
    v = v' := by
  recover em => (S.toUniv em).valCode_inj noLast (s := s) (v := v) (v' := v') (by recover h) (by recover h')

/-- **The satisfaction relation of `M` is a set seven successor stages above `M`**: for successive
stages `v₀ < … < v₇` with `M`, `ω` and every code of a formula in `L_{v₀}`, some `T ∈ L_{v₇}`
contains `(d, s)`, for `d` the code of `ψ` and `s` the code of `v` over `M`, exactly when
`(M, ∈) ⊨ ψ[v]`. -/
theorem exists_satSet_fin {v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ : W} (h₁ : o.IsSucc v₀ v₁)
    (h₂ : o.IsSucc v₁ v₂) (h₃ : o.IsSucc v₂ v₃) (h₄ : o.IsSucc v₃ v₄) (h₅ : o.IsSucc v₄ v₅)
    (h₆ : o.IsSucc v₅ v₆) (h₇ : o.IsSucc v₆ v₇) (hom : o.lt S.om v₀) {M : L o}
    (hM : stageLt o v₀ M) (hK : ∀ ψ c, IsCode S c ψ → stageLt o v₀ c) :
    ∃ T, (∀ ψ d s v, IsCode S d ψ → IsValCode S s v → (∀ x ∈ v, mem o x M) →
      (Rel o T d s ↔ SatIn o M ψ v)) ∧ stageLt o v₇ T := by
  recover em => (S.toUniv em).exists_satSet_fin noLast (v₀ := v₀) (v₁ := v₁) (v₂ := v₂) (v₃ := v₃) (v₄ := v₄)
    (v₅ := v₅) (v₆ := v₆) (v₇ := v₇) h₁ h₂ h₃ h₄ h₅ h₆ h₇ hom (A := M) hM (by recover hK)

end L

end Constructible.Hierarchy
