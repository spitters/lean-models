/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.WellOrder.Addition
import Constructible.WellOrder.Universe.Shortlex
import Constructible.WellOrder.Universe.Statements

/-!
# Addition of the natural numbers of a universe, witnessed by finite functions

The general form of `Constructible.WellOrder.Addition`: relative to `[Truth]` and over a universe
`M : Univ V S` with numerals `N : M.NatStages`. The formulas (`addF`, `addSetF`, …) are those of
`Constructible.WellOrder.Addition`.

* `Univ.AddSem D i j k`: under the modality, some relation `g` in the domain `D` is total on `j ∪ {j}`, its values
  satisfy `g(∅) = i` and `g(n ∪ {n}) = g(n) ∪ {g(n)}`, and `k` is a value at `j`;
* `NatStages.addSem_sound`, `NatStages.addSem_complete`, `Univ.sat_addF`;
* `NatStages.exists_addSet`: **the graph of addition on `ω` is a set**, `N.AddSetAt μ`.
-/

set_option linter.concreteInstances false

universe u

namespace Constructible.Univ

open Hierarchy (Form addTotF addBaseF addStepF addF renAdd addSetF addF_vlt)
open Hierarchy.L (fRel)
open Truth Constructible.Rel

variable [Truth] {V S : Type u} (M : Univ V S)

/-- `k = i + j`, witnessed by a relation `g ∈ D` that is total on `j ∪ {j}` and satisfies the recursion equations of
`n ↦ i + n`. For numerals `i`, `j` it follows that `k` is the numeral of the sum (`NatStages.addSem_sound`). -/
def AddSem (D : S → Prop) (i j k : S) : Prop :=
  J (∃ g, D g ∧ (∀ n, J (M.mem n j ∨ n = j) → J (∃ v, M.Rel g n v)) ∧
    (∀ n v, M.Rel g n v → (∀ x, M.mem x n → J False) → v = i) ∧
    (∀ n n' v v', M.IsSuccSet n n' → J (M.mem n' j ∨ n' = j) → M.Rel g n v → M.Rel g n' v' →
      M.IsSuccSet v v') ∧
    M.Rel g j k)

instance (D : S → Prop) (i j k : S) : Closed (M.AddSem D i j k) := inferInstanceAs (Closed (J _))

variable {M}

namespace NatStages

variable (N : M.NatStages)

theorem isSuccSet_numeral_succ (n : Nat) : M.IsSuccSet (N.numeral n) (N.numeral (n + 1)) :=
  fun z => N.numeral_succ n z

theorem numeral_succ_unique {n : Nat} {y : S} (h : M.IsSuccSet (N.numeral n) y) : y = N.numeral (n + 1) :=
  M.ext _ _ fun z => (h z).trans (N.numeral_succ n z).symm

/-- **Soundness**: on numerals, the witnessed sum is the sum. -/
theorem addSem_sound {D : S → Prop} {a b : Nat} {k : S}
    (h : M.AddSem D (N.numeral a) (N.numeral b) k) : k = N.numeral (a + b) := by
  have := M.eqS_closed
  jobtain ⟨g, _, htot, hbase, hstep, hk⟩ := h
  have claim : ∀ n, n ≤ b → ∀ v, M.Rel g (N.numeral n) v → v = N.numeral (a + n) := by
    intro n
    induction n with
    | zero =>
      intro _ v hv
      exact hbase _ v hv N.numeral_zero
    | succ n ih =>
      intro hn v hv
      have hnb : n < b := Nat.lt_of_succ_le hn
      jobtain ⟨v₀, hv₀⟩ := htot (N.numeral n) (ret (Or.inl ((N.mem_numeral b _).2 (ret ⟨n, hnb, rfl⟩))))
      have h₀ := ih (Nat.le_of_lt hnb) v₀ hv₀
      subst h₀
      have hmem : J (M.mem (N.numeral (n + 1)) (N.numeral b) ∨ N.numeral (n + 1) = N.numeral b) := by
        rcases Nat.lt_or_eq_of_le hn with h | h
        · exact ret (Or.inl ((N.mem_numeral b _).2 (ret ⟨n + 1, h, rfl⟩)))
        · exact ret (Or.inr (by rw [h]))
      have hs := hstep _ _ _ v (N.isSuccSet_numeral_succ n) hmem hv₀ hv
      exact N.numeral_succ_unique hs
  exact claim b (Nat.le_refl b) k hk

variable (noLast : ∀ v, J (∃ w, M.o.lt v w))

include noLast in
/-- **Completeness**: in a limit stage containing the numerals, `AddSem` holds at
`(numeral a, numeral b, numeral (a + b))`. -/
theorem addSem_complete {μ : V} (hμ : M.o.IsLimit μ) (hnum : ∀ k, M.stageLt μ (N.numeral k))
    (a b : Nat) : M.AddSem (M.stageLt μ) (N.numeral a) (N.numeral b) (N.numeral (a + b)) := by
  have := M.eqS_closed
  -- the function `{(numeral n, numeral (a + n)) | n ≤ b}`
  have hg : ∀ m, J (∃ g, M.stageLt μ g ∧ ∀ p, M.mem p g ↔
      J (∃ n, n ≤ m ∧ M.IsPair p (N.numeral n) (N.numeral (a + n)))) := by
    intro m
    induction m with
    | zero =>
      jobtain ⟨q, hq, hqμ⟩ := M.lim_pair hμ (hnum 0) (hnum (a + 0))
      jobtain ⟨g, hg, hgμ⟩ := M.lim_insert hμ (hnum 0) hqμ
      refine ret ⟨g, hgμ, fun p => ?_⟩
      rw [hg p]
      constructor
      · intro h
        jcases h with hp | rfl
        · exact absurd' (N.numeral_zero p hp)
        · exact ret ⟨0, Nat.le_refl 0, hq⟩
      · intro h
        jobtain ⟨n, hn, hp⟩ := h
        rw [Nat.le_zero.1 hn] at hp
        exact ret (Or.inr (M.pair_unique hp hq))
    | succ m ih =>
      jobtain ⟨g₀, hg₀μ, hg₀⟩ := ih
      jobtain ⟨q, hq, hqμ⟩ := M.lim_pair hμ (hnum (m + 1)) (hnum (a + (m + 1)))
      jobtain ⟨g, hg, hgμ⟩ := M.lim_insert hμ hg₀μ hqμ
      refine ret ⟨g, hgμ, fun p => ?_⟩
      rw [hg p, hg₀ p]
      constructor
      · intro h
        jcases h with h | rfl
        · jobtain ⟨n, hn, hp⟩ := h
          exact ret ⟨n, Nat.le_succ_of_le hn, hp⟩
        · exact ret ⟨m + 1, Nat.le_refl _, hq⟩
      · intro h
        jobtain ⟨n, hn, hp⟩ := h
        rcases Nat.lt_or_eq_of_le hn with h | rfl
        · exact ret (Or.inl (ret ⟨n, Nat.le_of_lt_succ h, hp⟩))
        · exact ret (Or.inr (M.pair_unique hp hq))
  jobtain ⟨g, hgμ, hgp⟩ := hg b
  have hR : ∀ x y, M.Rel g x y ↔ J (∃ n, n ≤ b ∧ x = N.numeral n ∧ y = N.numeral (a + n)) := by
    intro x y
    constructor
    · intro h
      jobtain ⟨p, hp, hpair⟩ := h
      jobtain ⟨n, hn, hpn⟩ := (hgp p).1 hp
      obtain ⟨rfl, rfl⟩ := M.pair_inj noLast hpair hpn
      exact ret ⟨n, hn, rfl, rfl⟩
    · intro h
      jobtain ⟨n, hn, rfl, rfl⟩ := h
      jobtain ⟨p, hp⟩ := M.exists_pair noLast (N.numeral n) (N.numeral (a + n))
      exact ret ⟨p, (hgp p).2 (ret ⟨n, hn, hp⟩), hp⟩
  refine ret ⟨g, hgμ, fun n hn => ?_, fun n v hrel h0 => ?_, fun n n' v v' hs hn' hr hr' => ?_,
    (hR _ _).2 (ret ⟨b, Nat.le_refl b, rfl, rfl⟩)⟩
  · jcases hn with hn | rfl
    · jobtain ⟨i, hi, rfl⟩ := (N.mem_numeral b n).1 hn
      exact ret ⟨_, (hR _ _).2 (ret ⟨i, Nat.le_of_lt hi, rfl, rfl⟩)⟩
    · exact ret ⟨_, (hR _ _).2 (ret ⟨b, Nat.le_refl b, rfl, rfl⟩)⟩
  · jobtain ⟨i, _, rfl, rfl⟩ := (hR _ _).1 hrel
    cases i with
    | zero => rfl
    | succ i => exact absurd' (h0 _ ((N.mem_numeral (i + 1) _).2 (ret ⟨0, Nat.succ_pos i, rfl⟩)))
  · jobtain ⟨i, _, rfl, rfl⟩ := (hR _ _).1 hr
    jobtain ⟨i', _, rfl, rfl⟩ := (hR _ _).1 hr'
    have h1 := N.numeral_succ_unique hs
    jobtain h2 := N.numeral_injective h1
    subst h2
    exact N.isSuccSet_numeral_succ (a + i)

end NatStages

section

variable (noLast : ∀ v, J (∃ w, M.o.lt v w))

include noLast

/-- The components of a pair in a transitive domain are in the domain. -/
theorem pair_mem_domain {D : S → Prop} [∀ x, Closed (D x)] (htr : ∀ y z, D y → M.mem z y → D z) {p a b : S}
    (hp : D p) (hpair : M.IsPair p a b) : D a ∧ D b := by
  jobtain ⟨sg, hsg⟩ := M.exists_single noLast a
  have hsp : M.mem sg p := (hpair sg).2 (ret (Or.inl hsg))
  jobtain ⟨u, hu, hbu⟩ := M.double_mem_pair noLast hpair
  exact ⟨htr sg a (htr p sg hp hsp) ((hsg a).2 rfl), htr u b (htr p u hp hu) hbu⟩

/-- The components of a relation in a transitive domain are in the domain. -/
theorem rel_mem_domain {D : S → Prop} [∀ x, Closed (D x)] (htr : ∀ y z, D y → M.mem z y → D z) {g a b : S}
    (hg : D g) (hr : M.Rel g a b) : D a ∧ D b := by
  jobtain ⟨p, hp, hpair⟩ := hr
  exact M.pair_mem_domain noLast htr (htr g p hg hp) hpair

omit noLast in
/-- `fSuccF` in a stage. -/
theorem sat_fSuccF_stage {δ : V} (l : List S) (ia ib : Nat) (a b : S) (hl : ∀ x ∈ l, M.stageLt δ x)
    (h1 : l[ia]? = some a) (h2 : l[ib]? = some b) :
    SatR (M.stageLt δ) M.mem Eq (Form.fSuccF ia ib) l ↔ M.IsSuccSet a b :=
  (SatR_delta0_absolute _ M.mem (fun _ _ h1 h2 => M.trans_stage h1 h2) (Form.delta0_fSuccF ia ib) l hl).trans
    (M.sat_fSuccF h1 h2)

omit [Truth] noLast in
/-- A list in a domain with one more element of the domain. -/
theorem cons_mem_domain {D : S → Prop} (x : S) (l : List S) (hx : D x) (hl : ∀ y ∈ l, D y) : ∀ y ∈ x :: l, D y := by
  intro y hy
  rcases List.mem_cons.1 hy with rfl | hy
  · exact hx
  · exact hl y hy

/-- **The formula of `AddSem`**: in a stage `L_δ`, `addF` means `AddSem (stageLt δ)`. -/
theorem sat_addF {δ : V} (i j k : S) (hi : M.stageLt δ i) (hj : M.stageLt δ j) (hk : M.stageLt δ k) :
    SatR (M.stageLt δ) M.mem Eq addF [i, j, k] ↔ M.AddSem (M.stageLt δ) i j k := by
  have := M.eqS_closed
  have htr : ∀ y z, M.stageLt δ y → M.mem z y → M.stageLt δ z := fun _ _ h1 h2 => M.trans_stage h1 h2
  have relD : ∀ {g n v : S}, M.stageLt δ g → M.Rel g n v → M.stageLt δ n ∧ M.stageLt δ v :=
    fun hg hr => M.rel_mem_domain noLast htr hg hr
  have hrel : ∀ (l : List S) (ig ia ib : Nat) (g a b : S), (∀ x ∈ l, M.stageLt δ x) →
      l[ig]? = some g → l[ia]? = some a → l[ib]? = some b →
      (SatR (M.stageLt δ) M.mem Eq (fRel ig ia ib) l ↔ M.Rel g a b) :=
    fun l ig ia ib g a b hl h1 h2 h3 => sat_fRel_stage noLast l ig ia ib g a b hl h1 h2 h3
  have hsucc : ∀ (l : List S) (ia ib : Nat) (a b : S), (∀ x ∈ l, M.stageLt δ x) →
      l[ia]? = some a → l[ib]? = some b →
      (SatR (M.stageLt δ) M.mem Eq (Form.fSuccF ia ib) l ↔ M.IsSuccSet a b) :=
    fun l ia ib a b hl h1 h2 => M.sat_fSuccF_stage l ia ib a b hl h1 h2
  have cons_ok : ∀ (x : S) (l : List S), M.stageLt δ x → (∀ y ∈ l, M.stageLt δ y) →
      ∀ y ∈ x :: l, M.stageLt δ y := fun x l hx hl => cons_mem_domain x l hx hl
  have block : ∀ g, M.stageLt δ g →
      ((SatR (M.stageLt δ) M.mem Eq addTotF [g, i, j, k] ↔
          ∀ n, J (M.mem n j ∨ n = j) → J (∃ v, M.Rel g n v)) ∧
        (SatR (M.stageLt δ) M.mem Eq addBaseF [g, i, j, k] ↔
          ∀ n v, M.Rel g n v → (∀ x, M.mem x n → J False) → v = i) ∧
        (SatR (M.stageLt δ) M.mem Eq addStepF [g, i, j, k] ↔
          ∀ n n' v v', M.IsSuccSet n n' → J (M.mem n' j ∨ n' = j) → M.Rel g n v →
            M.Rel g n' v' → M.IsSuccSet v v') ∧
        (SatR (M.stageLt δ) M.mem Eq (fRel 0 2 3) [g, i, j, k] ↔ M.Rel g j k)) := by
    intro g hg
    have h4 : ∀ y ∈ [g, i, j, k], M.stageLt δ y := by
      intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact hg
      · exact hi
      · exact hj
      · exact hk
    refine ⟨?_, ?_, ?_, hrel _ 0 2 3 g j k h4 rfl rfl rfl⟩
    · rw [addTotF, SatR_all]
      constructor
      · intro h n hn
        have hnD : M.stageLt δ n := by
          jcases hn with hn | rfl
          · exact htr j n hj hn
          · exact hj
        have h5 := cons_ok n _ hnD h4
        have h' := (SatR_imp _ _ _).1 (h n hnD)
        rw [SatR_or, SatR_mem_at rfl rfl, SatR_eq_at rfl rfl, SatR_ex] at h'
        jobtain ⟨v, hvD, hv⟩ := h' hn
        exact ret ⟨v, (hrel _ 2 1 0 g n v (cons_ok v _ hvD h5) rfl rfl rfl).1 hv⟩
      · intro h n hnD
        have h5 := cons_ok n _ hnD h4
        rw [SatR_imp, SatR_or, SatR_mem_at rfl rfl, SatR_eq_at rfl rfl, SatR_ex]
        intro hn
        jobtain ⟨v, hv⟩ := h n hn
        have hvD := (relD hg hv).2
        exact ret ⟨v, hvD, (hrel _ 2 1 0 g n v (cons_ok v _ hvD h5) rfl rfl rfl).2 hv⟩
    · rw [addBaseF, SatR_all]
      constructor
      · intro h n v hr h0
        obtain ⟨hnD, hvD⟩ := relD hg hr
        have h5 := cons_ok n _ hnD h4
        have h6 := cons_ok v _ hvD h5
        have h' := (SatR_all _ _).1 (h n hnD) v hvD
        rw [SatR_imp, SatR_imp, hrel _ 2 1 0 g n v h6 rfl rfl rfl,
          SatR_delta0_absolute _ M.mem htr (Form.delta0_ball (.neg (.eq _ _))) _ h6,
          SatR_ball (y := n) rfl, SatR_eq_at rfl rfl] at h'
        exact h' hr (fun x _ hx => by
          rw [SatR_neg, SatR_eq_at (a := x) (b := x) rfl rfl]
          exact fun _ => h0 x hx)
      · intro h n hnD
        rw [SatR_all]
        intro v hvD
        have h5 := cons_ok n _ hnD h4
        have h6 := cons_ok v _ hvD h5
        rw [SatR_imp, SatR_imp, hrel _ 2 1 0 g n v h6 rfl rfl rfl,
          SatR_delta0_absolute _ M.mem htr (Form.delta0_ball (.neg (.eq _ _))) _ h6,
          SatR_ball (y := n) rfl, SatR_eq_at rfl rfl]
        intro hr h0
        refine h n v hr (fun x hx => ?_)
        have := h0 x trivial hx
        rw [SatR_neg, SatR_eq_at (a := x) (b := x) rfl rfl] at this
        exact this rfl
    · rw [addStepF, SatR_all]
      constructor
      · intro h n n' v v' hs hn' hr hr'
        obtain ⟨hnD, hvD⟩ := relD hg hr
        obtain ⟨hn'D, hv'D⟩ := relD hg hr'
        have h5 := cons_ok n _ hnD h4
        have h6 := cons_ok n' _ hn'D h5
        have h7 := cons_ok v _ hvD h6
        have h8 := cons_ok v' _ hv'D h7
        have h' := (SatR_all _ _).1 ((SatR_all _ _).1 ((SatR_all _ _).1 (h n hnD) n' hn'D)
          v hvD) v' hv'D
        rw [SatR_imp, SatR_imp, SatR_imp, SatR_imp, hsucc _ 3 2 n n' h8 rfl rfl,
          SatR_or, SatR_mem_at rfl rfl, SatR_eq_at rfl rfl, hrel _ 4 3 1 g n v h8 rfl rfl rfl,
          hrel _ 4 2 0 g n' v' h8 rfl rfl rfl, hsucc _ 1 0 v v' h8 rfl rfl] at h'
        exact h' hs hn' hr hr'
      · intro h n hnD
        rw [SatR_all]
        intro n' hn'D
        rw [SatR_all]
        intro v hvD
        rw [SatR_all]
        intro v' hv'D
        have h5 := cons_ok n _ hnD h4
        have h6 := cons_ok n' _ hn'D h5
        have h7 := cons_ok v _ hvD h6
        have h8 := cons_ok v' _ hv'D h7
        rw [SatR_imp, SatR_imp, SatR_imp, SatR_imp, hsucc _ 3 2 n n' h8 rfl rfl,
          SatR_or, SatR_mem_at rfl rfl, SatR_eq_at rfl rfl, hrel _ 4 3 1 g n v h8 rfl rfl rfl,
          hrel _ 4 2 0 g n' v' h8 rfl rfl rfl, hsucc _ 1 0 v v' h8 rfl rfl]
        exact h n n' v v'
  rw [addF, SatR_ex]
  refine J_congr (exists_congr fun g => ⟨fun ⟨hg, h⟩ => ?_, fun ⟨hg, h⟩ => ?_⟩)
  · obtain ⟨b1, b2, b3, b4⟩ := block g hg
    rw [SatR_and, SatR_and, SatR_and, b1, b2, b3, b4] at h
    exact ⟨hg, h⟩
  · obtain ⟨b1, b2, b3, b4⟩ := block g hg
    refine ⟨hg, ?_⟩
    rw [SatR_and, SatR_and, SatR_and, b1, b2, b3, b4]
    exact h

end

namespace NatStages

variable (N : M.NatStages) (noLast : ∀ v, J (∃ w, M.o.lt v w))

include noLast in
/-- **The graph of addition on `ω` is a set**, defined over a limit stage above `ω`. -/
theorem exists_addSet {μ : V} (hμ : M.o.IsLimit μ) (hom : M.o.lt N.om μ) : N.AddSetAt μ := by
  unfold AddSetAt
  have := M.eqS_closed
  have htr : ∀ y z, M.stageLt μ y → M.mem z y → M.stageLt μ z := fun _ _ h1 h2 => M.trans_stage h1 h2
  have hω : M.stageLt μ N.omega := N.omega_stage hom
  have hN : ∀ k, M.stageLt μ (N.numeral k) := N.numeral_stage_om hom
  jobtain ⟨A, ⟨_, hA⟩, hAst⟩ := M.exists_defines μ addSetF [N.omega] (fun x hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hω
    · exact absurd hx List.not_mem_nil)
  refine ret ⟨A, fun p => ?_, hAst⟩
  rw [hA p]
  have key : ∀ q k j i, M.stageLt μ q → M.stageLt μ k → M.stageLt μ j → M.stageLt μ i →
      M.stageLt μ p →
      (SatR (M.stageLt μ) M.mem Eq (.and (.mem 3 5) (.and (.mem 2 5) (.and (Form.fPair 0 3 2)
        (.and (Form.fPair 4 0 1) (Form.rename renAdd addF))))) [q, k, j, i, p, N.omega] ↔
        M.mem i N.omega ∧ M.mem j N.omega ∧ M.IsPair q i j ∧ M.IsPair p q k ∧
          M.AddSem (M.stageLt μ) i j k) := by
    intro q k j i hq hk hj hi hp
    have hctx : ∀ x ∈ [q, k, j, i, p, N.omega], M.stageLt μ x := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hq
      · exact hk
      · exact hj
      · exact hi
      · exact hp
      · exact hω
    rw [SatR_and, SatR_and, SatR_and, SatR_and, SatR_mem_at rfl rfl, SatR_mem_at rfl rfl,
      sat_fPair_stage noLast _ 0 3 2 q i j hctx rfl rfl rfl,
      sat_fPair_stage noLast _ 4 0 1 p q k hctx rfl rfl rfl,
      SatR_rename_lt addF 3 renAdd [i, j, k] _ addF_vlt (fun x hx => by
        match x, hx with
        | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl),
      M.sat_addF noLast i j k hi hj hk]
  simp only [Sat, addSetF, SatR_ex]
  constructor
  · rintro ⟨hp, h⟩
    jobtain ⟨i, hi, h⟩ := h
    jobtain ⟨j, hj, h⟩ := h
    jobtain ⟨k, hk, h⟩ := h
    jobtain ⟨q, hq, h⟩ := h
    rw [key q k j i hq hk hj hi hp] at h
    obtain ⟨hiω, hjω, hqij, hpqk, hadd⟩ := h
    jobtain ⟨a, rfl⟩ := (N.mem_omega i).1 hiω
    jobtain ⟨b, rfl⟩ := (N.mem_omega j).1 hjω
    rw [N.addSem_sound hadd] at hpqk
    exact ret ⟨a, b, q, hqij, hpqk⟩
  · intro h
    jobtain ⟨a, b, q, hq, hp⟩ := h
    jobtain ⟨q', hq', hq'μ⟩ := M.lim_pair hμ (hN a) (hN b)
    have hqμ : M.stageLt μ q := M.pair_unique hq' hq ▸ hq'μ
    jobtain ⟨p', hp', hp'μ⟩ := M.lim_pair hμ hqμ (hN (a + b))
    have hpμ : M.stageLt μ p := M.pair_unique hp' hp ▸ hp'μ
    refine ⟨hpμ, ret ⟨N.numeral a, hN a, ret ⟨N.numeral b, hN b, ret ⟨N.numeral (a + b), hN (a + b),
      ret ⟨q, hqμ, ?_⟩⟩⟩⟩⟩
    rw [key q _ _ _ hqμ (hN _) (hN b) (hN a) hpμ]
    exact ⟨(N.mem_omega _).2 (ret ⟨a, rfl⟩), (N.mem_omega _).2 (ret ⟨b, rfl⟩), hq, hp,
      N.addSem_complete noLast hμ hN a b⟩

end NatStages

end Constructible.Univ
