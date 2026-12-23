/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.Condensation.DefinableElement

/-!
# Addition of the natural numbers of `L W`, witnessed by finite functions

The order of formula codes inside `L W` needs the concatenation of coded lists, hence the addition of
numerals. `L.AddSem D i j k`: some relation `g` in the domain `D`, total on `j ∪ {j}`, has `g(∅) = i`,
`g(n ∪ {n}) = g(n) ∪ {g(n)}` and `g(j) = k`.

* `L.addSem_sound`: on numerals, `AddSem D (numeral a) (numeral b) k` gives `k = numeral (a + b)`;
* `L.addSem_complete`: in a limit stage containing the numerals, the witness exists;
* `addF`, `L.sat_addF`: the formula of `AddSem`;
* `L.exists_addSet`: **the graph of addition on `ω` is a set of `L W`**.

Counterpart: Devlin, *Constructibility*, I.9 (absoluteness of arithmetic for transitive models
containing `ω`); Paulson, Isabelle/ZF `Rec_Separation.thy`.
-/

namespace Constructible.Hierarchy

universe u

/-- Over `[g, i, j, k]`: `g` is total on `j ∪ {j}`. -/
def addTotF : Form := .all (.imp (.or (.mem 0 3) (.eq 0 3)) (.ex (L.fRel 2 1 0)))

/-- Same context: `g(∅) = i`. -/
def addBaseF : Form :=
  .all (.all (.imp (L.fRel 2 1 0) (.imp (Form.ball 1 (.neg (.eq 0 0))) (.eq 0 3))))

/-- Same context: `g(n ∪ {n}) = g(n) ∪ {g(n)}` on `j ∪ {j}`. -/
def addStepF : Form :=
  .all (.all (.all (.all (.imp (Form.fSuccF 3 2) (.imp (.or (.mem 2 6) (.eq 2 6))
    (.imp (L.fRel 4 3 1) (.imp (L.fRel 4 2 0) (Form.fSuccF 1 0))))))))

/-- **`k = i + j`** over `[i, j, k]`. -/
def addF : Form := .ex (.and addTotF (.and addBaseF (.and addStepF (L.fRel 0 2 3))))

/-- `0 ↦ 3`, `1 ↦ 2`, `2 ↦ 1`: `addF` at `(i, j, k)` under `[q, k, j, i, p, ω]`. -/
def renAdd : Nat → Nat
  | 0 => 3
  | 1 => 2
  | 2 => 1
  | j + 3 => j + 3

/-- Over `[p, ω]`: `p = ((i, j), k)` with `i, j ∈ ω` and `k = i + j`. -/
def addSetF : Form :=
  .ex (.ex (.ex (.ex (.and (.mem 3 5) (.and (.mem 2 5) (.and (Form.fPair 0 3 2)
    (.and (Form.fPair 4 0 1) (Form.rename renAdd addF))))))))

theorem addF_vlt : Form.vlt 3 addF = true := by decide

variable {W : Type u} {o : WO W}

namespace L

variable (em : ∀ p : Prop, p ∨ ¬ p) (noLast : ∀ v : W, ∃ w, o.lt v w) (S : NatStages o)

/-- `k = i + j`, witnessed by a relation `g ∈ D`, total on `j ∪ {j}`, that satisfies the recursion of addition. -/
def AddSem (D : L o → Prop) (i j k : L o) : Prop :=
  ∃ g, D g ∧ (∀ n, (mem o n j ∨ n = j) → ∃ v, Rel o g n v) ∧
    (∀ n v, Rel o g n v → (∀ x, ¬ mem o x n) → v = i) ∧
    (∀ n n' v v', IsSuccSet o n n' → (mem o n' j ∨ n' = j) → Rel o g n v → Rel o g n' v' →
      IsSuccSet o v v') ∧
    Rel o g j k

include em in
theorem isSuccSet_numeral_succ (n : Nat) : IsSuccSet o (numeral S n) (numeral S (n + 1)) :=
  fun z => mem_numeral_succ S em n z

include em in
theorem numeral_succ_unique {n : Nat} {y : L o} (h : IsSuccSet o (numeral S n) y) :
    y = numeral S (n + 1) :=
  ext o _ _ fun z => (h z).trans (mem_numeral_succ S em n z).symm

include em in
/-- **Soundness**: on numerals, the witnessed sum is the sum. -/
theorem addSem_sound {D : L o → Prop} {a b : Nat} {k : L o}
    (h : AddSem D (numeral S a) (numeral S b) k) : k = numeral S (a + b) := by
  obtain ⟨g, _, htot, hbase, hstep, hk⟩ := h
  have claim : ∀ n, n ≤ b → ∀ v, Rel o g (numeral S n) v → v = numeral S (a + n) := by
    intro n
    induction n with
    | zero =>
      intro _ v hv
      exact hbase _ v hv (not_mem_numeral_zero S)
    | succ n ih =>
      intro hn v hv
      have hnb : n < b := Nat.lt_of_succ_le hn
      obtain ⟨v₀, hv₀⟩ := htot (numeral S n) (Or.inl ((mem_numeral S em b _).2 ⟨n, hnb, rfl⟩))
      have h₀ := ih (Nat.le_of_lt hnb) v₀ hv₀
      subst h₀
      have hmem : mem o (numeral S (n + 1)) (numeral S b) ∨ numeral S (n + 1) = numeral S b := by
        rcases Nat.lt_or_eq_of_le hn with h | h
        · exact Or.inl ((mem_numeral S em b _).2 ⟨n + 1, h, rfl⟩)
        · exact Or.inr (by rw [h])
      have hs := hstep _ _ _ v (isSuccSet_numeral_succ em S n) hmem hv₀ hv
      exact numeral_succ_unique em S hs
  exact claim b (Nat.le_refl b) k hk

include em noLast in
/-- **Completeness**: in a limit stage containing the numerals, `AddSem` holds at
`(numeral a, numeral b, numeral (a + b))`. -/
theorem addSem_complete {μ : W} (hμ : o.IsLimit μ) (hnum : ∀ k, stageLt o μ (numeral S k))
    (a b : Nat) : AddSem (stageLt o μ) (numeral S a) (numeral S b) (numeral S (a + b)) := by
  -- the function `{(numeral n, numeral (a + n)) | n ≤ b}`
  have hg : ∀ m, ∃ g, stageLt o μ g ∧ ∀ p, mem o p g ↔
      ∃ n, n ≤ m ∧ IsPair o p (numeral S n) (numeral S (a + n)) := by
    intro m
    induction m with
    | zero =>
      obtain ⟨q, hq, hqμ⟩ := lim_pair o em hμ (hnum 0) (hnum (a + 0))
      obtain ⟨g, hg, hgμ⟩ := lim_insert o em hμ (hnum 0) hqμ
      refine ⟨g, hgμ, fun p => ?_⟩
      rw [hg p]
      constructor
      · rintro (hp | rfl)
        · exact absurd hp (not_mem_numeral_zero S p)
        · exact ⟨0, Nat.le_refl 0, hq⟩
      · rintro ⟨n, hn, hp⟩
        rw [Nat.le_zero.1 hn] at hp
        exact Or.inr (pair_unique hp hq)
    | succ m ih =>
      obtain ⟨g₀, hg₀μ, hg₀⟩ := ih
      obtain ⟨q, hq, hqμ⟩ := lim_pair o em hμ (hnum (m + 1)) (hnum (a + (m + 1)))
      obtain ⟨g, hg, hgμ⟩ := lim_insert o em hμ hg₀μ hqμ
      refine ⟨g, hgμ, fun p => ?_⟩
      rw [hg p, hg₀ p]
      constructor
      · rintro (⟨n, hn, hp⟩ | rfl)
        · exact ⟨n, Nat.le_succ_of_le hn, hp⟩
        · exact ⟨m + 1, Nat.le_refl _, hq⟩
      · rintro ⟨n, hn, hp⟩
        rcases Nat.lt_or_eq_of_le hn with h | rfl
        · exact Or.inl ⟨n, Nat.le_of_lt_succ h, hp⟩
        · exact Or.inr (pair_unique hp hq)
  obtain ⟨g, hgμ, hgp⟩ := hg b
  have hR : ∀ x y, Rel o g x y ↔ ∃ n, n ≤ b ∧ x = numeral S n ∧ y = numeral S (a + n) := by
    intro x y
    constructor
    · rintro ⟨p, hp, hpair⟩
      obtain ⟨n, hn, hpn⟩ := (hgp p).1 hp
      obtain ⟨rfl, rfl⟩ := pair_inj o em noLast hpair hpn
      exact ⟨n, hn, rfl, rfl⟩
    · rintro ⟨n, hn, rfl, rfl⟩
      obtain ⟨p, hp⟩ := exists_pair o em noLast (numeral S n) (numeral S (a + n))
      exact ⟨p, (hgp p).2 ⟨n, hn, hp⟩, hp⟩
  refine ⟨g, hgμ, fun n hn => ?_, fun n v hrel h0 => ?_, fun n n' v v' hs hn' hr hr' => ?_,
    (hR _ _).2 ⟨b, Nat.le_refl b, rfl, rfl⟩⟩
  · rcases hn with hn | rfl
    · obtain ⟨i, hi, rfl⟩ := (mem_numeral S em b n).1 hn
      exact ⟨_, (hR _ _).2 ⟨i, Nat.le_of_lt hi, rfl, rfl⟩⟩
    · exact ⟨_, (hR _ _).2 ⟨b, Nat.le_refl b, rfl, rfl⟩⟩
  · obtain ⟨i, _, rfl, rfl⟩ := (hR _ _).1 hrel
    cases i with
    | zero => rfl
    | succ i => exact absurd ((mem_numeral S em (i + 1) _).2 ⟨0, Nat.succ_pos i, rfl⟩) (h0 _)
  · obtain ⟨i, _, rfl, rfl⟩ := (hR _ _).1 hr
    obtain ⟨i', _, rfl, rfl⟩ := (hR _ _).1 hr'
    have h1 := numeral_succ_unique em S hs
    have h2 : i' = i + 1 := numeral_injective S em h1
    subst h2
    exact isSuccSet_numeral_succ em S (a + i)

include em noLast in
/-- **The formula of `AddSem`**: in a stage `L_δ`, `addF` means `AddSem (stageLt δ)`. -/
theorem sat_addF {δ : W} (i j k : L o) (hi : stageLt o δ i) (hj : stageLt o δ j)
    (hk : stageLt o δ k) :
    SatR (stageLt o δ) (mem o) Eq addF [i, j, k] ↔ AddSem (stageLt o δ) i j k := by
  have htr : ∀ y z, stageLt o δ y → mem o z y → stageLt o δ z := fun _ _ h1 h2 => trans_stage o h1 h2
  -- the components of a relation in the domain are in the domain
  have relD : ∀ {g n v : L o}, stageLt o δ g → Rel o g n v → stageLt o δ n ∧ stageLt o δ v := by
    intro g n v hg hr
    obtain ⟨p, hp, hpair⟩ := hr
    have hpD := htr g p hg hp
    obtain ⟨sg, hsg⟩ := exists_single o em noLast n
    have hsp : mem o sg p := (hpair sg).2 (Or.inl hsg)
    obtain ⟨u, hu, hvu⟩ := double_mem_pair em noLast hpair
    exact ⟨htr sg n (htr p sg hpD hsp) ((hsg n).2 rfl), htr u v (htr p u hpD hu) hvu⟩
  -- `fRel` and `fSuccF` in the domain
  have hrel : ∀ (l : List (L o)) (ig ia ib : Nat) (g a b : L o), (∀ x ∈ l, stageLt o δ x) →
      l[ig]? = some g → l[ia]? = some a → l[ib]? = some b →
      (SatR (stageLt o δ) (mem o) Eq (L.fRel ig ia ib) l ↔ Rel o g a b) := by
    intro l ig ia ib g a b hl h1 h2 h3
    rw [SatR_delta0_absolute _ (mem o) htr (L.delta0_fRel ig ia ib) l hl, sat_fRel o em noLast h1 h2 h3]
  have hsucc : ∀ (l : List (L o)) (ia ib : Nat) (a b : L o), (∀ x ∈ l, stageLt o δ x) →
      l[ia]? = some a → l[ib]? = some b →
      (SatR (stageLt o δ) (mem o) Eq (Form.fSuccF ia ib) l ↔ IsSuccSet o a b) := by
    intro l ia ib a b hl h1 h2
    rw [SatR_delta0_absolute _ (mem o) htr (Form.delta0_fSuccF ia ib) l hl, sat_fSuccF em h1 h2]
  have cons_ok : ∀ (x : L o) (l : List (L o)), stageLt o δ x → (∀ y ∈ l, stageLt o δ y) →
      ∀ y ∈ x :: l, stageLt o δ y := by
    intro x l hx hl y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hx
    · exact hl y hy
  have block : ∀ g, stageLt o δ g →
      ((SatR (stageLt o δ) (mem o) Eq addTotF [g, i, j, k] ↔
          ∀ n, (mem o n j ∨ n = j) → ∃ v, Rel o g n v) ∧
        (SatR (stageLt o δ) (mem o) Eq addBaseF [g, i, j, k] ↔
          ∀ n v, Rel o g n v → (∀ x, ¬ mem o x n) → v = i) ∧
        (SatR (stageLt o δ) (mem o) Eq addStepF [g, i, j, k] ↔
          ∀ n n' v v', IsSuccSet o n n' → (mem o n' j ∨ n' = j) → Rel o g n v →
            Rel o g n' v' → IsSuccSet o v v') ∧
        (SatR (stageLt o δ) (mem o) Eq (L.fRel 0 2 3) [g, i, j, k] ↔ Rel o g j k)) := by
    intro g hg
    have h4 : ∀ y ∈ [g, i, j, k], stageLt o δ y := by
      intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact hg
      · exact hi
      · exact hj
      · exact hk
    refine ⟨?_, ?_, ?_, hrel _ 0 2 3 g j k h4 rfl rfl rfl⟩
    · rw [addTotF, SatR_all em]
      constructor
      · intro h n hn
        have hnD : stageLt o δ n := by
          rcases hn with hn | rfl
          · exact htr j n hj hn
          · exact hj
        have h5 := cons_ok n _ hnD h4
        have h' := (SatR_imp em _ _ _).1 (h n hnD)
        rw [SatR_or em, SatR_mem_at rfl rfl, SatR_eq_at rfl rfl, SatR_ex] at h'
        obtain ⟨v, hvD, hv⟩ := h' hn
        exact ⟨v, (hrel _ 2 1 0 g n v (cons_ok v _ hvD h5) rfl rfl rfl).1 hv⟩
      · intro h n hnD
        have h5 := cons_ok n _ hnD h4
        rw [SatR_imp em, SatR_or em, SatR_mem_at rfl rfl, SatR_eq_at rfl rfl, SatR_ex]
        intro hn
        obtain ⟨v, hv⟩ := h n hn
        have hvD := (relD hg hv).2
        exact ⟨v, hvD, (hrel _ 2 1 0 g n v (cons_ok v _ hvD h5) rfl rfl rfl).2 hv⟩
    · rw [addBaseF, SatR_all em]
      constructor
      · intro h n v hr h0
        obtain ⟨hnD, hvD⟩ := relD hg hr
        have h5 := cons_ok n _ hnD h4
        have h6 := cons_ok v _ hvD h5
        have h' := (SatR_all em _ _).1 (h n hnD) v hvD
        rw [SatR_imp em, SatR_imp em, hrel _ 2 1 0 g n v h6 rfl rfl rfl,
          SatR_delta0_absolute _ (mem o) htr (Form.delta0_ball (.neg (.eq _ _))) _ h6,
          SatR_ball em (y := n) rfl, SatR_eq_at rfl rfl] at h'
        exact h' hr (fun x _ hx => by
          rw [SatR_neg, SatR_eq_at (a := x) (b := x) rfl rfl]
          exact fun _ => h0 x hx)
      · intro h n hnD
        rw [SatR_all em]
        intro v hvD
        have h5 := cons_ok n _ hnD h4
        have h6 := cons_ok v _ hvD h5
        rw [SatR_imp em, SatR_imp em, hrel _ 2 1 0 g n v h6 rfl rfl rfl,
          SatR_delta0_absolute _ (mem o) htr (Form.delta0_ball (.neg (.eq _ _))) _ h6,
          SatR_ball em (y := n) rfl, SatR_eq_at rfl rfl]
        intro hr h0
        refine h n v hr (fun x hx => ?_)
        have := h0 x trivial hx
        rw [SatR_neg, SatR_eq_at (a := x) (b := x) rfl rfl] at this
        exact this rfl
    · rw [addStepF, SatR_all em]
      constructor
      · intro h n n' v v' hs hn' hr hr'
        obtain ⟨hnD, hvD⟩ := relD hg hr
        obtain ⟨hn'D, hv'D⟩ := relD hg hr'
        have h5 := cons_ok n _ hnD h4
        have h6 := cons_ok n' _ hn'D h5
        have h7 := cons_ok v _ hvD h6
        have h8 := cons_ok v' _ hv'D h7
        have h' := (SatR_all em _ _).1 ((SatR_all em _ _).1 ((SatR_all em _ _).1 (h n hnD) n' hn'D)
          v hvD) v' hv'D
        rw [SatR_imp em, SatR_imp em, SatR_imp em, SatR_imp em, hsucc _ 3 2 n n' h8 rfl rfl,
          SatR_or em, SatR_mem_at rfl rfl, SatR_eq_at rfl rfl, hrel _ 4 3 1 g n v h8 rfl rfl rfl,
          hrel _ 4 2 0 g n' v' h8 rfl rfl rfl, hsucc _ 1 0 v v' h8 rfl rfl] at h'
        exact h' hs hn' hr hr'
      · intro h n hnD
        rw [SatR_all em]
        intro n' hn'D
        rw [SatR_all em]
        intro v hvD
        rw [SatR_all em]
        intro v' hv'D
        have h5 := cons_ok n _ hnD h4
        have h6 := cons_ok n' _ hn'D h5
        have h7 := cons_ok v _ hvD h6
        have h8 := cons_ok v' _ hv'D h7
        rw [SatR_imp em, SatR_imp em, SatR_imp em, SatR_imp em, hsucc _ 3 2 n n' h8 rfl rfl,
          SatR_or em, SatR_mem_at rfl rfl, SatR_eq_at rfl rfl, hrel _ 4 3 1 g n v h8 rfl rfl rfl,
          hrel _ 4 2 0 g n' v' h8 rfl rfl rfl, hsucc _ 1 0 v v' h8 rfl rfl]
        exact h n n' v v'
  rw [addF, SatR_ex]
  constructor
  · rintro ⟨g, hg, h⟩
    obtain ⟨b1, b2, b3, b4⟩ := block g hg
    rw [SatR_and, SatR_and, SatR_and, b1, b2, b3, b4] at h
    exact ⟨g, hg, h⟩
  · rintro ⟨g, hg, h⟩
    obtain ⟨b1, b2, b3, b4⟩ := block g hg
    refine ⟨g, hg, ?_⟩
    rw [SatR_and, SatR_and, SatR_and, b1, b2, b3, b4]
    exact h

include em noLast in
/-- **The graph of addition on `ω` is a set of `L W`**, defined over a limit stage above `ω`. -/
theorem exists_addSet {μ : W} (hμ : o.IsLimit μ) (hom : o.lt S.om μ) :
    ∃ A, (∀ p, mem o p A ↔ ∃ a b q, IsPair o q (numeral S a) (numeral S b) ∧
      IsPair o p q (numeral S (a + b))) ∧ ∀ w', o.lt μ w' → stageLt o w' A := by
  have htr : ∀ y z, stageLt o μ y → mem o z y → stageLt o μ z := fun _ _ h1 h2 => trans_stage o h1 h2
  have hω : stageLt o μ (omega S) := ⟨_, rfl, hom⟩
  have hN : ∀ k, stageLt o μ (numeral S k) := numeral_lt hom
  obtain ⟨A, ⟨_, hA⟩, hAst⟩ := exists_defines o μ addSetF [omega S] (fun x hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hω
    · exact absurd hx List.not_mem_nil)
  refine ⟨A, fun p => ?_, hAst⟩
  rw [hA p]
  have key : ∀ q k j i, stageLt o μ q → stageLt o μ k → stageLt o μ j → stageLt o μ i →
      stageLt o μ p →
      (SatR (stageLt o μ) (mem o) Eq (.and (.mem 3 5) (.and (.mem 2 5) (.and (Form.fPair 0 3 2)
        (.and (Form.fPair 4 0 1) (Form.rename renAdd addF))))) [q, k, j, i, p, omega S] ↔
        mem o i (omega S) ∧ mem o j (omega S) ∧ IsPair o q i j ∧ IsPair o p q k ∧
          AddSem (stageLt o μ) i j k) := by
    intro q k j i hq hk hj hi hp
    have hctx : ∀ x ∈ [q, k, j, i, p, omega S], stageLt o μ x := by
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
      SatR_delta0_absolute _ (mem o) htr (Form.delta0_fPair 0 3 2) _ hctx,
      sat_fPair o em noLast rfl rfl rfl,
      SatR_delta0_absolute _ (mem o) htr (Form.delta0_fPair 4 0 1) _ hctx,
      sat_fPair o em noLast rfl rfl rfl,
      SatR_rename_lt addF 3 renAdd [i, j, k] _ addF_vlt (fun x hx => by
        match x, hx with
        | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl),
      sat_addF em noLast i j k hi hj hk]
  simp only [addSetF, SatR_ex]
  constructor
  · rintro ⟨hp, i, hi, j, hj, k, hk, q, hq, h⟩
    rw [key q k j i hq hk hj hi hp] at h
    obtain ⟨hiω, hjω, hqij, hpqk, hadd⟩ := h
    obtain ⟨a, rfl⟩ := (mem_omega S em i).1 hiω
    obtain ⟨b, rfl⟩ := (mem_omega S em j).1 hjω
    rw [addSem_sound em S hadd] at hpqk
    exact ⟨a, b, q, hqij, hpqk⟩
  · rintro ⟨a, b, q, hq, hp⟩
    obtain ⟨q', hq', hq'μ⟩ := lim_pair o em hμ (hN a) (hN b)
    have hqμ : stageLt o μ q := pair_unique hq' hq ▸ hq'μ
    obtain ⟨p', hp', hp'μ⟩ := lim_pair o em hμ hqμ (hN (a + b))
    have hpμ : stageLt o μ p := pair_unique hp' hp ▸ hp'μ
    refine ⟨hpμ, numeral S a, hN a, numeral S b, hN b, numeral S (a + b), hN (a + b), q, hqμ, ?_⟩
    rw [key q _ _ _ hqμ (hN _) (hN b) (hN a) hpμ]
    exact ⟨(mem_omega S em _).2 ⟨a, rfl⟩, (mem_omega S em _).2 ⟨b, rfl⟩, hq, hp,
      addSem_complete em noLast S hμ hN a b⟩

end L

end Constructible.Hierarchy
