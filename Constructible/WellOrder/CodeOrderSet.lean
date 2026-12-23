/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.WellOrder.CodeFormula

/-!
# The order of formula codes as a set of `L W`

**The relation `{(c, d) | c, d codes of φ, ψ with Form.lt φ ψ}` is a set of `L W`**
(`L.exists_codeOrderSet`), defined over a limit stage containing `ω` and the addition graph by `codeOrdF` (codes by
`L.codeF`, Polish codes by `encF`, lengths by the domains of the coded lists, comparison by
`slexF`).

Counterpart: Devlin, *Constructibility*, II.3 (the order of formulas used by `<_L`); Paulson,
Isabelle/ZF `Formula.thy`.
-/

namespace Constructible.Hierarchy

universe u

/-- `codeF` at `c` under `[m, n, t, s, h, d, c, p, A, ω, 0 … 4]`. -/
def renKc : Nat → Nat
  | 0 => 6 | j + 1 => j + 9

/-- `codeF` at `d` under the same context. -/
def renKd : Nat → Nat
  | 0 => 5 | j + 1 => j + 9

/-- `encF` at `[h, A, ω, 0 … 4]` under the same context. -/
def renE : Nat → Nat
  | 0 => 4 | j + 1 => j + 8

/-- `slexF` at `[s, t, n, m]` under the same context. -/
def renSl : Nat → Nat
  | 0 => 3 | 1 => 2 | 2 => 1 | 3 => 0 | j + 4 => j + 4

/-- Over `[p, A, ω, 0 … 4]`: `p = (c, d)` for codes `c`, `d` of formulas in the order `Form.lt`. -/
def codeOrdF : Form :=
  .ex (.ex (.ex (.ex (.ex (.ex (.ex (.and (Form.fPair 7 6 5) (.and (Form.rename renKc L.codeF)
    (.and (Form.rename renKd L.codeF) (.and (Form.rename renE encF) (.and (L.fRel 4 6 3)
      (.and (L.fRel 4 5 2) (.and (.all (.iff (.mem 0 2) (.ex (L.fRel 5 1 0))))
        (.and (.all (.iff (.mem 0 1) (.ex (L.fRel 4 1 0)))) (Form.rename renSl slexF)))))))))))))))

theorem codeF_vlt : Form.vlt 7 L.codeF = true := by decide
theorem encF_vlt : Form.vlt 8 encF = true := by decide
theorem slexF_vlt : Form.vlt 4 slexF = true := by decide

variable {W : Type u} {o : WO W}

namespace L

variable (em : ∀ p : Prop, p ∨ ¬ p) (noLast : ∀ v : W, ∃ w, o.lt v w) (S : NatStages o)

include em noLast in
/-- **The order of formula codes is a set of `L W`**: over a limit stage `L_μ` containing `ω` and
the addition graph `A`, the pairs `(c, d)` of codes of formulas `φ`, `ψ` with `Form.lt φ ψ` form a
set (in every later stage). -/
theorem exists_codeOrderSet {μ : W} (hμ : o.IsLimit μ) (hom : o.lt S.om μ) {A : L o}
    (hA : IsAddSet S A) (hAμ : stageLt o μ A) :
    ∃ E, (∀ p, mem o p E ↔ ∃ φ ψ c d, IsCode S c φ ∧ IsCode S d ψ ∧ IsPair o p c d ∧
      Form.lt φ ψ) ∧ ∀ w', o.lt μ w' → stageLt o w' E := by
  have htr : ∀ y z, stageLt o μ y → mem o z y → stageLt o μ z := fun _ _ h1 h2 => trans_stage o h1 h2
  have hN : ∀ k, stageLt o μ (numeral S k) := numeral_lt hom
  have hω : stageLt o μ (omega S) := ⟨_, rfl, hom⟩
  have hcμ := code_stage em S hμ hom
  have pairD : ∀ {p a b : L o}, stageLt o μ p → IsPair o p a b → stageLt o μ a ∧ stageLt o μ b := by
    intro p a b hp hpair
    obtain ⟨sg, hsg⟩ := exists_single o em noLast a
    have hsp : mem o sg p := (hpair sg).2 (Or.inl hsg)
    obtain ⟨u, hu, hbu⟩ := double_mem_pair em noLast hpair
    exact ⟨htr sg a (htr p sg hp hsp) ((hsg a).2 rfl), htr u b (htr p u hp hu) hbu⟩
  have relD : ∀ {g a b : L o}, stageLt o μ g → Rel o g a b → stageLt o μ a ∧ stageLt o μ b :=
    fun hg ⟨p, hp, hpair⟩ => pairD (htr _ p hg hp) hpair
  have cons_ok : ∀ (x : L o) (l : List (L o)), stageLt o μ x → (∀ y ∈ l, stageLt o μ y) →
      ∀ y ∈ x :: l, stageLt o μ y := by
    intro x l hx hl y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hx
    · exact hl y hy
  have hrel : ∀ (l : List (L o)) (ig ia ib : Nat) (g a b : L o), (∀ x ∈ l, stageLt o μ x) →
      l[ig]? = some g → l[ia]? = some a → l[ib]? = some b →
      (SatR (stageLt o μ) (mem o) Eq (L.fRel ig ia ib) l ↔ Rel o g a b) := by
    intro l ig ia ib g a b hl h1 h2 h3
    rw [SatR_delta0_absolute _ (mem o) htr (L.delta0_fRel ig ia ib) l hl, sat_fRel o em noLast h1 h2 h3]
  let ps : List (L o) := [A, omega S, numeral S 0, numeral S 1, numeral S 2, numeral S 3, numeral S 4]
  have hps : ∀ x ∈ ps, stageLt o μ x := by
    intro x hx
    simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hAμ
    · exact hω
    all_goals exact hN _
  -- the domain of a coded list
  have dom_iff : ∀ {u n : L o} {v : List Nat}, stageLt o μ u → stageLt o μ n →
      IsValCode S u (v.map (numeral S)) →
      ((∀ k, stageLt o μ k → (mem o k n ↔ ∃ x, stageLt o μ x ∧ Rel o u k x)) ↔
        n = numeral S v.length) := by
    intro u n v hu hn hv
    constructor
    · intro h
      apply ext o
      intro k
      rw [mem_numeral S em]
      constructor
      · intro hk
        obtain ⟨x, _, p, hp, hpair⟩ := (h k (htr n k hn hk)).1 hk
        obtain ⟨i, y, hiy, hpiy⟩ := (hv p).1 hp
        obtain ⟨rfl, _⟩ := pair_inj o em noLast hpair hpiy
        exact ⟨i, by simpa using (List.getElem?_eq_some_iff.1 hiy).1, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        have hi' : i < (v.map (numeral S)).length := by simpa using hi
        have hr := (rel_valCode em noLast S hv i _).2 (List.getElem?_eq_getElem hi')
        exact (h _ (hN i)).2 ⟨_, (relD hu hr).2, hr⟩
    · rintro rfl k _
      rw [mem_numeral S em]
      constructor
      · rintro ⟨i, hi, rfl⟩
        have hi' : i < (v.map (numeral S)).length := by simpa using hi
        have hr := (rel_valCode em noLast S hv i _).2 (List.getElem?_eq_getElem hi')
        exact ⟨_, (relD hu hr).2, hr⟩
      · rintro ⟨x, _, p, hp, hpair⟩
        obtain ⟨i, y, hiy, hpiy⟩ := (hv p).1 hp
        obtain ⟨rfl, _⟩ := pair_inj o em noLast hpair hpiy
        exact ⟨i, by simpa using (List.getElem?_eq_some_iff.1 hiy).1, rfl⟩
  -- the matrix
  have matrix : ∀ m n t s h d c p, stageLt o μ m → stageLt o μ n → stageLt o μ t → stageLt o μ s →
      stageLt o μ h → stageLt o μ d → stageLt o μ c → stageLt o μ p →
      (SatR (stageLt o μ) (mem o) Eq (.and (Form.fPair 7 6 5) (.and (Form.rename renKc L.codeF)
        (.and (Form.rename renKd L.codeF) (.and (Form.rename renE encF) (.and (L.fRel 4 6 3)
          (.and (L.fRel 4 5 2) (.and (.all (.iff (.mem 0 2) (.ex (L.fRel 5 1 0))))
            (.and (.all (.iff (.mem 0 1) (.ex (L.fRel 4 1 0)))) (Form.rename renSl slexF)))))))))
        (m :: n :: t :: s :: h :: d :: c :: p :: ps) ↔
      IsPair o p c d ∧ (∃ φ, IsCode S c φ) ∧ (∃ ψ, IsCode S d ψ) ∧ EncSemD S (stageLt o μ) A h ∧
        Rel o h c s ∧ Rel o h d t ∧
        (∀ k, stageLt o μ k → (mem o k n ↔ ∃ x, stageLt o μ x ∧ Rel o s k x)) ∧
        (∀ k, stageLt o μ k → (mem o k m ↔ ∃ x, stageLt o μ x ∧ Rel o t k x)) ∧
        SLexSem s t n m) := by
    intro m n t s h d c p hm hn ht hs hh hd hc hp
    have h15 := cons_ok m _ hm (cons_ok n _ hn (cons_ok t _ ht (cons_ok s _ hs (cons_ok h _ hh
      (cons_ok d _ hd (cons_ok c _ hc (cons_ok p _ hp hps)))))))
    rw [SatR_and, SatR_and, SatR_and, SatR_and, SatR_and, SatR_and, SatR_and, SatR_and,
      SatR_delta0_absolute _ (mem o) htr (Form.delta0_fPair 7 6 5) _ h15,
      sat_fPair o em noLast rfl rfl rfl,
      SatR_rename_lt L.codeF 7 renKc [c, omega S, numeral S 0, numeral S 1, numeral S 2, numeral S 3,
        numeral S 4] _ codeF_vlt (fun i hi => by
          match i, hi with
          | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl
          | 6, _ => rfl),
      sat_codeF_stage em S noLast hμ hN hω c hc,
      SatR_rename_lt L.codeF 7 renKd [d, omega S, numeral S 0, numeral S 1, numeral S 2, numeral S 3,
        numeral S 4] _ codeF_vlt (fun i hi => by
          match i, hi with
          | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl
          | 6, _ => rfl),
      sat_codeF_stage em S noLast hμ hN hω d hd,
      SatR_rename_lt encF 8 renE [h, A, omega S, numeral S 0, numeral S 1, numeral S 2, numeral S 3,
        numeral S 4] _ encF_vlt (fun i hi => by
          match i, hi with
          | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl
          | 6, _ => rfl | 7, _ => rfl),
      sat_encF em noLast S h A (fun x hx => by
        rcases List.mem_cons.1 hx with rfl | hx
        · exact hh
        · exact hps x hx),
      hrel _ 4 6 3 h c s h15 rfl rfl rfl, hrel _ 4 5 2 h d t h15 rfl rfl rfl,
      SatR_rename_lt slexF 4 renSl [s, t, n, m] _ slexF_vlt (fun i hi => by
          match i, hi with
          | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl),
      sat_slexF em noLast s t n m (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact hs
        · exact ht
        · exact hn
        · exact hm),
      SatR_all em, SatR_all em]
    have domS : ∀ k, stageLt o μ k →
        (SatR (stageLt o μ) (mem o) Eq (.iff (.mem 0 2) (.ex (L.fRel 5 1 0)))
          (k :: m :: n :: t :: s :: h :: d :: c :: p :: ps) ↔
        (mem o k n ↔ ∃ x, stageLt o μ x ∧ Rel o s k x)) := by
      intro k hk
      rw [SatR_iff em, SatR_mem_at rfl rfl, SatR_ex]
      refine iff_congr Iff.rfl (exists_congr fun x => and_congr_right fun hx => ?_)
      exact hrel _ 5 1 0 s k x (cons_ok x _ hx (cons_ok k _ hk h15)) rfl rfl rfl
    have domT : ∀ k, stageLt o μ k →
        (SatR (stageLt o μ) (mem o) Eq (.iff (.mem 0 1) (.ex (L.fRel 4 1 0)))
          (k :: m :: n :: t :: s :: h :: d :: c :: p :: ps) ↔
        (mem o k m ↔ ∃ x, stageLt o μ x ∧ Rel o t k x)) := by
      intro k hk
      rw [SatR_iff em, SatR_mem_at rfl rfl, SatR_ex]
      refine iff_congr Iff.rfl (exists_congr fun x => and_congr_right fun hx => ?_)
      exact hrel _ 4 1 0 t k x (cons_ok x _ hx (cons_ok k _ hk h15)) rfl rfl rfl
    exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
      (and_congr Iff.rfl (and_congr Iff.rfl (and_congr
        (forall_congr' fun k => imp_congr_right fun hk => domS k hk)
        (and_congr (forall_congr' fun k => imp_congr_right fun hk => domT k hk) Iff.rfl)))))))
  obtain ⟨E, ⟨_, hE⟩, hEst⟩ := exists_defines o μ codeOrdF ps hps
  refine ⟨E, fun p => ?_, hEst⟩
  rw [hE p]
  constructor
  · rintro ⟨hp, hsat⟩
    simp only [codeOrdF, SatR_ex] at hsat
    obtain ⟨c, hc, d, hd, h, hh, s, hs, t, ht, n, hn, m, hm, hM⟩ := hsat
    rw [matrix m n t s h d c p hm hn ht hs hh hd hc hp] at hM
    obtain ⟨hpcd, ⟨φ, hφ⟩, ⟨ψ, hψ⟩, he, hcs, hdt, hdomS, hdomT, hsl⟩ := hM
    have he' := encSemD_encSem S he
    have hvs := encSem_sound em noLast S hA he' φ c s hφ hcs
    have hvt := encSem_sound em noLast S hA he' ψ d t hψ hdt
    have hn' := (dom_iff hs hn hvs).1 hdomS
    have hm' := (dom_iff ht hm hvt).1 hdomT
    subst hn' hm'
    exact ⟨φ, ψ, c, d, hφ, hψ, hpcd, (formLt_iff em noLast S hA he' he' hφ hψ hcs hdt).2 hsl⟩
  · rintro ⟨φ, ψ, c, d, hφ, hψ, hpcd, hlt⟩
    have hcD := hcμ φ c hφ
    have hdD := hcμ ψ d hψ
    obtain ⟨q, hq, hqμ⟩ := lim_pair o em hμ hcD hdD
    have hp : stageLt o μ p := pair_unique hq hpcd ▸ hqμ
    obtain ⟨h₁, s, h₁μ, hsμ, he₁, hr₁, hv₁⟩ := encSemD_complete em noLast S hμ hom hA φ c hφ
    obtain ⟨h₂, t, h₂μ, htμ, he₂, hr₂, hv₂⟩ := encSemD_complete em noLast S hμ hom hA ψ d hψ
    obtain ⟨h, hh, hhμ⟩ := lim_union em hμ h₁μ h₂μ
    have hR : ∀ x y, Rel o h x y ↔ Rel o h₁ x y ∨ Rel o h₂ x y := by
      intro x y
      constructor
      · rintro ⟨p', hp', hpair⟩
        rcases (hh p').1 hp' with hp' | hp'
        · exact Or.inl ⟨p', hp', hpair⟩
        · exact Or.inr ⟨p', hp', hpair⟩
      · rintro (⟨p', hp', hpair⟩ | ⟨p', hp', hpair⟩)
        · exact ⟨p', (hh p').2 (Or.inl hp'), hpair⟩
        · exact ⟨p', (hh p').2 (Or.inr hp'), hpair⟩
    have he : EncSemD S (stageLt o μ) A h := (encSemD_iff_at S).2 fun x y hr => by
      rcases (hR x y).1 hr with hr | hr
      · exact encClausesIn_mono S (fun a b hab => (hR a b).2 (Or.inl hab))
          ((encSemD_iff_at S).1 he₁ x y hr)
      · exact encClausesIn_mono S (fun a b hab => (hR a b).2 (Or.inr hab))
          ((encSemD_iff_at S).1 he₂ x y hr)
    have hcs : Rel o h c s := (hR c s).2 (Or.inl hr₁)
    have hdt : Rel o h d t := (hR d t).2 (Or.inr hr₂)
    have he' := encSemD_encSem S he
    refine ⟨hp, ?_⟩
    simp only [codeOrdF, SatR_ex]
    refine ⟨c, hcD, d, hdD, h, hhμ, s, hsμ, t, htμ, numeral S φ.enc.length, hN _,
      numeral S ψ.enc.length, hN _, ?_⟩
    rw [matrix _ _ _ _ _ _ _ _ (hN _) (hN _) htμ hsμ hhμ hdD hcD hp]
    exact ⟨hpcd, ⟨φ, hφ⟩, ⟨ψ, hψ⟩, he, hcs, hdt, (dom_iff hsμ (hN _) hv₁).2 rfl,
      (dom_iff htμ (hN _) hv₂).2 rfl, (formLt_iff em noLast S hA he' he' hφ hψ hcs hdt).1 hlt⟩

end L

end Constructible.Hierarchy
