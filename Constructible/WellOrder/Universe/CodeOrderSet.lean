/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.WellOrder.CodeOrderSet
import Constructible.WellOrder.Universe.CodeFormula

/-!
# The order of formula codes is a set of the universe

The general form of `Constructible.WellOrder.CodeOrderSet`: relative to `[Truth]` and over a universe
`M : Univ V S` with numerals `N : M.NatStages`.
The formula `codeOrdF` is that of `Constructible.WellOrder.CodeOrderSet`.

* `NatStages.exists_codeOrderSet`: **the order of formula codes is a set**: over a limit stage `L_μ` containing
  `ω` and the addition graph `A`, the pairs `(c, d)` of codes of formulas `φ`, `ψ` with `Rel.formLt φ ψ` form a set
  (in every later stage), `N.CodeOrderSetAt μ`.
-/

set_option linter.concreteInstances false

universe u

namespace Constructible.Univ.NatStages

open Hierarchy (Form renKc renKd renE renSl codeOrdF codeF_vlt encF_vlt slexF_vlt encF slexF)
open Hierarchy.L (fRel codeF)
open Truth Constructible.Rel

variable [Truth] {V S : Type u} {M : Univ V S} (N : M.NatStages) (noLast : ∀ v, J (∃ w, M.o.lt v w))

include noLast in
/-- **The order of formula codes is a set**: over a limit stage `L_μ` containing `ω` and
the addition graph `A`, the pairs `(c, d)` of codes of formulas `φ`, `ψ` with `Rel.formLt φ ψ` form a
set (in every later stage). -/
theorem exists_codeOrderSet {μ : V} (hμ : M.o.IsLimit μ) (hom : M.o.lt N.om μ) {A : S}
    (hA : N.IsAddSet A) (hAμ : M.stageLt μ A) : N.CodeOrderSetAt μ := by
  unfold CodeOrderSetAt
  have := M.eqS_closed
  have htr : ∀ y z, M.stageLt μ y → M.mem z y → M.stageLt μ z := fun _ _ h1 h2 => M.trans_stage h1 h2
  have hN : ∀ k, M.stageLt μ (N.numeral k) := N.numeral_stage_om hom
  have hω : M.stageLt μ N.omega := N.omega_stage hom
  have hcμ := N.code_stage hμ hom
  have relD : ∀ {g a b : S}, M.stageLt μ g → M.Rel g a b → M.stageLt μ a ∧ M.stageLt μ b :=
    fun hg hr => M.rel_mem_domain noLast htr hg hr
  have cons_ok : ∀ (x : S) (l : List S), M.stageLt μ x → (∀ y ∈ l, M.stageLt μ y) →
      ∀ y ∈ x :: l, M.stageLt μ y := fun x l hx hl => cons_mem_domain x l hx hl
  have hrel : ∀ (l : List S) (ig ia ib : Nat) (g a b : S), (∀ x ∈ l, M.stageLt μ x) →
      l[ig]? = some g → l[ia]? = some a → l[ib]? = some b →
      (SatR (M.stageLt μ) M.mem Eq (fRel ig ia ib) l ↔ M.Rel g a b) :=
    fun l ig ia ib g a b hl h1 h2 h3 => sat_fRel_stage noLast l ig ia ib g a b hl h1 h2 h3
  let ps : List S := [A, N.omega, N.numeral 0, N.numeral 1, N.numeral 2, N.numeral 3, N.numeral 4]
  have hps : ∀ x ∈ ps, M.stageLt μ x := by
    intro x hx
    simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hAμ
    · exact hω
    all_goals exact hN _
  -- the domain of a coded list
  have dom_iff : ∀ {u n : S} {v : List Nat}, M.stageLt μ u → M.stageLt μ n →
      N.IsValCode u (v.map N.numeral) →
      ((∀ k, M.stageLt μ k → (M.mem k n ↔ J (∃ x, M.stageLt μ x ∧ M.Rel u k x))) ↔
        n = N.numeral v.length) := by
    intro u n v hu hn hv
    constructor
    · intro h
      apply M.ext
      intro k
      rw [N.mem_numeral]
      constructor
      · intro hk
        jobtain ⟨x, _, hr⟩ := (h k (htr n k hn hk)).1 hk
        jobtain ⟨p, hp, hpair⟩ := hr
        jobtain ⟨i, y, hiy, hpiy⟩ := (hv p).1 hp
        obtain ⟨rfl, _⟩ := M.pair_inj noLast hpair hpiy
        exact ret ⟨i, by simpa using (List.getElem?_eq_some_iff.1 hiy).1, rfl⟩
      · intro hk'
        jobtain ⟨i, hi, rfl⟩ := hk'
        have hi' : i < (v.map N.numeral).length := by simpa using hi
        have hr := (N.rel_valCode noLast hv i _).2 (ret (List.getElem?_eq_getElem hi'))
        exact (h _ (hN i)).2 (ret ⟨_, (relD hu hr).2, hr⟩)
    · rintro rfl k _
      rw [N.mem_numeral]
      constructor
      · intro hk'
        jobtain ⟨i, hi, rfl⟩ := hk'
        have hi' : i < (v.map N.numeral).length := by simpa using hi
        have hr := (N.rel_valCode noLast hv i _).2 (ret (List.getElem?_eq_getElem hi'))
        exact ret ⟨_, (relD hu hr).2, hr⟩
      · intro hx
        jobtain ⟨x, _, hr⟩ := hx
        jobtain ⟨p, hp, hpair⟩ := hr
        jobtain ⟨i, y, hiy, hpiy⟩ := (hv p).1 hp
        obtain ⟨rfl, _⟩ := M.pair_inj noLast hpair hpiy
        exact ret ⟨i, by simpa using (List.getElem?_eq_some_iff.1 hiy).1, rfl⟩
  -- the matrix
  have matrix : ∀ m n t s h d c p, M.stageLt μ m → M.stageLt μ n → M.stageLt μ t → M.stageLt μ s →
      M.stageLt μ h → M.stageLt μ d → M.stageLt μ c → M.stageLt μ p →
      (SatR (M.stageLt μ) M.mem Eq (.and (Form.fPair 7 6 5) (.and (Form.rename renKc codeF)
        (.and (Form.rename renKd codeF) (.and (Form.rename renE encF) (.and (fRel 4 6 3)
          (.and (fRel 4 5 2) (.and (.all (.iff (.mem 0 2) (.ex (fRel 5 1 0))))
            (.and (.all (.iff (.mem 0 1) (.ex (fRel 4 1 0)))) (Form.rename renSl slexF)))))))))
        (m :: n :: t :: s :: h :: d :: c :: p :: ps) ↔
      M.IsPair p c d ∧ J (∃ φ, N.IsCode c φ) ∧ J (∃ ψ, N.IsCode d ψ) ∧ N.EncSemD (M.stageLt μ) A h ∧
        M.Rel h c s ∧ M.Rel h d t ∧
        (∀ k, M.stageLt μ k → (M.mem k n ↔ J (∃ x, M.stageLt μ x ∧ M.Rel s k x))) ∧
        (∀ k, M.stageLt μ k → (M.mem k m ↔ J (∃ x, M.stageLt μ x ∧ M.Rel t k x))) ∧
        M.SLexSem s t n m) := by
    intro m n t s h d c p hm hn ht hs hh hd hc hp
    have h15 := cons_ok m _ hm (cons_ok n _ hn (cons_ok t _ ht (cons_ok s _ hs (cons_ok h _ hh
      (cons_ok d _ hd (cons_ok c _ hc (cons_ok p _ hp hps)))))))
    have domS : ∀ k, M.stageLt μ k →
        (SatR (M.stageLt μ) M.mem Eq (.iff (.mem 0 2) (.ex (fRel 5 1 0)))
          (k :: m :: n :: t :: s :: h :: d :: c :: p :: ps) ↔
        (M.mem k n ↔ J (∃ x, M.stageLt μ x ∧ M.Rel s k x))) := by
      intro k hk
      rw [SatR_iff, SatR_mem_at rfl rfl, SatR_ex]
      refine iff_congr Iff.rfl (J_congr (exists_congr fun x => and_congr_right fun hx => ?_))
      exact hrel _ 5 1 0 s k x (cons_ok x _ hx (cons_ok k _ hk h15)) rfl rfl rfl
    have domT : ∀ k, M.stageLt μ k →
        (SatR (M.stageLt μ) M.mem Eq (.iff (.mem 0 1) (.ex (fRel 4 1 0)))
          (k :: m :: n :: t :: s :: h :: d :: c :: p :: ps) ↔
        (M.mem k m ↔ J (∃ x, M.stageLt μ x ∧ M.Rel t k x))) := by
      intro k hk
      rw [SatR_iff, SatR_mem_at rfl rfl, SatR_ex]
      refine iff_congr Iff.rfl (J_congr (exists_congr fun x => and_congr_right fun hx => ?_))
      exact hrel _ 4 1 0 t k x (cons_ok x _ hx (cons_ok k _ hk h15)) rfl rfl rfl
    have eC : SatR (M.stageLt μ) M.mem Eq (Form.rename renKc codeF)
        (m :: n :: t :: s :: h :: d :: c :: p :: ps) ↔ J (∃ φ, N.IsCode c φ) :=
      (SatR_rename_lt codeF 7 renKc [c, N.omega, N.numeral 0, N.numeral 1, N.numeral 2, N.numeral 3, N.numeral 4] _
        codeF_vlt (fun i hi => by
          match i, hi with
          | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl
          | 6, _ => rfl)).trans (N.sat_codeF_num noLast hμ hN (M.o.le_refl μ) hω hc)
    have eD : SatR (M.stageLt μ) M.mem Eq (Form.rename renKd codeF)
        (m :: n :: t :: s :: h :: d :: c :: p :: ps) ↔ J (∃ ψ, N.IsCode d ψ) :=
      (SatR_rename_lt codeF 7 renKd [d, N.omega, N.numeral 0, N.numeral 1, N.numeral 2, N.numeral 3, N.numeral 4] _
        codeF_vlt (fun i hi => by
          match i, hi with
          | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl
          | 6, _ => rfl)).trans (N.sat_codeF_num noLast hμ hN (M.o.le_refl μ) hω hd)
    have eE : SatR (M.stageLt μ) M.mem Eq (Form.rename renE encF)
        (m :: n :: t :: s :: h :: d :: c :: p :: ps) ↔ N.EncSemD (M.stageLt μ) A h :=
      (SatR_rename_lt encF 8 renE [h, A, N.omega, N.numeral 0, N.numeral 1, N.numeral 2, N.numeral 3, N.numeral 4] _
        encF_vlt (fun i hi => by
          match i, hi with
          | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl
          | 6, _ => rfl | 7, _ => rfl)).trans (N.sat_encF noLast h A (fun x hx => by
        rcases List.mem_cons.1 hx with rfl | hx
        · exact hh
        · exact hps x hx))
    have eS : SatR (M.stageLt μ) M.mem Eq (Form.rename renSl slexF)
        (m :: n :: t :: s :: h :: d :: c :: p :: ps) ↔ M.SLexSem s t n m :=
      (SatR_rename_lt slexF 4 renSl [s, t, n, m] _ slexF_vlt (fun i hi => by
          match i, hi with
          | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl)).trans
        (M.sat_slexF noLast s t n m (fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · exact hs
          · exact ht
          · exact hn
          · exact hm))
    rw [SatR_and, SatR_and, SatR_and, SatR_and, SatR_and, SatR_and, SatR_and, SatR_and,
      sat_fPair_stage noLast _ 7 6 5 p c d h15 rfl rfl rfl, eC, eD, eE,
      hrel _ 4 6 3 h c s h15 rfl rfl rfl, hrel _ 4 5 2 h d t h15 rfl rfl rfl, eS,
      SatR_all, SatR_all]
    exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
      (and_congr Iff.rfl (and_congr Iff.rfl (and_congr
        (forall_congr' fun k => imp_congr_right fun hk => domS k hk)
        (and_congr (forall_congr' fun k => imp_congr_right fun hk => domT k hk) Iff.rfl)))))))
  jobtain ⟨E, ⟨_, hE⟩, hEst⟩ := M.exists_defines μ codeOrdF ps hps
  refine ret ⟨E, fun p => ?_, hEst⟩
  rw [hE p]
  constructor
  · rintro ⟨hp, hsat⟩
    simp only [Sat, codeOrdF, SatR_ex] at hsat
    jobtain ⟨c, hc, hsat⟩ := hsat
    jobtain ⟨d, hd, hsat⟩ := hsat
    jobtain ⟨h, hh, hsat⟩ := hsat
    jobtain ⟨s, hs, hsat⟩ := hsat
    jobtain ⟨t, ht, hsat⟩ := hsat
    jobtain ⟨n, hn, hsat⟩ := hsat
    jobtain ⟨m, hm, hM⟩ := hsat
    rw [matrix m n t s h d c p hm hn ht hs hh hd hc hp] at hM
    obtain ⟨hpcd, hφ, hψ, he, hcs, hdt, hdomS, hdomT, hsl⟩ := hM
    jobtain ⟨φ, hφ⟩ := hφ
    jobtain ⟨ψ, hψ⟩ := hψ
    have he' := N.encSemD_encSem he
    have hvs := N.encSem_sound noLast hA he' φ c s hφ hcs
    have hvt := N.encSem_sound noLast hA he' ψ d t hψ hdt
    have hn' := (dom_iff hs hn hvs).1 hdomS
    have hm' := (dom_iff ht hm hvt).1 hdomT
    subst hn' hm'
    exact ret ⟨φ, ψ, c, d, hφ, hψ, hpcd, (N.formLt_iff noLast hA he' he' hφ hψ hcs hdt).2 hsl⟩
  · intro hex
    jobtain ⟨φ, ψ, c, d, hφ, hψ, hpcd, hlt⟩ := hex
    have hcD := hcμ φ c hφ
    have hdD := hcμ ψ d hψ
    jobtain ⟨q, hq, hqμ⟩ := M.lim_pair hμ hcD hdD
    have hp : M.stageLt μ p := M.pair_unique hq hpcd ▸ hqμ
    jobtain ⟨h₁, s, h₁μ, hsμ, he₁, hr₁, hv₁⟩ := N.encSemD_complete noLast hμ hom hA φ c hφ
    jobtain ⟨h₂, t, h₂μ, htμ, he₂, hr₂, hv₂⟩ := N.encSemD_complete noLast hμ hom hA ψ d hψ
    jobtain ⟨h, hh, hhμ⟩ := M.lim_union hμ h₁μ h₂μ
    have hR : ∀ x y, M.Rel h x y ↔ J (M.Rel h₁ x y ∨ M.Rel h₂ x y) := rel_union hh
    have he : N.EncSemD (M.stageLt μ) A h := N.encSemD_iff_at.2 fun x y hr => by
      jcases (hR x y).1 hr with hr | hr
      · exact N.encClausesIn_mono (fun a b hab => (hR a b).2 (ret (Or.inl hab)))
          (N.encSemD_iff_at.1 he₁ x y hr)
      · exact N.encClausesIn_mono (fun a b hab => (hR a b).2 (ret (Or.inr hab)))
          (N.encSemD_iff_at.1 he₂ x y hr)
    have hcs : M.Rel h c s := (hR c s).2 (ret (Or.inl hr₁))
    have hdt : M.Rel h d t := (hR d t).2 (ret (Or.inr hr₂))
    have he' := N.encSemD_encSem he
    refine ⟨hp, ?_⟩
    simp only [Sat, codeOrdF, SatR_ex]
    refine ret ⟨c, hcD, ret ⟨d, hdD, ret ⟨h, hhμ, ret ⟨s, hsμ, ret ⟨t, htμ, ret ⟨N.numeral φ.enc.length, hN _,
      ret ⟨N.numeral ψ.enc.length, hN _, ?_⟩⟩⟩⟩⟩⟩⟩
    rw [matrix _ _ _ _ _ _ _ _ (hN _) (hN _) htμ hsμ hhμ hdD hcD hp]
    exact ⟨hpcd, ret ⟨φ, hφ⟩, ret ⟨ψ, hψ⟩, he, hcs, hdt, (dom_iff hsμ (hN _) hv₁).2 rfl,
      (dom_iff htμ (hN _) hv₂).2 rfl, (N.formLt_iff noLast hA he' he' hφ hψ hcs hdt).1 hlt⟩

end Constructible.Univ.NatStages
