/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructive.Interpretation.LargeVariables
import Constructive.TypeTheory.ShapeConditions

/-!
# No bad variable occurs in a judgement of a bounded derivation

`noBad`: in a bounded derivation `Der Γ e₁ e₂ t` no bad variable of `Γ` (`Ctx.bad`,
`Constructive.Interpretation.LargeVariables`) occurs in `e₁`,
`e₂` or `t` at a place that the value reads (`Tm.hasBad`). The rule `var` cannot name a bad variable: the type of
the variable would be a type of a level `≤ 2`, so it is not a sort from `Sort 2` on, and by induction no bad
variable occurs in it. The other rules pass the property on; `zeta` needs that an occurrence survives an
instantiation (`hasBad_subst` is an equation).

Consequences for the rules `instDF` and `substDF`: a substituent for a good variable has the shape `small`
(`inst_small`, `subst_small`), and its type is not a sort from `Sort 2` on (`subst_get_ne_big`).

The statements are about the syntax only.
-/

set_option autoImplicit false

namespace Constructive

open TypeTheory TypeTheory.Shape

/-! ## Occurrences under renaming and substitution -/

theorem liftB_liftR {n m : Nat} (r : Fin n → Fin m) (b : Fin m → Bool) :
    (fun i => liftB b (Tm.liftR r i)) = liftB (fun i => b (r i)) :=
  funext (fcases (α := fun i => liftB b (Tm.liftR r i) = liftB (fun i => b (r i)) i) rfl fun _ => rfl)

theorem hasBad_ren {n : Nat} (e : Tm n) : ∀ {m : Nat} (r : Fin n → Fin m) (b : Fin m → Bool),
    (e.ren r).hasBad b = e.hasBad (fun i => b (r i)) := by
  induction e with
  | _ => intro m r b; simp only [Tm.ren, Tm.hasBad, liftB_liftR, *]

@[simp] theorem hasBad_wk {n : Nat} (e : Tm n) (b : Fin n → Bool) : e.wk.hasBad (liftB b) = e.hasBad b :=
  hasBad_ren e Fin.succ (liftB b)

theorem liftB_liftS {n m : Nat} (σ : Fin n → Tm m) (b : Fin m → Bool) :
    (fun i => (Tm.liftS σ i).hasBad (liftB b)) = liftB (fun i => (σ i).hasBad b) :=
  funext (fcases (α := fun i => (Tm.liftS σ i).hasBad (liftB b) = liftB (fun i => (σ i).hasBad b) i) rfl
    fun i => hasBad_wk (σ i) b)

/-- **A marked variable occurs in `e[σ]` exactly when a variable occurs in `e` whose substituent contains a
marked variable.** -/
theorem hasBad_subst {n : Nat} (e : Tm n) : ∀ {m : Nat} (σ : Fin n → Tm m) (b : Fin m → Bool),
    (e.subst σ).hasBad b = e.hasBad (fun i => (σ i).hasBad b) := by
  induction e with
  | _ => intro m σ b; simp only [Tm.subst, Tm.hasBad, liftB_liftS, *]

theorem or_mono {a a' b b' : Bool} (h₁ : a = true → a' = true) (h₂ : b = true → b' = true)
    (h : (a || b) = true) : (a' || b') = true := by
  cases a with
  | true => rw [h₁ rfl]; rfl
  | false =>
    have hb : b = true := h
    rw [h₂ hb]
    exact Bool.or_true _

theorem liftB_mono {n : Nat} {c c' : Fin n → Bool} (hc : ∀ i, c i = true → c' i = true) :
    ∀ i, liftB c i = true → liftB c' i = true :=
  fcases (α := fun i => liftB c i = true → liftB c' i = true) (fun h => h) hc

/-- More marks, more occurrences. -/
theorem hasBad_mono {n : Nat} (e : Tm n) : ∀ {c c' : Fin n → Bool}, (∀ i, c i = true → c' i = true) →
    e.hasBad c = true → e.hasBad c' = true := by
  induction e with
  | var i => intro c c' hc h; exact hc i h
  | sort l => intro c c' hc h; exact h
  | pi l₁ l₂ A B ihA ihB => intro c c' hc h; exact or_mono (ihA hc) (ihB (liftB_mono hc)) h
  | lam l₁ l₂ A B b ihA _ ihb => intro c c' hc h; exact or_mono (ihA hc) (ihb (liftB_mono hc)) h
  | app l₁ l₂ A B f a _ _ ihf iha => intro c c' hc h; exact or_mono (ihf hc) (iha hc) h
  | nat => intro c c' hc h; exact h
  | zero => intro c c' hc h; exact h
  | succ e ih => intro c c' hc h; exact ih hc h
  | natRec l C z s e _ ihz ihs ihe =>
    intro c c' hc h
    exact or_mono (or_mono (ihz hc) (ihs (liftB_mono (liftB_mono hc)))) (ihe hc) h
  | letE A v b _ ihv ihb => intro c c' hc h; exact or_mono (ihv hc) (ihb (liftB_mono hc)) h
  | eq l A a b _ iha ihb => intro c c' hc h; exact or_mono (iha hc) (ihb hc) h
  | refl l A a => intro c c' hc h; exact h
  | eqRec l₁ l A a C x b p _ _ _ ihx _ _ => intro c c' hc h; exact ihx hc h
  | sig l₁ l₂ A B ihA ihB => intro c c' hc h; exact or_mono (ihA hc) (ihB (liftB_mono hc)) h
  | pair l₁ l₂ A B a b _ _ iha ihb => intro c c' hc h; exact or_mono (iha hc) (ihb hc) h
  | fst l₁ l₂ A B p _ _ ihp => intro c c' hc h; exact ihp hc h
  | snd l₁ l₂ A B p _ _ ihp => intro c c' hc h; exact ihp hc h
  | quot l A q ihA ihq => intro c c' hc h; exact or_mono (ihA hc) (ihq hc) h
  | quotMk l A q a ihA ihq iha => intro c c' hc h; exact or_mono (or_mono (ihA hc) (ihq hc)) (iha hc) h
  | quotSound l A q a b p => intro c c' hc h; exact h
  | quotLift l l₂ A q B f h e _ _ _ ihf _ ihe => intro c c' hc h'; exact or_mono (ihf hc) (ihe hc) h'
  | quotInd l A q β h e => intro c c' hc h'; exact h'
  | sum l A B ihA ihB => intro c c' hc h; exact or_mono (ihA hc) (ihB hc) h
  | inl l A B a _ _ iha => intro c c' hc h; exact iha hc h
  | inr l A B b _ _ ihb => intro c c' hc h; exact ihb hc h
  | sumRec l l' A B C c₁ c₂ e ihA ihB _ ih₁ ih₂ ihe =>
    intro c c' hc h
    exact or_mono (or_mono (or_mono (or_mono (ihA hc) (ihB hc)) (ih₁ (liftB_mono hc))) (ih₂ (liftB_mono hc)))
      (ihe hc) h
  | unit l => intro c c' hc h; exact h
  | star l => intro c c' hc h; exact h

/-- Fewer marks, fewer occurrences. -/
theorem hasBad_anti {n : Nat} (e : Tm n) {c c' : Fin n → Bool} (hc : ∀ i, c' i = false → c i = false)
    (h : e.hasBad c' = false) : e.hasBad c = false := by
  cases hx : e.hasBad c with
  | false => rfl
  | true =>
    have hm : e.hasBad c' = true := hasBad_mono e (fun i hi => by
      cases hi' : c' i with
      | true => rfl
      | false => rw [hc i hi'] at hi; cases hi) hx
    rw [h] at hm
    cases hm

/-- No marked variable occurs in `e[σ]` when none occurs in `e` and in the substituents of the unmarked
variables. -/
theorem hasBad_subst_false {n m : Nat} {e : Tm n} {σ : Fin n → Tm m} {c : Fin n → Bool} {b : Fin m → Bool}
    (hσ : ∀ i, c i = false → (σ i).hasBad b = false) (h : e.hasBad c = false) :
    (e.subst σ).hasBad b = false := by
  rw [hasBad_subst]
  exact hasBad_anti e hσ h

/-- A marked variable occurs in `e[σ]` when one occurs in `e` and the substituent of every marked variable contains
a marked variable. -/
theorem hasBad_subst_true {n m : Nat} {e : Tm n} {σ : Fin n → Tm m} {c : Fin n → Bool} {b : Fin m → Bool}
    (hσ : ∀ i, c i = true → (σ i).hasBad b = true) (h : e.hasBad c = true) : (e.subst σ).hasBad b = true := by
  rw [hasBad_subst]
  exact hasBad_mono e hσ h

theorem hasBad_inst {n : Nat} {x : Tm (n + 1)} {a : Tm n} {b : Fin n → Bool} (ha : a.hasBad b = false)
    (hx : x.hasBad (liftB b) = false) : (x.inst a).hasBad b = false :=
  hasBad_subst_false (c := liftB b)
    (fcases (α := fun j => liftB b j = false → (fcases (α := fun _ => Tm n) a Tm.var j).hasBad b = false)
      (fun _ => ha) (fun _ h => h)) hx

theorem hasBad_inst2 {n : Nat} {x : Tm (n + 2)} {a a' : Tm n} {b : Fin n → Bool} (ha : a.hasBad b = false)
    (ha' : a'.hasBad b = false) (hx : x.hasBad (liftB (liftB b)) = false) : (x.inst2 a a').hasBad b = false :=
  hasBad_subst_false (c := liftB (liftB b))
    (fcases (α := fun j => liftB (liftB b) j = false →
        (fcases (α := fun _ => Tm n) a' (fcases (α := fun _ => Tm n) a Tm.var) j).hasBad b = false)
      (fun _ => ha')
      (fcases (α := fun j => liftB b j = false → (fcases (α := fun _ => Tm n) a Tm.var j).hasBad b = false)
        (fun _ => ha) (fun _ h => h))) hx

/-- Instantiation in a context whose innermost variable may be bad. -/
theorem hasBad_inst' {n : Nat} {Γ : Ctx n} {A a : Tm n} {x : Tm (n + 1)} (ha : a.hasBad Γ.bad = false)
    (hx : x.hasBad (Γ.snoc A).bad = false) : (x.inst a).hasBad Γ.bad = false :=
  hasBad_subst_false (c := (Γ.snoc A).bad)
    (fcases (α := fun j => (Γ.snoc A).bad j = false →
        (fcases (α := fun _ => Tm n) a Tm.var j).hasBad Γ.bad = false)
      (fun _ => ha) (fun _ h => h)) hx

/-- If the instance `x.inst a` contains no marked variable, neither does `x`, with the bound variable unmarked. -/
theorem hasBad_of_inst {n : Nat} {x : Tm (n + 1)} {a : Tm n} {b : Fin n → Bool}
    (h : (x.inst a).hasBad b = false) : x.hasBad (liftB b) = false := by
  cases hx : x.hasBad (liftB b) with
  | false => rfl
  | true =>
    have ht : (x.inst a).hasBad b = true := hasBad_subst_true (c := liftB b)
      (fcases (α := fun j => liftB b j = true → (fcases (α := fun _ => Tm n) a Tm.var j).hasBad b = true)
        (fun h => nomatch h) (fun _ h => h)) hx
    rw [h] at ht
    cases ht

/-! ## Sorts from `Sort 2` on, and the bad variables of a context -/

theorem big_ren {n m : Nat} (e : Tm n) (r : Fin n → Fin m) : (e.ren r).big = e.big := by
  cases e <;> rfl

theorem big_false {n : Nat} {A : Tm n} (h : ∀ k, A ≠ .sort (k + 2)) : A.big = false := by
  cases A with
  | sort l =>
    cases l with
    | zero => rfl
    | succ l =>
      cases l with
      | zero => rfl
      | succ l => exact absurd rfl (h l)
  | _ => rfl

theorem ne_sort_of_big {n : Nat} {A : Tm n} (h : A.big = false) : ∀ k, A ≠ .sort (k + 2) := fun k e => by
  rw [e] at h
  have h' : decide (2 ≤ k + 2) = false := h
  rw [decide_eq_true (Nat.le_add_left 2 k)] at h'
  cases h'

/-- **A variable is bad exactly when its type is a sort from `Sort 2` on or contains a bad variable.** -/
theorem bad_eq {n : Nat} (Γ : Ctx n) :
    ∀ i, Γ.bad i = ((Γ.get i).big || (Γ.get i).hasBad Γ.bad) := by
  induction Γ with
  | nil => exact fun i => i.elim0
  | snoc Γ A ih =>
    refine fcases (α := fun i => (Γ.snoc A).bad i =
      (((Γ.snoc A).get i).big || ((Γ.snoc A).get i).hasBad (Γ.snoc A).bad)) ?_ fun j => ?_
    · show (A.big || A.hasBad Γ.bad) = (A.wk.big || A.wk.hasBad (Γ.snoc A).bad)
      rw [big_ren, hasBad_ren]
      rfl
    · show Γ.bad j = ((Γ.get j).wk.big || (Γ.get j).wk.hasBad (Γ.snoc A).bad)
      rw [big_ren, hasBad_ren]
      exact ih j

theorem bor_false {a b : Bool} (h : (a || b) = false) : a = false ∧ b = false := by
  cases a with
  | true => cases h
  | false => exact ⟨rfl, h⟩

theorem get_not_big {n : Nat} {Γ : Ctx n} {i : Fin n} (h : Γ.bad i = false) : ∀ k, Γ.get i ≠ .sort (k + 2) := by
  rw [bad_eq] at h
  exact ne_sort_of_big (bor_false h).1

theorem get_good {n : Nat} {Γ : Ctx n} {i : Fin n} (h : Γ.bad i = false) : (Γ.get i).hasBad Γ.bad = false := by
  rw [bad_eq] at h
  exact (bor_false h).2

theorem le2_of_bd {l : Nat} (h : l + 2 < 5) : l ≤ 2 := Nat.le_of_lt_succ (Nat.lt_of_add_lt_add_right h)

/-- In a context extended by a type of a level `≤ 2` without bad variables, the marking of the bad variables is the
lifted one. -/
theorem snoc_bad {n : Nat} {Γ : Ctx n} {A A' : Tm n} {l : Nat} (d : Der Γ A A' (.sort l)) (hd : d.Bounded 5)
    (hl : l + 2 < 5)
    (ih : A.hasBad Γ.bad = false ∧ A'.hasBad Γ.bad = false ∧ (Tm.sort l : Tm n).hasBad Γ.bad = false) :
    (Γ.snoc A).bad = liftB Γ.bad ∧ (Γ.snoc A').bad = liftB Γ.bad := by
  have h := ty_ne_sort d hd (le2_of_bd hl)
  refine ⟨Ctx.bad_snoc_good ?_, Ctx.bad_snoc_good ?_⟩
  · rw [big_false h.1, ih.1]; rfl
  · rw [big_false h.2, ih.2.1]; rfl

/-- The same for a term `A` that is not a sort from `Sort 2` on and contains no bad variable. -/
theorem bad_of {n : Nat} {Γ : Ctx n} {A : Tm n} {x y t : Tm (n + 1)} (_d : Der (Γ.snoc A) x y t)
    (h : A.big = false) (h' : A.hasBad Γ.bad = false) : (Γ.snoc A).bad = liftB Γ.bad :=
  Ctx.bad_snoc_good (by rw [h, h']; rfl)

/-! ## The occurrence lemma -/

/-- **No bad variable occurs in a judgement of a bounded derivation.** -/
theorem noBad : ∀ {n : Nat} {Γ : Ctx n} {e₁ e₂ t : Tm n} (d : Der Γ e₁ e₂ t), d.Bounded 5 →
    e₁.hasBad Γ.bad = false ∧ e₂.hasBad Γ.bad = false ∧ t.hasBad Γ.bad = false := by
  intro n Γ e₁ e₂ t d
  induction d with
  | @var n Γ i l d ih =>
    intro hd
    have id := ih hd.2
    have hb : Γ.bad i = false := by
      rw [bad_eq, big_false (ty_ne_sort d hd.2 (le2_of_bd hd.1)).1, id.1]
      rfl
    exact ⟨hb, hb, id.1⟩
  | symm d ih => intro hd; exact ⟨(ih hd).2.1, (ih hd).1, (ih hd).2.2⟩
  | trans d₁ d₂ ih₁ ih₂ => intro hd; exact ⟨(ih₁ hd.1).1, (ih₂ hd.2).2.1, (ih₁ hd.1).2.2⟩
  | sortDF l => intro _; exact ⟨rfl, rfl, rfl⟩
  | piDF l₁ l₂ dA dB₁ dB₂ ihA ihB₁ ihB₂ =>
    intro hd
    obtain ⟨h1, h2, hA, hB₁, hB₂⟩ := hd
    have iA := ihA hA
    have g := snoc_bad dA hA h1 iA
    have iB₁ := ihB₁ hB₁
    rw [g.1] at iB₁
    simp [Tm.hasBad, *]
  | lamDF l₁ l₂ dA dB₁ dB₂ db₁ db₂ ihA ihB₁ ihB₂ ihb₁ ihb₂ =>
    intro hd
    obtain ⟨h1, h2, hA, hB₁, hB₂, hb₁, hb₂⟩ := hd
    have iA := ihA hA
    have g := snoc_bad dA hA h1 iA
    have iB₁ := ihB₁ hB₁
    rw [g.1] at iB₁
    have ib₁ := ihb₁ hb₁
    rw [g.1] at ib₁
    simp [Tm.hasBad, *]
  | appDF l₁ l₂ dA dB df da ihA ihB ihf iha =>
    intro hd
    obtain ⟨h1, h2, hA, hB, hf, ha⟩ := hd
    have iA := ihA hA
    have g := snoc_bad dA hA h1 iA
    have iB := ihB hB
    rw [g.1] at iB
    have jf := ihf hf
    have ia := iha ha
    have := hasBad_inst ia.1 iB.1
    simp [Tm.hasBad, *]
  | defeqDF l dt d iht ih => intro hd; exact ⟨(ih hd.2.2).1, (ih hd.2.2).2.1, (iht hd.2.1).2.1⟩
  | beta l₁ l₂ dA dB db da ihA ihB ihb iha =>
    intro hd
    obtain ⟨h1, h2, hA, hB, hb, ha⟩ := hd
    have iA := ihA hA
    have g := snoc_bad dA hA h1 iA
    have iB := ihB hB
    rw [g.1] at iB
    have ib := ihb hb
    rw [g.1] at ib
    have ia := iha ha
    have := hasBad_inst ia.1 iB.1
    have := hasBad_inst ia.1 ib.1
    simp [Tm.hasBad, *]
  | eta l₁ l₂ dA dB df ihA ihB ihf =>
    intro hd
    obtain ⟨h1, h2, hA, hB, hf⟩ := hd
    have iA := ihA hA
    have jf := ihf hf
    have jt := jf.2.2
    simp only [Tm.hasBad] at jt
    have iB := (bor_false jt).2
    simp [Tm.hasBad, *]
  | proofIrrel dp d₁ d₂ ihp ih₁ ih₂ =>
    intro hd
    exact ⟨(ih₁ hd.2.2.1).1, (ih₂ hd.2.2.2).1, (ih₁ hd.2.2.1).2.2⟩
  | zeta l₁ l₂ dA dv dr db ihA ihv ihr ihb =>
    intro hd
    obtain ⟨h1, h2, hA, hv, hr, hb⟩ := hd
    have iv := ihv hv
    have ir := ihr hr
    have ib := ihb hb
    have hbody := hasBad_of_inst ib.1
    simp [Tm.hasBad, *]
  | eqDF l dA da db ihA iha ihb =>
    intro hd
    obtain ⟨h1, hA, ha, hb⟩ := hd
    have ia := iha ha
    have ib := ihb hb
    simp [Tm.hasBad, *]
  | reflDF l dA da ihA iha =>
    intro hd
    obtain ⟨h1, hA, ha⟩ := hd
    have ia := iha ha
    simp [Tm.hasBad, *]
  | eqRecDF l₁ l dA da dC dr db dp ihA iha ihC ihr ihb ihp =>
    intro hd
    obtain ⟨h1, h2, hA, ha, hC, hr, hb, hp⟩ := hd
    have iA := ihA hA
    have ia := iha ha
    have g1 := (snoc_bad dA hA h1 iA).1
    have g2 := bad_of dC rfl (by rw [g1]; simp [Tm.hasBad, ia.1])
    have iC := ihC hC
    rw [g2, g1] at iC
    have ir := ihr hr
    have ib := ihb hb
    have ip := ihp hp
    have := hasBad_inst2 ib.1 ip.1 iC.1
    simp [Tm.hasBad, *]
  | eqIota l₁ l dA da dC dr ihA iha ihC ihr =>
    intro hd
    obtain ⟨h1, h2, hA, ha, hC, hr⟩ := hd
    have ir := ihr hr
    exact ⟨ir.1, ir.1, ir.2.2⟩
  | sigDF l₁ l₂ dA dB₁ dB₂ ihA ihB₁ ihB₂ =>
    intro hd
    obtain ⟨h1, h2, _, hA, hB₁, hB₂⟩ := hd
    have iA := ihA hA
    have g := snoc_bad dA hA h1 iA
    have iB₁ := ihB₁ hB₁
    rw [g.1] at iB₁
    simp [Tm.hasBad, *]
  | pairDF l₁ l₂ dA dB da db ihA ihB iha ihb =>
    intro hd
    obtain ⟨h1, h2, _, hA, hB, ha, hb⟩ := hd
    have iA := ihA hA
    have g := snoc_bad dA hA h1 iA
    have iB := ihB hB
    rw [g.1] at iB
    have ia := iha ha
    have ib := ihb hb
    simp [Tm.hasBad, *]
  | fstDF l₁ l₂ dA dB dp ihA ihB ihp =>
    intro hd
    obtain ⟨h1, h2, _, hA, hB, hp⟩ := hd
    exact ⟨(ihp hp).1, (ihp hp).2.1, (ihA hA).1⟩
  | sndDF l₁ l₂ dA dB dp ihA ihB ihp =>
    intro hd
    obtain ⟨h1, h2, _, hA, hB, hp⟩ := hd
    have iA := ihA hA
    have g := snoc_bad dA hA h1 iA
    have iB := ihB hB
    rw [g.1] at iB
    exact ⟨(ihp hp).1, (ihp hp).2.1, hasBad_inst (ihp hp).1 iB.1⟩
  | fstBeta l₁ l₂ dA dB da db ihA ihB iha ihb =>
    intro hd
    obtain ⟨h1, h2, _, hA, hB, ha, hb⟩ := hd
    have iA := ihA hA
    have ia := iha ha
    have ib := ihb hb
    simp [Tm.hasBad, *]
  | sndBeta l₁ l₂ dA dB da db ihA ihB iha ihb =>
    intro hd
    obtain ⟨h1, h2, _, hA, hB, ha, hb⟩ := hd
    have ia := iha ha
    have ib := ihb hb
    simp [Tm.hasBad, *]
  | sigEta l₁ l₂ dA dB dp ihA ihB ihp =>
    intro hd
    obtain ⟨h1, h2, _, hA, hB, hp⟩ := hd
    have ip := ihp hp
    have jt := ip.2.2
    simp only [Tm.hasBad] at jt
    have iB := (bor_false jt).2
    simp [Tm.hasBad, *]
  | quotDF l dA dr ihA ihr =>
    intro hd
    obtain ⟨h1, _, hA, hr⟩ := hd
    have iA := ihA hA
    have ir := ihr hr
    simp [Tm.hasBad, *]
  | quotMkDF l dA dr da ihA ihr iha =>
    intro hd
    obtain ⟨h1, _, hA, hr, ha⟩ := hd
    have iA := ihA hA
    have ir := ihr hr
    have ia := iha ha
    simp [Tm.hasBad, *]
  | quotSoundDF l dA dr da db dp ihA ihr iha ihb ihp =>
    intro hd
    obtain ⟨h1, _, hA, hr, ha, hb, hp⟩ := hd
    have iA := ihA hA
    have ir := ihr hr
    have ia := iha ha
    have ib := ihb hb
    simp [Tm.hasBad, *]
  | quotLiftDF l l₂ dA dr dB df dh dq ihA ihr ihB ihf ihh ihq =>
    intro hd
    obtain ⟨h1, _, h2, hA, hr, hB, hf, hh, hq⟩ := hd
    have iB := ihB hB
    have jf := ihf hf
    have iq := ihq hq
    simp [Tm.hasBad, *]
  | quotIndDF l dA dr dβ dh dq ihA ihr ihβ ihh ihq =>
    intro hd
    obtain ⟨h1, _, hA, hr, hβ, hh, hq⟩ := hd
    have iA := ihA hA
    have ir := ihr hr
    have g := bad_of dβ rfl (by simp [Tm.hasBad, iA.1, ir.1])
    have iβ := ihβ hβ
    rw [g] at iβ
    have iq := ihq hq
    have := hasBad_inst iq.1 iβ.1
    simp [Tm.hasBad, *]
  | quotLiftIota l l₂ dA dr dB df dh da ihA ihr ihB ihf ihh iha =>
    intro hd
    obtain ⟨h1, _, h2, hA, hr, hB, hf, hh, ha⟩ := hd
    have iA := ihA hA
    have ir := ihr hr
    have iB := ihB hB
    have jf := ihf hf
    have ia := iha ha
    simp [Tm.hasBad, *]
  | natDF => intro _; exact ⟨rfl, rfl, rfl⟩
  | zeroDF => intro _; exact ⟨rfl, rfl, rfl⟩
  | succDF d ih => intro hd; exact ⟨(ih hd.2).1, (ih hd.2).2.1, rfl⟩
  | recDF l dC dz ds de ihC ihz ihs ihe =>
    intro hd
    obtain ⟨_, hl, hC, hz, hs, he⟩ := hd
    have g1 := bad_of dC rfl rfl
    have iC0 := ihC hC
    have g2 := (snoc_bad dC hC hl iC0).1
    have iC := iC0
    rw [g1] at iC
    have js := ihs hs
    rw [g2, g1] at js
    have iz := ihz hz
    have ie := ihe he
    have := hasBad_inst ie.1 iC.1
    simp [Tm.hasBad, *]
  | iotaZero l dC dz ds ihC ihz ihs =>
    intro hd
    obtain ⟨_, hl, hC, hz, hs⟩ := hd
    have g1 := bad_of dC rfl rfl
    have iC0 := ihC hC
    have g2 := (snoc_bad dC hC hl iC0).1
    have js := ihs hs
    rw [g2, g1] at js
    have iz := ihz hz
    simp [Tm.hasBad, *]
  | @iotaSucc n Γ l C z e s dC dz ds de ihC ihz ihs ihe =>
    intro hd
    obtain ⟨_, hl, hC, hz, hs, he⟩ := hd
    have g1 := bad_of dC rfl rfl
    have iC0 := ihC hC
    have g2 := (snoc_bad dC hC hl iC0).1
    have iC := iC0
    rw [g1] at iC
    have js := ihs hs
    rw [g2, g1] at js
    have iz := ihz hz
    have ie := ihe he
    have hr : (Tm.natRec l C z s e).hasBad Γ.bad = false := by simp [Tm.hasBad, *]
    have := hasBad_inst2 ie.1 hr js.1
    have := hasBad_inst (a := .succ e) ie.1 iC.1
    simp [Tm.hasBad, *]
  | sumDF l dA dB ihA ihB =>
    intro hd
    obtain ⟨_, hl, hA, hB⟩ := hd
    have iA := ihA hA
    have iB := ihB hB
    simp [Tm.hasBad, *]
  | inlDF l dA dB da ihA ihB iha =>
    intro hd
    obtain ⟨_, hl, hA, hB, ha⟩ := hd
    have iA := ihA hA
    have iB := ihB hB
    have ia := iha ha
    simp [Tm.hasBad, *]
  | inrDF l dA dB db ihA ihB ihb =>
    intro hd
    obtain ⟨_, hl, hA, hB, hb⟩ := hd
    have iA := ihA hA
    have iB := ihB hB
    have ib := ihb hb
    simp [Tm.hasBad, *]
  | sumRecDF l l' dA dB dC dc₁ dc₂ de ihA ihB ihC ih₁ ih₂ ihe =>
    intro hd
    obtain ⟨_, hl, hl', hA, hB, hC, h₁, h₂, he⟩ := hd
    have iA := ihA hA
    have iB := ihB hB
    have gA := (snoc_bad dA hA hl iA).1
    have gB := (snoc_bad dB hB hl iB).1
    have gS := bad_of dC rfl (by simp [Tm.hasBad, iA.1, iB.1])
    have iC := ihC hC
    rw [gS] at iC
    have i₁ := ih₁ h₁
    rw [gA] at i₁
    have i₂ := ih₂ h₂
    rw [gB] at i₂
    have ie := ihe he
    have := hasBad_inst ie.1 iC.1
    simp [Tm.hasBad, *]
  | @iotaInl n Γ l l' A B a C c₁ c₂ dA dB dC dc₁ dc₂ da ihA ihB ihC ih₁ ih₂ iha =>
    intro hd
    obtain ⟨_, hl, hl', hA, hB, hC, h₁, h₂, ha⟩ := hd
    have iA := ihA hA
    have iB := ihB hB
    have gA := (snoc_bad dA hA hl iA).1
    have gB := (snoc_bad dB hB hl iB).1
    have gS := bad_of dC rfl (by simp [Tm.hasBad, iA.1, iB.1])
    have iC := ihC hC
    rw [gS] at iC
    have i₁ := ih₁ h₁
    rw [gA] at i₁
    have i₂ := ih₂ h₂
    rw [gB] at i₂
    have ia := iha ha
    have := hasBad_inst (a := .inl l A B a) ia.1 iC.1
    have := hasBad_inst ia.1 i₁.1
    simp [Tm.hasBad, *]
  | @iotaInr n Γ l l' A B b C c₁ c₂ dA dB dC dc₁ dc₂ db ihA ihB ihC ih₁ ih₂ ihb =>
    intro hd
    obtain ⟨_, hl, hl', hA, hB, hC, h₁, h₂, hb⟩ := hd
    have iA := ihA hA
    have iB := ihB hB
    have gA := (snoc_bad dA hA hl iA).1
    have gB := (snoc_bad dB hB hl iB).1
    have gS := bad_of dC rfl (by simp [Tm.hasBad, iA.1, iB.1])
    have iC := ihC hC
    rw [gS] at iC
    have i₁ := ih₁ h₁
    rw [gA] at i₁
    have i₂ := ih₂ h₂
    rw [gB] at i₂
    have ib := ihb hb
    have := hasBad_inst (a := .inr l A B b) ib.1 iC.1
    have := hasBad_inst ib.1 i₂.1
    simp [Tm.hasBad, *]
  | unitDF l => intro _; exact ⟨rfl, rfl, rfl⟩
  | starDF l => intro _; exact ⟨rfl, rfl, rfl⟩
  | unitEta l d ih => intro hd; exact ⟨(ih hd.2.2).1, rfl, rfl⟩
  | appAnn l₁ l₂ dA dB d ihA ihB ih =>
    intro hd
    obtain ⟨h1, h2, hA, hB, hd⟩ := hd
    exact ih hd
  | lamAnn l₁ l₂ dA dB d ihA ihB ih =>
    intro hd
    obtain ⟨h1, h2, hA, hB, hd⟩ := hd
    have i := ih hd
    have iA := ihA hA
    simp only [Tm.hasBad] at i ⊢
    exact ⟨i.1, by rw [iA.2.1]; exact (bor_false i.2.1).2, i.2.2⟩
  | sumRecAnn l l' dA dB d ihA ihB ih =>
    intro hd
    obtain ⟨h1, h2, hA, hB, hd⟩ := hd
    have i := ih hd
    have iA := ihA hA
    have iB := ihB hB
    simp [Tm.hasBad] at i ⊢
    simp [*]
  | annCoh hx hy hs dx dy ihx ihy => intro hd; exact ⟨(ihx hd.1).1, (ihy hd.2).1, (ihx hd.1).2.2⟩
  | annCohSig hx hy hs dx dy ihx ihy => intro hd; exact ⟨(ihx hd.1).1, (ihy hd.2).1, (ihx hd.1).2.2⟩
  | annCohQ hx hy hs dx dy ihx ihy => intro hd; exact ⟨(ihx hd.1).1, (ihy hd.2).1, (ihx hd.1).2.2⟩
  | wkDF l dA d ihA ih =>
    intro hd
    obtain ⟨hl, hA, hd⟩ := hd
    have g := (snoc_bad dA hA hl (ihA hA)).1
    have i := ih hd
    rw [g]
    exact ⟨(hasBad_wk _ _).trans i.1, (hasBad_wk _ _).trans i.2.1, (hasBad_wk _ _).trans i.2.2⟩
  | instDF da d iha ih =>
    intro hd
    have ia := iha hd.1
    have i := ih hd.2
    exact ⟨hasBad_inst' ia.1 i.1, hasBad_inst' ia.1 i.2.1, hasBad_inst' ia.1 i.2.2⟩
  | ctxConv l dA d ihA ih =>
    intro hd
    obtain ⟨hl, hA, hd⟩ := hd
    have g := snoc_bad dA hA hl (ihA hA)
    have i := ih hd
    rw [g.1] at i
    rw [g.2]
    exact i
  | @substDF n m Γ Δ σ x y t dσ d ihσ ih =>
    intro hd
    have i := ih hd.2
    have hσ : ∀ j, Γ.bad j = false → (σ j).hasBad Δ.bad = false := fun j _ => (ihσ j (hd.1 j)).1
    exact ⟨hasBad_subst_false hσ i.1, hasBad_subst_false hσ i.2.1, hasBad_subst_false hσ i.2.2⟩

/-! ## Consequences -/

section

variable {n : Nat} {Γ : Ctx n}

/-- **A variable whose type is a type of a level `≤ 2` is good.** -/
theorem ty_good {A A' : Tm n} {l : Nat} (d : Der Γ A A' (.sort l)) (hd : d.Bounded 5) (hl : l ≤ 2) :
    (A.big || A.hasBad Γ.bad) = false ∧ (A'.big || A'.hasBad Γ.bad) = false := by
  have h := ty_ne_sort d hd hl
  have i := noBad d hd
  refine ⟨?_, ?_⟩
  · rw [big_false h.1, i.1]; rfl
  · rw [big_false h.2, i.2.1]; rfl

/-- The type of a good variable under a typed substitution is not a sort from `Sort 2` on. -/
theorem subst_get_ne_big {m : Nat} {Δ : Ctx m} {σ : Fin n → Tm m}
    (dσ : ∀ i, Der Δ (σ i) (σ i) ((Γ.get i).subst σ)) (hσ : ∀ i, (dσ i).Bounded 5) {i : Fin n}
    (h : Γ.bad i = false) : ∀ k, (Γ.get i).subst σ ≠ .sort (k + 2) := by
  intro k e
  rcases subst_eq_sort e with e' | ⟨j, ej, es⟩
  · exact get_not_big h k e'
  · have hj : Γ.bad j = false := by
      have hg := get_good h
      rw [ej] at hg
      exact hg
    cases k with
    | zero =>
      have e3 : (Γ.get j).subst σ = .sort 3 := (sort2_type (dσ j) (hσ j)).1 es
      rcases subst_eq_sort e3 with e'' | ⟨j', _, es'⟩
      · exact get_not_big hj 1 e''
      · exact (subj_ne_sort (dσ j') (hσ j') 3 (Nat.le_refl 3)).1 es'
    | succ k => exact (subj_ne_sort (dσ j) (hσ j) (k + 3) (Nat.le_add_left 3 k)).1 es

/-- A term that instantiates a good variable has the shape `small`, and its type is not a sort from `Sort 2`
on. -/
theorem inst_small {A a : Tm n} (da : Der Γ a a A) (hd : da.Bounded 5)
    (h : (A.big || A.hasBad Γ.bad) = false) : sh a = .small ∧ ∀ k, A ≠ .sort (k + 2) :=
  ⟨(elt_small_of_ne da hd (ne_sort_of_big (bor_false h).1 0)).1, ne_sort_of_big (bor_false h).1⟩

/-- A substituent of a good variable has the shape `small`. -/
theorem subst_small {m : Nat} {Δ : Ctx m} {σ : Fin n → Tm m}
    (dσ : ∀ i, Der Δ (σ i) (σ i) ((Γ.get i).subst σ)) (hσ : ∀ i, (dσ i).Bounded 5) {i : Fin n}
    (h : Γ.bad i = false) : sh (σ i) = .small :=
  (elt_small_of_ne (dσ i) (hσ i) (subst_get_ne_big dσ hσ h 0)).1

end

end Constructive
