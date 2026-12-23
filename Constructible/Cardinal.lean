/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.Coding.Codes

/-!
# Cofinality, regular ordinals and cardinals

The statements are relative to `[Truth]` and over a universe `M : Univ V S`; the classical ones are
recovered at `Univ.classic em o`.

Pairs are `Δ₀`-definable (`Form.fPair`, `sat_fPair`), so sets of pairs defined over a stage are
sets of the universe (`zf_repl`, `reflects_delta0`). Facts:

1. `exists_id_surj`: the identity of a set is a surjection, so every ordinal `ρ` has a cofinal map
   from `ρ` itself (`exists_cofinal_self`: `cf(ρ) ≤ ρ`);
2. `isCard_of_isRegular` (`Constructible.Function`): a regular ordinal is a cardinal;
3. `exists_surj_of_inj`: an injection `g : ρ → P` with `ρ` nonempty gives a surjection `P → ρ`
   (so `ρ ≤ 2^μ` gives a surjection from `𝒫(μ)` onto `ρ`).

Counterpart: Kunen, *Set Theory*, I.10; Devlin, *Constructibility*, I.6; Paulson, Isabelle/ZF
`Cardinal.thy` (`inj_imp_surj`) and `Relative.thy` (`pair` and `Pair` absolute).
-/

set_option linter.concreteInstances false

universe u

/-! ## Bounded quantifiers and the formulas of pairs -/

namespace Constructible.Hierarchy

namespace Form

/-- `∃ x ∈ v_j, φ`. -/
def bex (j : Nat) (φ : Form) : Form := .ex (.and (.mem 0 (j + 1)) φ)

/-- `∀ x ∈ v_j, φ`. -/
def ball (j : Nat) (φ : Form) : Form := .neg (bex j (.neg φ))

/-- `v_iu = {v_ix}`. -/
def fSingle (iu ix : Nat) : Form := .and (.mem ix iu) (ball iu (.eq 0 (ix + 1)))

/-- `v_iu = {v_ix, v_iy}`. -/
def fDouble (iu ix iy : Nat) : Form :=
  .and (.mem ix iu) (.and (.mem iy iu) (ball iu (.or (.eq 0 (ix + 1)) (.eq 0 (iy + 1)))))

/-- `v_ip = (v_ix, v_iy)`. -/
def fPair (ip ix iy : Nat) : Form :=
  .and (ball ip (.or (fSingle 0 (ix + 1)) (fDouble 0 (ix + 1) (iy + 1))))
    (.and (bex ip (fSingle 0 (ix + 1))) (bex ip (fDouble 0 (ix + 1) (iy + 1))))

theorem delta0_bex {j : Nat} {φ : Form} (h : Delta0 φ) : Delta0 (bex j φ) := .bex j h
theorem delta0_ball {j : Nat} {φ : Form} (h : Delta0 φ) : Delta0 (ball j φ) := .neg (.bex j (.neg h))
theorem delta0_or {φ ψ : Form} (h : Delta0 φ) (h' : Delta0 ψ) : Delta0 (.or φ ψ) :=
  .neg (.and (.neg h) (.neg h'))
theorem delta0_fSingle (iu ix : Nat) : Delta0 (fSingle iu ix) := .and (.mem _ _) (delta0_ball (.eq _ _))
theorem delta0_fDouble (iu ix iy : Nat) : Delta0 (fDouble iu ix iy) :=
  .and (.mem _ _) (.and (.mem _ _) (delta0_ball (delta0_or (.eq _ _) (.eq _ _))))
theorem delta0_fPair (ip ix iy : Nat) : Delta0 (fPair ip ix iy) :=
  .and (delta0_ball (delta0_or (delta0_fSingle _ _) (delta0_fDouble _ _ _)))
    (.and (delta0_bex (delta0_fSingle _ _)) (delta0_bex (delta0_fDouble _ _ _)))

/-- Renaming preserves `Δ₀`. -/
theorem delta0_rename {φ : Form} (h : Delta0 φ) : ∀ f : Nat → Nat, Delta0 (rename f φ) := by
  induction h with
  | mem i j => intro f; exact .mem _ _
  | eq i j => intro f; exact .eq _ _
  | neg _ ih => intro f; exact .neg (ih f)
  | and _ _ ih₁ ih₂ => intro f; exact .and (ih₁ f) (ih₂ f)
  | bex j _ ih => intro f; exact .bex (f j) (ih (up f))

end Form

namespace L

/-- `0 ↦ 0`, `1 ↦ 1`, `2 ↦ 1`, `i + 3 ↦ i + 2`: the formula `fPair 0 1 2` read as
`v₀ = (v₁, v₁)`. -/
def diagRen : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | i + 3 => i + 2

/-- `(v_ia, v_ib) ∈ v_ig`. -/
def fRel (ig ia ib : Nat) : Form := Form.bex ig (Form.fPair 0 (ia + 1) (ib + 1))

theorem delta0_fRel (ig ia ib : Nat) : Form.Delta0 (fRel ig ia ib) :=
  Form.delta0_bex (Form.delta0_fPair _ _ _)

/-- The graph of the left inverse: over `y :: P :: ρ :: g :: e`, `y = (s, α)` with `s ∈ P`,
`α ∈ ρ`, and `(α, s) ∈ g`, or `s` not in the range of `g` and `α = e`. -/
def fInv : Form :=
  Form.bex 1 (Form.bex 3 (.and (Form.fPair 2 1 0)
    (.or (fRel 5 0 1) (.and (.neg (Form.bex 4 (fRel 6 0 2))) (.eq 0 6)))))

theorem delta0_fInv : Form.Delta0 fInv :=
  Form.delta0_bex (Form.delta0_bex (.and (Form.delta0_fPair _ _ _)
    (Form.delta0_or (delta0_fRel _ _ _) (.and (.neg (Form.delta0_bex (delta0_fRel _ _ _)))
      (.eq _ _)))))

end L

end Constructible.Hierarchy

namespace Constructible.Rel

open Hierarchy (Form)
open Truth

variable [Truth] {α : Type u} {m : α → α → Prop} [∀ x y, Closed (m x y)]

theorem SatR_bex {D : α → Prop} {j : Nat} {φ : Form} {v : List α} {y : α} (hj : v[j]? = some y) :
    SatR D m Eq (Form.bex j φ) v ↔ J (∃ x, D x ∧ m x y ∧ SatR D m Eq φ (x :: v)) :=
  J_congr (exists_congr fun _ => and_congr Iff.rfl
    (and_congr (SatR_mem_at rfl (by simpa using hj)) Iff.rfl))

theorem SatR_ball {D : α → Prop} {j : Nat} {φ : Form} {v : List α} {y : α} (hj : v[j]? = some y) :
    SatR D m Eq (Form.ball j φ) v ↔ ∀ x, D x → m x y → SatR D m Eq φ (x :: v) := by
  simp only [Form.ball, SatR_neg, SatR_bex hj]
  constructor
  · intro h x hx hxy
    jcases Truth.em (SatR D m Eq φ (x :: v)) with h1 | h1
    · exact h1
    · exact absurd' (h (ret ⟨x, hx, hxy, h1⟩))
  · intro h k
    jobtain ⟨x, hx, hxy, h1⟩ := k
    exact h1 (h x hx hxy)

variable [∀ x y : α, Closed (x = y)]

theorem SatR_fSingle {D : α → Prop} {iu ix : Nat} {v : List α} {u x : α} (hu : v[iu]? = some u)
    (hx : v[ix]? = some x) :
    SatR D m Eq (Form.fSingle iu ix) v ↔ m x u ∧ ∀ t, D t → m t u → t = x := by
  simp only [Form.fSingle, SatR_and, SatR_mem_at hx hu, SatR_ball hu]
  refine and_congr Iff.rfl (forall_congr' fun t => imp_congr Iff.rfl (imp_congr Iff.rfl ?_))
  exact SatR_eq_at rfl (by simpa using hx)

theorem SatR_fDouble {D : α → Prop} {iu ix iy : Nat} {v : List α} {u x y : α}
    (hu : v[iu]? = some u) (hx : v[ix]? = some x) (hy : v[iy]? = some y) :
    SatR D m Eq (Form.fDouble iu ix iy) v ↔
      m x u ∧ m y u ∧ ∀ t, D t → m t u → J (t = x ∨ t = y) := by
  simp only [Form.fDouble, SatR_and, SatR_mem_at hx hu, SatR_mem_at hy hu, SatR_ball hu]
  refine and_congr Iff.rfl (and_congr Iff.rfl
    (forall_congr' fun t => imp_congr Iff.rfl (imp_congr Iff.rfl ?_)))
  rw [SatR_or, SatR_eq_at rfl (by simpa using hx), SatR_eq_at rfl (by simpa using hy)]

end Constructible.Rel

namespace Constructible.Univ

open Hierarchy (Form)
open Hierarchy.L (diagRen fRel delta0_fRel fInv delta0_fInv)
open Truth Constructible.Rel

variable [Truth] {V S : Type u} (M : Univ V S)

theorem sat_fSingle {iu ix : Nat} {v : List S} {u x : S} (hu : v[iu]? = some u)
    (hx : v[ix]? = some x) : M.SatU (Form.fSingle iu ix) v ↔ M.IsSingle u x := by
  have := M.eqS_closed
  rw [SatU, SatR_fSingle hu hx]
  constructor
  · rintro ⟨h1, h2⟩ t
    exact ⟨fun ht => h2 t trivial ht, fun ht => ht ▸ h1⟩
  · intro h
    exact ⟨(h x).2 rfl, fun t _ ht => (h t).1 ht⟩

theorem sat_fDouble {iu ix iy : Nat} {v : List S} {u x y : S} (hu : v[iu]? = some u)
    (hx : v[ix]? = some x) (hy : v[iy]? = some y) :
    M.SatU (Form.fDouble iu ix iy) v ↔ M.IsDouble u x y := by
  have := M.eqS_closed
  rw [SatU, SatR_fDouble hu hx hy]
  constructor
  · rintro ⟨h1, h2, h3⟩ t
    refine ⟨fun ht => h3 t trivial ht, fun h => ?_⟩
    jcases h with rfl | rfl
    · exact h1
    · exact h2
  · intro h
    exact ⟨(h x).2 (ret (Or.inl rfl)), (h y).2 (ret (Or.inr rfl)), fun t _ ht => (h t).1 ht⟩

/-! ## Pairs at stages -/

theorem exists_single_at {v : V} {x : S} (hx : M.stageLt v x) :
    J (∃ z, M.IsSingle z x ∧ ∀ w, M.o.lt v w → M.stageLt w z) := by
  have := M.eqS_closed
  refine map (fun ⟨z, hz, hzw⟩ => ⟨z, fun t => (hz.2 t).trans ?_, hzw⟩)
    (M.exists_defines v (.eq 0 1) [x] (by simpa using hx))
  exact (and_congr Iff.rfl (SatR_eq01 _ _ _)).trans ⟨fun h => h.2, fun h => ⟨h ▸ hx, h⟩⟩

theorem exists_double_at {v : V} {x y : S} (hx : M.stageLt v x) (hy : M.stageLt v y) :
    J (∃ z, M.IsDouble z x y ∧ ∀ w, M.o.lt v w → M.stageLt w z) := by
  have := M.eqS_closed
  jobtain ⟨z, hz, hzw⟩ := M.exists_defines v (.or (.eq 0 1) (.eq 0 2)) [x, y]
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact hx
      · exact hy)
  refine ret ⟨z, fun t => (hz.2 t).trans ?_, hzw⟩
  rw [Sat, SatR_or, SatR_eq01, SatR_eq_at (b := y) rfl rfl]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  jcases h with rfl | rfl
  · exact hx
  · exact hy

/-- For `v < v₁`, two sets of `L_v` have a pair, and it lies in every stage above `v₁`. -/
theorem exists_pair_at {v v₁ : V} (hv : M.o.lt v v₁) {x y : S} (hx : M.stageLt v x)
    (hy : M.stageLt v y) : J (∃ p, M.IsPair p x y ∧ ∀ w, M.o.lt v₁ w → M.stageLt w p) := by
  jobtain ⟨s, hs, hsw⟩ := M.exists_single_at hx
  jobtain ⟨d, hd, hdw⟩ := M.exists_double_at hx hy
  jobtain ⟨p, hp, hpw⟩ := M.exists_double_at (hsw v₁ hv) (hdw v₁ hv)
  refine ret ⟨p, fun z => (hp z).trans (J_congr ⟨?_, ?_⟩), hpw⟩
  · rintro (rfl | rfl)
    · exact Or.inl hs
    · exact Or.inr hd
  · rintro (h | h)
    · exact Or.inl (M.single_unique h hs)
    · exact Or.inr (M.double_unique h hd)

/-- `g` is an injection from `x` to `y`. -/
def Inj (g x y : S) : Prop := M.IsFun g x y ∧ ∀ a a' b, M.Rel g a b → M.Rel g a' b → a = a'

instance (g x y : S) : Closed (M.Inj g x y) :=
  have := M.eqS_closed
  inferInstanceAs (Closed (_ ∧ ∀ a a' b, M.Rel g a b → M.Rel g a' b → a = a'))

variable (noLast : ∀ v, J (∃ w, M.o.lt v w))

include noLast

/-- **The formula of pairs**: `fPair ip ix iy` holds iff `v_ip = (v_ix, v_iy)`. -/
theorem sat_fPair {ip ix iy : Nat} {v : List S} {p x y : S} (hp : v[ip]? = some p)
    (hx : v[ix]? = some x) (hy : v[iy]? = some y) :
    M.SatU (Form.fPair ip ix iy) v ↔ M.IsPair p x y := by
  have hx' : ∀ t : S, (t :: v)[ix + 1]? = some x := fun t => by simpa using hx
  have hy' : ∀ t : S, (t :: v)[iy + 1]? = some y := fun t => by simpa using hy
  have e1 : ∀ t, SatR (fun _ => True) M.mem Eq (Form.fSingle 0 (ix + 1)) (t :: v) ↔ M.IsSingle t x :=
    fun t => M.sat_fSingle (iu := 0) rfl (hx' t)
  have e2 : ∀ t, SatR (fun _ => True) M.mem Eq (Form.fDouble 0 (ix + 1) (iy + 1)) (t :: v) ↔
      M.IsDouble t x y := fun t => M.sat_fDouble (iu := 0) rfl (hx' t) (hy' t)
  simp only [SatU, Form.fPair, SatR_and, SatR_ball hp, SatR_bex hp, SatR_or, e1, e2, true_implies, true_and]
  jobtain ⟨s, hs⟩ := M.exists_single noLast x
  jobtain ⟨d, hd⟩ := M.zf_pair noLast x y
  constructor
  · rintro ⟨h1, h2, h3⟩ z
    refine ⟨fun hz => h1 z hz, fun h => ?_⟩
    jcases h with hz | hz
    · jobtain ⟨s', hs'p, hs'⟩ := h2
      rw [M.single_unique hz hs']; exact hs'p
    · jobtain ⟨d', hd'p, hd'⟩ := h3
      rw [M.double_unique hz hd']; exact hd'p
  · intro h
    exact ⟨fun z hz => (h z).1 hz, ret ⟨s, (h s).2 (ret (Or.inl hs)), hs⟩,
      ret ⟨d, (h d).2 (ret (Or.inr hd)), hd⟩⟩

/-! ## The identity map: `cf(ρ) ≤ ρ` -/

/-- **The identity of a set is a surjection.** -/
theorem exists_id_surj (x : S) : J (∃ f, M.Surj f x x ∧ ∀ a, M.mem a x → M.Rel f a a) := by
  have := M.eqS_closed
  jobtain ⟨v, hx⟩ := M.exists_stage noLast x
  jobtain ⟨v₁, hv₁⟩ := noLast v
  jobtain ⟨w, hw⟩ := noLast v₁
  have hxw : M.stageLt w x := M.stageLt_mono (M.o.le_of_lt (M.o.trans hv₁ hw)) hx
  -- `φ[y, z] := y = (z, z)`, valuation `y :: z :: []`
  have hφ : ∀ y z : S, M.SatU (Form.rename diagRen (Form.fPair 0 1 2)) [y, z] ↔ M.IsPair y z z := by
    intro y z
    rw [SatU, SatR_rename (Form.fPair 0 1 2) diagRen [y, z, z] [y, z] (fun i => by
      match i with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | _ + 3 => rfl)]
    exact M.sat_fPair noLast rfl rfl rfl
  have hR : M.Reflects (Form.rename diagRen (Form.fPair 0 1 2)) w :=
    M.reflects_delta0 (Form.delta0_rename (Form.delta0_fPair 0 1 2) _) w
  jobtain ⟨f, hf⟩ := M.zf_repl w (Form.rename diagRen (Form.fPair 0 1 2)) [] (fun _ h => by cases h)
    x hxw
  have hval : ∀ y z, M.stageLt w y → M.mem z x → ∀ t ∈ [y, z], M.stageLt w t := by
    intro y z hy hz t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact hy
    · exact M.trans_stage hxw hz
  have key : ∀ y, M.mem y f ↔ J (∃ z, M.mem z x ∧ M.IsPair y z z) := by
    intro y
    rw [hf y]
    constructor
    · rintro ⟨hy, h⟩
      exact map (fun ⟨z, hz, h⟩ => ⟨z, hz, (hφ y z).1 ((hR [y, z] (hval y z hy hz)).1 h)⟩) h
    · intro h
      jobtain ⟨z, hz, hp⟩ := h
      -- the pair `(z, z)` lies in `L_w`
      jobtain ⟨p, hp', hpw⟩ := M.exists_pair_at hv₁ (M.trans_stage hx hz) (M.trans_stage hx hz)
      have hyp : y = p := M.pair_unique hp hp'
      have hy : M.stageLt w y := hyp ▸ hpw w hw
      exact ⟨hy, ret ⟨z, hz, (hR [y, z] (hval y z hy hz)).2 ((hφ y z).2 hp)⟩⟩
  have hrel : ∀ a b, M.Rel f a b ↔ M.mem a x ∧ a = b := by
    intro a b
    constructor
    · intro h
      jobtain ⟨p, hp, hpab⟩ := h
      jobtain ⟨z, hz, hpz⟩ := (key p).1 hp
      obtain ⟨rfl, rfl⟩ := M.pair_inj noLast hpz hpab
      exact ⟨hz, rfl⟩
    · rintro ⟨ha, rfl⟩
      exact map (fun ⟨p, hp⟩ => ⟨p, (key p).2 (ret ⟨a, ha, hp⟩), hp⟩) (M.exists_pair noLast a a)
  refine ret ⟨f, ⟨⟨?_, ?_, ?_⟩, ?_⟩, fun a ha => (hrel a a).2 ⟨ha, rfl⟩⟩
  · exact fun p hp => map (fun ⟨z, hz, hpz⟩ => ⟨z, z, hpz, hz, hz⟩) ((key p).1 hp)
  · exact fun a ha => ret ⟨a, (hrel a a).2 ⟨ha, rfl⟩⟩
  · intro a b b' h h'
    rw [← ((hrel a b).1 h).2, ← ((hrel a b').1 h').2]
  · exact fun b hb => ret ⟨b, hb, (hrel b b).2 ⟨hb, rfl⟩⟩

/-- **`cf(ρ) ≤ ρ`**: every set has a cofinal map from itself. -/
theorem exists_cofinal_self (ρ : S) : J (∃ f, M.Cofinal f ρ ρ) :=
  map (fun ⟨f, hf, _⟩ => ⟨f, cofinal_of_surj hf⟩) (M.exists_id_surj noLast ρ)

/-! ## From an injection to a surjection -/

theorem sat_fRel {ig ia ib : Nat} {v : List S} {g a b : S} (hg : v[ig]? = some g)
    (ha : v[ia]? = some a) (hb : v[ib]? = some b) : M.SatU (fRel ig ia ib) v ↔ M.Rel g a b := by
  refine (SatR_bex hg).trans (J_congr (exists_congr fun p => ?_))
  have e := M.sat_fPair noLast (ip := 0) (ix := ia + 1) (iy := ib + 1) (v := p :: v) (p := p) rfl
    (by simpa using ha) (by simpa using hb)
  exact ⟨fun h => ⟨h.2.1, e.1 h.2.2⟩, fun h => ⟨trivial, h.1, e.2 h.2⟩⟩

theorem sat_fInv (y P ρ g e : S) :
    M.SatU fInv [y, P, ρ, g, e] ↔
      J (∃ s, M.mem s P ∧ J (∃ α, M.mem α ρ ∧ M.IsPair y s α ∧
        J (M.Rel g α s ∨ (J (∃ β, M.mem β ρ ∧ M.Rel g β s) → J False) ∧ α = e))) := by
  have := M.eqS_closed
  have true_and_iff : ∀ p : Prop, (True ∧ p) ↔ p := fun p => ⟨And.right, fun h => ⟨trivial, h⟩⟩
  refine (SatR_bex (y := P) rfl).trans (J_congr (exists_congr fun s => ?_))
  refine (true_and_iff _).trans (and_congr Iff.rfl ?_)
  refine (SatR_bex (y := ρ) rfl).trans (J_congr (exists_congr fun α => ?_))
  refine (true_and_iff _).trans (and_congr Iff.rfl ?_)
  refine and_congr (M.sat_fPair noLast (p := y) (x := s) (y := α) rfl rfl rfl) ?_
  refine (SatR_or _ _ _).trans (J_congr (or_congr (M.sat_fRel noLast (g := g) (a := α) (b := s) rfl rfl rfl)
    (and_congr (imp_congr ?_ Iff.rfl) (SatR_eq_at (a := α) (b := e) rfl rfl))))
  refine (SatR_bex (y := ρ) rfl).trans (J_congr (exists_congr fun β => ?_))
  exact (true_and_iff _).trans (and_congr Iff.rfl (M.sat_fRel noLast (g := g) (a := β) (b := s) rfl rfl rfl))

/-- **An injection `g : ρ → P` with `ρ` nonempty gives a surjection `P → ρ`.** -/
theorem exists_surj_of_inj {ρ P g e : S} (hg : M.Inj g ρ P) (he : M.mem e ρ) :
    J (∃ h, M.Surj h P ρ) := by
  have := M.eqS_closed
  -- a stage containing the parameters, and two stages above it
  jobtain ⟨a, ha⟩ := M.exists_stage2 noLast P ρ
  jobtain ⟨b, hb⟩ := M.exists_stage2 noLast g e
  jobtain ⟨v, hac, hbc, _⟩ := M.o.exists_max a b
  have hP := M.stageLt_mono hac ha.1
  have hρ := M.stageLt_mono hac ha.2
  have hgv := M.stageLt_mono hbc hb.1
  have hev := M.stageLt_mono hbc hb.2
  jobtain ⟨v₁, hv₁⟩ := noLast v
  jobtain ⟨w, hw⟩ := noLast v₁
  have up : ∀ {x : S}, M.stageLt v x → M.stageLt w x :=
    fun h => M.stageLt_mono (M.o.le_of_lt (M.o.trans hv₁ hw)) h
  have hpar : ∀ q ∈ [P, ρ, g, e], M.stageLt w q := by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact up hP
    · exact up hρ
    · exact up hgv
    · exact up hev
  jobtain ⟨h, hh, _⟩ := M.exists_defines w fInv [P, ρ, g, e] hpar
  have hR := M.reflects_delta0 delta0_fInv w
  have key : ∀ y, M.mem y h ↔ J (∃ s, M.mem s P ∧ J (∃ α, M.mem α ρ ∧ M.IsPair y s α ∧
      J (M.Rel g α s ∨ (J (∃ β, M.mem β ρ ∧ M.Rel g β s) → J False) ∧ α = e))) := by
    intro y
    rw [hh.2 y]
    have hval : M.stageLt w y → ∀ q ∈ [y, P, ρ, g, e], M.stageLt w q := by
      intro hy q hq
      cases hq with
      | head => exact hy
      | tail _ hq => exact hpar q hq
    constructor
    · rintro ⟨hy, hs⟩
      exact (M.sat_fInv noLast y P ρ g e).1 ((hR _ (hval hy)).1 hs)
    · intro hs
      have hy : M.stageLt w y := by
        jobtain ⟨s, hsP, hs⟩ := hs
        jobtain ⟨α, hαρ, hp, _⟩ := hs
        jobtain ⟨p, hp', hpw⟩ := M.exists_pair_at hv₁ (M.trans_stage hP hsP) (M.trans_stage hρ hαρ)
        exact (M.pair_unique hp hp') ▸ hpw w hw
      exact ⟨hy, (hR _ (hval hy)).2 ((M.sat_fInv noLast y P ρ g e).2 hs)⟩
  have hrel : ∀ s α, M.Rel h s α ↔ M.mem s P ∧ M.mem α ρ ∧
      J (M.Rel g α s ∨ (J (∃ β, M.mem β ρ ∧ M.Rel g β s) → J False) ∧ α = e) := by
    intro s α
    constructor
    · intro k
      jobtain ⟨p, hp, hpsα⟩ := k
      jobtain ⟨s', hs', k⟩ := (key p).1 hp
      jobtain ⟨α', hα', hp', hc⟩ := k
      obtain ⟨rfl, rfl⟩ := M.pair_inj noLast hp' hpsα
      exact ⟨hs', hα', hc⟩
    · rintro ⟨hs, hα, hc⟩
      exact map (fun ⟨p, hp⟩ => ⟨p, (key p).2 (ret ⟨s, hs, ret ⟨α, hα, hp, hc⟩⟩), hp⟩) (M.exists_pair noLast s α)
  -- the second component of a pair in `g` lies in `P`
  have hgP : ∀ α s, M.Rel g α s → M.mem s P := by
    intro α s k
    jobtain ⟨p, hp, hpαs⟩ := k
    jobtain ⟨a, b, hpab, _, hb⟩ := hg.1.1 p hp
    obtain ⟨_, rfl⟩ := M.pair_inj noLast hpab hpαs
    exact hb
  refine ret ⟨h, ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩
  · intro p hp
    jobtain ⟨s, hs, k⟩ := (key p).1 hp
    jobtain ⟨α, hα, hpsα, _⟩ := k
    exact ret ⟨s, α, hpsα, hs, hα⟩
  · intro s hs
    jcases Truth.em (∃ β, M.mem β ρ ∧ M.Rel g β s) with ⟨β, hβ, hgβ⟩ | hn
    · exact ret ⟨β, (hrel s β).2 ⟨hs, hβ, ret (Or.inl hgβ)⟩⟩
    · exact ret ⟨e, (hrel s e).2 ⟨hs, he, ret (Or.inr ⟨fun k => bind k hn, rfl⟩)⟩⟩
  · intro s α α' h1 h2
    obtain ⟨_, hα, c1⟩ := (hrel s α).1 h1
    obtain ⟨_, hα', c2⟩ := (hrel s α').1 h2
    jcases c1 with c1 | ⟨n1, e1⟩
    · jcases c2 with c2 | ⟨n2, e2⟩
      · exact hg.2 α α' s c1 c2
      · exact absurd' (n2 (ret ⟨α, hα, c1⟩))
    · jcases c2 with c2 | ⟨n2, e2⟩
      · exact absurd' (n1 (ret ⟨α', hα', c2⟩))
      · exact e1.trans e2.symm
  · intro α hα
    jobtain ⟨s, hs⟩ := hg.1.2.1 α hα
    exact ret ⟨s, hgP α s hs, (hrel s α).2 ⟨hgP α s hs, hα, ret (Or.inl hs)⟩⟩

end Constructible.Univ

/-! ## The classical universe -/

namespace Constructible.Hierarchy

section Sat

variable {α : Type u} {m : α → α → Prop} (em : ∀ p : Prop, p ∨ ¬ p)

theorem SatR_bex {D : α → Prop} {j : Nat} {φ : Form} {v : List α} {y : α} (hj : v[j]? = some y) :
    SatR D m Eq (Form.bex j φ) v ↔ ∃ x, D x ∧ m x y ∧ SatR D m Eq φ (x :: v) := by
  simp only [Form.bex, SatR_ex, SatR_and]
  refine exists_congr fun x => and_congr Iff.rfl (and_congr ?_ Iff.rfl)
  exact SatR_mem_at rfl (by simpa using hj)

include em

theorem SatR_ball {D : α → Prop} {j : Nat} {φ : Form} {v : List α} {y : α} (hj : v[j]? = some y) :
    SatR D m Eq (Form.ball j φ) v ↔ ∀ x, D x → m x y → SatR D m Eq φ (x :: v) := by
  recover em => Rel.SatR_ball (m := m) (D := D) (φ := φ) hj

theorem SatR_fSingle {D : α → Prop} {iu ix : Nat} {v : List α} {u x : α} (hu : v[iu]? = some u)
    (hx : v[ix]? = some x) :
    SatR D m Eq (Form.fSingle iu ix) v ↔ m x u ∧ ∀ t, D t → m t u → t = x := by
  recover em => Rel.SatR_fSingle (m := m) (D := D) hu hx

theorem SatR_fDouble {D : α → Prop} {iu ix iy : Nat} {v : List α} {u x y : α}
    (hu : v[iu]? = some u) (hx : v[ix]? = some x) (hy : v[iy]? = some y) :
    SatR D m Eq (Form.fDouble iu ix iy) v ↔
      m x u ∧ m y u ∧ ∀ t, D t → m t u → t = x ∨ t = y := by
  recover em => Rel.SatR_fDouble (m := m) (D := D) hu hx hy

end Sat

variable {W : Type u} (o : WO W)

namespace L

/-- `g` is an injection from `x` to `y`. -/
def Inj (g x y : L o) : Prop := IsFun o g x y ∧ ∀ a a' b, Rel o g a b → Rel o g a' b → a = a'

theorem exists_single_at {v : W} {x : L o} (hx : stageLt o v x) :
    ∃ z, IsSingle o z x ∧ ∀ w, o.lt v w → stageLt o w z := by
  obtain ⟨z, hz, hzw⟩ := exists_defines o v (.eq 0 1) [x] (by simpa using hx)
  refine ⟨z, fun t => (hz.2 t).trans ?_, hzw⟩
  rw [SatR_eq01]
  exact ⟨fun h => h.2, fun h => ⟨h ▸ hx, h⟩⟩

variable (em : ∀ p : Prop, p ∨ ¬ p)

include em

theorem sat_fSingle {iu ix : Nat} {v : List (L o)} {u x : L o} (hu : v[iu]? = some u)
    (hx : v[ix]? = some x) :
    SatR (fun _ => True) (mem o) Eq (Form.fSingle iu ix) v ↔ IsSingle o u x := by
  recover em => (Univ.classic em o).sat_fSingle hu hx

theorem sat_fDouble {iu ix iy : Nat} {v : List (L o)} {u x y : L o} (hu : v[iu]? = some u)
    (hx : v[ix]? = some x) (hy : v[iy]? = some y) :
    SatR (fun _ => True) (mem o) Eq (Form.fDouble iu ix iy) v ↔ IsDouble o u x y := by
  recover em => (Univ.classic em o).sat_fDouble hu hx hy

theorem exists_double_at {v : W} {x y : L o} (hx : stageLt o v x) (hy : stageLt o v y) :
    ∃ z, IsDouble o z x y ∧ ∀ w, o.lt v w → stageLt o w z := by
  recover em => (Univ.classic em o).exists_double_at (v := v) (x := x) (y := y) hx hy

/-- For `v < v₁`, two sets of `L_v` have a pair, and it lies in every stage above `v₁`. -/
theorem exists_pair_at {v v₁ : W} (hv : o.lt v v₁) {x y : L o} (hx : stageLt o v x)
    (hy : stageLt o v y) : ∃ p, IsPair o p x y ∧ ∀ w, o.lt v₁ w → stageLt o w p := by
  recover em => (Univ.classic em o).exists_pair_at (v := v) (v₁ := v₁) hv (x := x) (y := y) hx hy

variable (noLast : ∀ v : W, ∃ w, o.lt v w)

include noLast

/-- **The formula of pairs**: `fPair ip ix iy` holds in `L W` iff `v_ip = (v_ix, v_iy)`. -/
theorem sat_fPair {ip ix iy : Nat} {v : List (L o)} {p x y : L o} (hp : v[ip]? = some p)
    (hx : v[ix]? = some x) (hy : v[iy]? = some y) :
    SatR (fun _ => True) (mem o) Eq (Form.fPair ip ix iy) v ↔ IsPair o p x y := by
  recover em => (Univ.classic em o).sat_fPair noLast hp hx hy

/-- **The identity of a set is a surjection.** -/
theorem exists_id_surj (x : L o) : ∃ f, Surj o f x x ∧ ∀ a, mem o a x → Rel o f a a := by
  recover em => (Univ.classic em o).exists_id_surj noLast x

/-- **`cf(ρ) ≤ ρ`**: every set has a cofinal map from itself. -/
theorem exists_cofinal_self (ρ : L o) : ∃ f, Cofinal o f ρ ρ := by
  recover em => (Univ.classic em o).exists_cofinal_self noLast ρ

theorem sat_fRel {ig ia ib : Nat} {v : List (L o)} {g a b : L o} (hg : v[ig]? = some g)
    (ha : v[ia]? = some a) (hb : v[ib]? = some b) :
    SatR (fun _ => True) (mem o) Eq (fRel ig ia ib) v ↔ Rel o g a b := by
  recover em => (Univ.classic em o).sat_fRel noLast hg ha hb

/-- **An injection `g : ρ → P` with `ρ` nonempty gives a surjection `P → ρ`.** -/
theorem exists_surj_of_inj {ρ P g e : L o} (hg : Inj o g ρ P) (he : mem o e ρ) :
    ∃ h, Surj o h P ρ := by
  recover em => (Univ.classic em o).exists_surj_of_inj noLast (ρ := ρ) (P := P) (g := g) (e := e) (by recover hg) he

end L

end Constructible.Hierarchy
