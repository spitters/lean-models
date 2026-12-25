/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.FullSoundness

/-!
# Consistency and the natural numbers, from soundness in a full model

For a full model `M : FullModelCore Goal K n`, a stage `p` and a valid valuation of the context (for the empty context:
the empty valuation, `emptyValuation`, `valid_nil`):

* `numerals_sound`: if `Γ ⊢ numeral k ≡ numeral k' : ℕ` is derivable within `n`, then `(k = k' → Goal) → Goal`;
* `eq_numerals_sound`: the same from a term of `numeral k = numeral k'`;
* `consistency`: a term of `0 = 1` gives `Goal`; no universe is asked (`n` may be `0`);
* `consistency_false`: a term of `∀ P : Sort 0, P` gives `Goal` (the type denotes a code only when `0 < n`, which the
  derivation of the type gives).

For `Goal := False` these are the consistency of the theory and the injectivity of numerals up to definitional
equality, from the existence of a full model with a stage.
-/

set_option autoImplicit false

namespace SheafModel

namespace Full

universe v w

open TypeTheory Sheaf

variable {Goal : Prop} {K : BasePreorder.{v}} {n : Nat} {M : FullModelCore.{v, w} Goal K n}

/-- The valuation of the empty context. -/
def emptyValuation (p : K.P) : Valuation M.C p 0 := fun i => i.elim0

theorem valid_nil (p : K.P) (ρ : Valuation M.C p 0) : Valid M Ctx.nil p ρ := fun i => i.elim0

/-- **A numeral denotes the number**, at every stage of every full model. -/
theorem denotes_numeral {m : Nat} {p : K.P} (ρ : Valuation M.C p m) (k : Nat) : ∀ {ℓ : Nat} {T : (M.C.S p).U ℓ}
    {x : (M.C.S p).El T}, Denotes M (numeral k) p ρ ℓ T x →
    ValueRel M.C ⟨1, M.nat.natC p, M.nat.num p k⟩ ⟨ℓ, T, x⟩ := by
  induction k with
  | zero =>
    intro ℓ T x h
    exact valueRel_trans (valueRel_iff.mpr (Related.of_eqv (M.nat.num_zero p)))
      (denotes_functional (valuationRel_refl ρ) (denotes_zero p ρ) h)
  | succ k ih =>
    intro ℓ T x h
    have h' : Denotes M (.succ (numeral k)) p ρ ℓ T x := h
    cases h' with
    | inl h' =>
      obtain ⟨c, ⟨x₀, hx, rfl⟩, r⟩ := h'
      have r₀ : Related (M.C.S p) (M.nat.num p k) x₀ := valueRel_iff.mp (ih hx)
      have r₁ : Related (M.C.S p) ((M.nat.succ p).f (K.refl p) (atR M.C (M.nat.num p k)))
          ((M.nat.succ p).f (K.refl p) (atR M.C x₀)) :=
        ⟨_, (M.nat.succ p).resp (K.refl p) (Related.eqv (atR_congr r₀))⟩
      exact valueRel_trans (valueRel_iff.mpr (Related.trans (M.nat.num_succ p k) r₁)) r
    | inr h' =>
      obtain ⟨_, _, _, ⟨c, ⟨x₀, hx, rfl⟩, r⟩, _⟩ := h'
      exact r.elim

/-- **An element of a code that `numeral k = numeral k'` denotes gives `k = k'`, up to `Goal`.** -/
theorem goal_of_eq_numerals {m : Nat} {p : K.P} {ρ : Valuation M.C p m} {k k' : Nat} {ℓ : Nat}
    {T : (M.C.S p).U ℓ} (hT : DenotesTy M (.eq 1 .nat (numeral k) (numeral k')) p ρ ℓ T) (x : (M.C.S p).El T)
    (hk : k = k' → Goal) : Goal := by
  cases hT with
  | inl hT =>
    obtain ⟨c, ⟨A₀, x₀, y₀, hA, hx, hy, rfl⟩, r⟩ := hT
    obtain ⟨e, cT⟩ := r
    change 0 = ℓ at e
    subst e
    have cT' : (M.C.S p).CodeEq (M.eq.eq A₀ x₀ y₀) T := cT
    have w : (M.C.S p).El (M.eq.eq A₀ x₀ y₀) := (M.C.S p).cast (((M.C.S p).codeEq_equiv 0).symm cT') x
    have r₁ : Related (M.C.S p) (M.nat.num p k) x₀ := valueRel_iff.mp (denotes_numeral ρ k hx)
    have r₂ : Related (M.C.S p) (M.nat.num p k') y₀ := valueRel_iff.mp (denotes_numeral ρ k' hy)
    exact M.nat.num_inj p k k'
      (Related.eqv (Related.trans r₁ (Related.trans (Related.of_eqv (M.eq.eq_elim w)) (Related.symm r₂)))) hk
  | inr hT =>
    obtain ⟨_, _, ⟨c, ⟨A₀, x₀, y₀, hA, hx, hy, rfl⟩, r⟩, _⟩ := hT
    exact r.elim

/-- **The numerals are sound**: definitionally equal numerals are equal, up to `Goal`. -/
theorem numerals_sound (M : FullModelCore.{v, w} Goal K n) {m : Nat} {Γ : Ctx m} {k k' : Nat}
    (d : Der Γ (numeral k) (numeral k') .nat) (hd : d.Within n) (p : K.P) (ρ : Valuation M.C p m)
    (hρ : Valid M Γ p ρ) (hk : k = k' → Goal) : Goal := by
  obtain ⟨x₁, x₂, h₁, h₂, r⟩ := soundness_el M d hd p ρ hρ (M.nat.natC p) (denotesTy_nat p ρ)
  have r₁ : Related (M.C.S p) (M.nat.num p k) x₁ := valueRel_iff.mp (denotes_numeral ρ k h₁)
  have r₂ : Related (M.C.S p) (M.nat.num p k') x₂ := valueRel_iff.mp (denotes_numeral ρ k' h₂)
  exact M.nat.num_inj p k k'
    (Related.eqv (Related.trans r₁ (Related.trans (Related.of_eqv r) (Related.symm r₂)))) hk

/-- **A term of an equality of numerals**: the numbers are equal, up to `Goal`. -/
theorem eq_numerals_sound (M : FullModelCore.{v, w} Goal K n) {m : Nat} {Γ : Ctx m} {k k' : Nat} {e : Tm m}
    (d : Der Γ e e (.eq 1 .nat (numeral k) (numeral k'))) (hd : d.Within n) (p : K.P) (ρ : Valuation M.C p m)
    (hρ : Valid M Γ p ρ) (hk : k = k' → Goal) : Goal := by
  cases soundness M d hd p ρ hρ with
  | inl h =>
    obtain ⟨ℓ, T, x, _, hT, _⟩ := h
    exact goal_of_eq_numerals hT x hk
  | inr h =>
    obtain ⟨_, _, _, e, _⟩ := h
    cases e

/-- **Consistency, over a context with a valid valuation**: a term of `0 = 1` gives `Goal`. The number of universes
is arbitrary. -/
theorem consistency_ext (M : FullModelCore.{v, w} Goal K n) {m : Nat} {Γ : Ctx m} {e : Tm m}
    (d : Der Γ e e (.eq 1 .nat .zero (.succ .zero))) (hd : d.Within n) (p : K.P) (ρ : Valuation M.C p m)
    (hρ : Valid M Γ p ρ) : Goal :=
  eq_numerals_sound M (k := 0) (k' := 1) d hd p ρ hρ (fun h => nomatch h)

/-- **Consistency**: in a full model with a stage, no closed term of `0 = 1` within its universes, up to `Goal`. -/
theorem consistency (M : FullModelCore.{v, w} Goal K n) (p : K.P) {e : Tm 0}
    (d : Der Ctx.nil e e (.eq 1 .nat .zero (.succ .zero))) (hd : d.Within n) : Goal :=
  consistency_ext M d hd p (emptyValuation p) (valid_nil p _)

/-- **An element of a code that `∀ P : Sort 0, P` denotes gives an element of every proposition.** -/
theorem elim_of_false {m : Nat} {p : K.P} {ρ : Valuation M.C p m} {ℓ : Nat} {T : (M.C.S p).U ℓ}
    (hT : DenotesTy M (.pi 1 0 (.sort 0) (.var fz)) p ρ ℓ T) (x : (M.C.S p).El T) (bot : (M.C.S p).U 0) {Q : Prop}
    (hbot : (M.C.S p).El bot → Q) : Q := by
  cases hT with
  | inl hT =>
    obtain ⟨c, ⟨A₀, B₀, hA, hB, rfl⟩, r⟩ := hT
    obtain ⟨e, cT⟩ := r
    change TypeTheory.imax 1 0 = ℓ at e
    subst e
    have cT' : (M.C.S p).CodeEq (M.pi.pi rfl A₀ B₀) T := cT
    obtain ⟨hl, rA⟩ := denotesTy_sort_inv hA
    have cA : (M.C.S p).CodeEq (M.univ.univ p 0 hl) A₀ := tyRel_iff.mp rA
    let y : (M.C.S p).El A₀ := (M.C.S p).cast cA (M.univ.univIn hl bot)
    have ry : Related (M.C.S p) (M.univ.univIn hl bot) (atR M.C y) :=
      Related.trans (Related.cast _ _) (Related.cast _ _)
    have F : (M.C.S p).El (M.pi.pi rfl A₀ B₀) := (M.C.S p).cast (((M.C.S p).codeEq_equiv _).symm cT') x
    have z : (M.C.S p).El (B₀.fam (K.refl p) (atR M.C y)) := (M.pi.app rfl F).f (K.refl p) (atR M.C y)
    have hv := hB p (K.refl p) (atR M.C y)
    cases hv with
    | inl hv =>
      obtain ⟨c, hc, r⟩ := hv
      have hc' : c = .el _ _ (atR M.C y) := hc
      subst hc'
      exact r.elim
    | inr hv =>
      obtain ⟨hl', a, ⟨c, hc, r⟩, cB⟩ := hv
      have hc' : c = .el _ _ (atR M.C y) := hc
      subst hc'
      have ra : Related (M.C.S p) (atR M.C y) a := valueRel_iff.mp r
      have c₁ : (M.C.S p).CodeEq (M.univ.univOut hl (M.univ.univIn hl bot)) (M.univ.univOut hl' a) :=
        codeEq_univOut hl (Related.trans ry ra)
      have E0 := (M.C.S p).codeEq_equiv 0
      exact hbot ((M.C.S p).cast (E0.symm (E0.trans (E0.symm (M.univ.univOut_in hl bot)) (E0.trans c₁ cB))) z)
  | inr hT =>
    obtain ⟨_, _, ⟨c, ⟨A₀, B₀, hA, hB, rfl⟩, r⟩, _⟩ := hT
    exact r.elim

/-- **Consistency for `∀ P : Sort 0, P`, over a context with a valid valuation.** -/
theorem consistency_false_ext (M : FullModelCore.{v, w} Goal K n) {m : Nat} {Γ : Ctx m} {e : Tm m}
    (d : Der Γ e e (.pi 1 0 (.sort 0) (.var fz))) (hd : d.Within n) (p : K.P) (ρ : Valuation M.C p m)
    (hρ : Valid M Γ p ρ) : Goal := by
  cases soundness M d hd p ρ hρ with
  | inl h =>
    obtain ⟨ℓ, T, x, _, hT, _⟩ := h
    refine elim_of_false hT x (M.eq.eq (M.nat.natC p) (M.nat.num p 0) (M.nat.num p 1)) ?_
    intro w
    exact M.nat.num_inj p 0 1 (M.eq.eq_elim w) (fun h => nomatch h)
  | inr h =>
    obtain ⟨_, _, _, e, _⟩ := h
    cases e

/-- **Consistency for `∀ P : Sort 0, P`**: no closed term of it within the universes of a full model with a stage, up
to `Goal`. -/
theorem consistency_false (M : FullModelCore.{v, w} Goal K n) (p : K.P) {e : Tm 0}
    (d : Der Ctx.nil e e (.pi 1 0 (.sort 0) (.var fz))) (hd : d.Within n) : Goal :=
  consistency_false_ext M d hd p (emptyValuation p) (valid_nil p _)

/-- **A closed term of the type of the natural numbers denotes a number of the model** at every stage, and two
derivably equal ones denote related numbers. -/
theorem nat_sound (M : FullModelCore.{v, w} Goal K n) {m : Nat} {Γ : Ctx m} {e₁ e₂ : Tm m}
    (d : Der Γ e₁ e₂ .nat) (hd : d.Within n) (p : K.P) (ρ : Valuation M.C p m) (hρ : Valid M Γ p ρ) :
    ∃ x₁ x₂ : (M.C.S p).El (M.nat.natC p), Denotes M e₁ p ρ 1 (M.nat.natC p) x₁ ∧
      Denotes M e₂ p ρ 1 (M.nat.natC p) x₂ ∧ (M.C.S p).Eqv _ x₁ x₂ :=
  soundness_el M d hd p ρ hρ (M.nat.natC p) (denotesTy_nat p ρ)

end Full

end SheafModel
