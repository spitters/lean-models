/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructive.Conservativity.Collection
import Constructive.Conservativity.Propext
import Constructive.Conservativity.Replace

/-!
# Two and three universes, without Collection

A derivation with `Der.Bounded (k + 2)` can use `choice` at `Sort u` only if `u + 1 < k`
(`choice_top_not_derivable`). So the axioms of `IsAxiom k` that such a derivation can use are those of `Usable k`.

* `conservative_of_usable`: `Π⁰₂` conservativity for the usable axioms with `k' ≥ k` universes gives it for
  `IsAxiom k` with `k` universes.
* `three_usable`: **`propext` and `choice` at `Sort 0`, `Sort 1`, in every context, with `Bounded 5`.** The proof uses
  the instance of the model of `pi02_of_propext_choice`, and no Collection.
* `three_without_collection`, `two_without_collection`: **every `Π⁰₂` statement that the type theory with three or
  two universes derives from `propext` and `choice`, at every level below the number of universes, is true.**

For four universes and more the theorems use Collection for sets (`pi02_of_collection_four`).
-/

set_option autoImplicit false

namespace Constructive

open TypeTheory

/-- **The axioms that are usable with `k` universes**: the type of `propext`, and the type of `choice` at a level `u`
with `u + 1 < k`. -/
def Usable (k : Nat) (τ : Tm 0) : Prop := τ = propextTy ∨ ∃ u, u + 1 < k ∧ τ = choiceTy u

theorem Usable.mono {k k' : Nat} (hk : k ≤ k') {τ : Tm 0} : Usable k τ → Usable k' τ
  | .inl h => .inl h
  | .inr ⟨u, hu, h⟩ => .inr ⟨u, Nat.lt_of_lt_of_le hu hk, h⟩

/-- In a context of `IsAxiom k` the types of the unusable variables may be replaced by the type of `propext`. -/
private theorem exists_usable_ctx {k : Nat} {n : Nat} {Γ : Ctx n} (h : ClosedCtx (IsAxiom k) Γ) :
    ∃ Γ' : Ctx n, ClosedCtx (Usable k) Γ' ∧ Γ.SameUsable (k + 2) Γ' := by
  induction h with
  | nil => exact ⟨.nil, .nil, .nil⟩
  | @snoc n Γ τ _ hτ ih =>
    obtain ⟨Γ', h', s⟩ := ih
    rcases hτ with rfl | ⟨u, _, rfl⟩
    · exact ⟨_, .snoc h' (.inl rfl), .snoc _ s⟩
    · rcases Nat.lt_or_ge (u + 1) k with h1 | h1
      · exact ⟨_, .snoc h' (.inr ⟨u, h1, rfl⟩), .snoc _ s⟩
      · exact ⟨_, .snoc h' (.inl rfl), .bad _ (wkClosed propextTy)
          (fun g => absurd (lt_of_lowPi_choiceTy g) (Nat.not_lt.mpr h1)) s⟩

/-- **The unusable axioms add nothing**: the theorem for `IsAxiom k` follows from the theorem for the usable axioms,
with `k` or more universes. -/
theorem conservative_of_usable {k k' : Nat} (hk : k ≤ k') (H : Universes.Pi02Conservative k' (Usable k)) :
    Universes.Pi02Conservative k (IsAxiom k) := by
  intro m Γ hΓ e a b d hd f g da db
  obtain ⟨Γ', h', s⟩ := exists_usable_ctx hΓ
  have hN : k + 2 ≤ k' + 2 := Nat.add_le_add_right hk 2
  obtain ⟨d', e'⟩ := d.replaceTypes hN hd s
  exact H h' d' e' f g (fun i j => let ⟨x, y⟩ := da i j; x.replaceTypes hN y s)
    fun i j => let ⟨x, y⟩ := db i j; x.replaceTypes hN y s

open Constructible Constructible.Modal Truth

universe v u

section Frame

variable {T : Truth} {S : Type v} {B : Type u} {M : GFrame S B}

/-- The type of `choice` at `Prop` has a member. -/
private theorem choice_prop_valid (ρ : Env S 0) : M.mem M.emp (den M (choiceTy 0) ρ) := by
  refine (M.mem_pi0 _ _ _ _).2 ⟨rfl, fun α hα => (M.mem_pi0 _ _ _ _).2 ⟨rfl, fun q hq => ?_⟩⟩
  have h := nonempty_mem (M := M) 0 (.var fz : Tm 1) (ext ρ α) hq
  show M.mem M.emp α
  jobtain ⟨a, ha⟩ := h
  have ha' : M.mem a α := ha
  exact M.mem_of_two _ _ hα ha' ▸ ha'

private theorem usable_three_valid (hE : M.ExtTwo) {τ : Tm 0} (h : Usable 3 τ) :
    ∃ c, M.mem c (den M τ Fin.elim0) := by
  rcases h with rfl | ⟨u, hu, rfl⟩
  · exact ⟨_, propext_valid hE _⟩
  · match u, hu with
    | 0, _ => exact ⟨_, choice_prop_valid _⟩
    | 1, _ => exact choice_valid _

omit T in
/-- A context of usable axioms is not changed by `Ctx.fix`. -/
private theorem usable_three_fix {n : Nat} {Γ : Ctx n} (h : ClosedCtx (Usable 3) Γ) :
    (∀ i, Γ.bad i = false) ∧ Γ.fix = Γ := by
  induction h with
  | nil => exact ⟨fun i => i.elim0, rfl⟩
  | @snoc n Γ τ _ hτ ih =>
    have hb : ∀ b : Fin n → Bool, ((wkClosed τ : Tm n).big || (wkClosed τ : Tm n).hasBad b) = false := fun b => by
      rw [big_ren, hasBad_ren, show (fun i => b (Fin.elim0 i)) = (fun i : Fin 0 => i.elim0) from
        funext fun i => i.elim0]
      rcases hτ with rfl | ⟨u, _, rfl⟩ <;> rfl
    exact ⟨fcases (α := fun i => (Γ.snoc (wkClosed τ)).bad i = false) (hb _) ih.1,
      (Ctx.fix_snoc_good (hb _)).trans (congrArg (fun Δ => Δ.snoc (wkClosed τ)) ih.2)⟩

private theorem usable_three_ctx_valid (hE : M.ExtTwo) {n : Nat} {Γ : Ctx n} (h : ClosedCtx (Usable 3) Γ) :
    ∃ ρ : Env S n, Valid M Γ ρ := by
  induction h with
  | nil => exact ⟨Fin.elim0, valid_nil _⟩
  | snoc _ hτ ih =>
    obtain ⟨ρ, hρ⟩ := ih
    obtain ⟨c, hc⟩ := usable_three_valid hE hτ
    refine ⟨ext ρ c, valid_ext hρ ?_⟩
    rw [show wkClosed _ = Tm.ren Fin.elim0 _ from rfl, den_ren]
    exact (congrArg (den M _) (funext fun i => i.elim0) : _ = den M _ Fin.elim0) ▸ hc

end Frame

/-- **`propext` and `choice` at `Sort 0`, `Sort 1`, in every context, with `Bounded 5`**: no Collection. -/
theorem three_usable : Universes.Pi02Conservative 3 (Usable 3) := by
  intro m Γ hΓ e a b d hd f g da db k
  let A : Prop := ∃ j, f k j = g k j
  obtain ⟨ρ, hρ⟩ := @usable_three_ctx_valid (Truth.friedman A) _ _
    (@layFrame (Truth.friedman A) (@completionUC.{0} (Truth.friedman A)) (highUC.{0} A) (chSAt.{0} A))
    (@TowerCore.frame_extTwo (Truth.friedman A) (@completionUC.{0} (Truth.friedman A)) _ _ _ _ _ _) _ _ hΓ
  exact @pi02_G (Truth.friedman A) _ _
    (@layFrame (Truth.friedman A) (@completionUC.{0} (Truth.friedman A)) (highUC.{0} A) (chSAt.{0} A))
    m Γ ρ ((usable_three_fix hΓ).2.symm ▸ hρ) e e a b d hd f g da db k id

/-- **Three universes, without Collection**: every `Π⁰₂` statement that the type theory with the sorts `Sort 0`,
`Sort 1`, `Sort 2` derives from `propext` and `choice` is true. The context may contain `choice` at the levels `0`, `1`
and `2`; a derivation with this bound can use it at the levels `0` and `1` only. -/
theorem three_without_collection : Universes.Pi02Conservative 3 (IsAxiom 3) :=
  conservative_of_usable (Nat.le_refl 3) three_usable

/-- **Two universes, without Collection**: every `Π⁰₂` statement that the type theory with the sorts `Sort 0`, `Sort 1`
derives from `propext` and `choice` is true. -/
theorem two_without_collection : Universes.Pi02Conservative 2 (IsAxiom 2) :=
  conservative_of_usable (by decide) fun hΓ => three_usable (hΓ.mono fun _ h => h.mono (by decide))

end Constructive
