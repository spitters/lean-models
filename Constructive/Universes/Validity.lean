/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructive.Conservativity.Propext
import Constructive.TypeTheory.Axioms
import Constructive.Universes.Soundness

/-!
# The axioms in a frame with universes, and `Π⁰₂` statements

* `nonempty_iff`: the value of `Nonempty A` holds exactly when `A` has a member, under the modality.
* `choice_valid`: **the type of `choice` at every level `u` with `u + 1` valid has a member**, from the least
  elements of the interface.
* `propext_valid`: `propext` holds over a frame with extensionality for truth values.
* `two_stable`: membership of `∅` in a truth value is stable under the modality.
* `HoldsAt k τ`: the closed type `τ` has a member in every frame with the level `k` and extensionality for truth
  values, at every modality. `ClosedCtx P`: the contexts of closed types with the property `P`. `closedCtx_valid`:
  a context of types that hold has a valuation.
* `pi02_of_holds`: **a derivation of `∃ y, F j = G j` in a context of closed types that hold gives the
  statement about the numbers**, under the modality.
* `Pi02Conservative k P`: the statement of the end theorem for the type theory with `k` universes and
  axioms of types with the property `P`; `pi02Conservative_of_frame`: it follows if for every proposition `A` there is
  a frame with the level `k` at the modality `J P := (P → A) → A`.
-/

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

namespace TypeTheory

/-- A closed term in a context of `n` variables. -/
abbrev wkClosed {n : Nat} (A : Tm 0) : Tm n := A.ren Fin.elim0

/-- **A context of closed types with the property `P`.** -/
inductive ClosedCtx (P : Tm 0 → Prop) : {n : Nat} → Ctx n → Prop
  | nil : ClosedCtx P .nil
  | snoc {n : Nat} {Γ : Ctx n} {τ : Tm 0} : ClosedCtx P Γ → P τ → ClosedCtx P (Γ.snoc (wkClosed τ))

theorem ClosedCtx.mono {P Q : Tm 0 → Prop} (h : ∀ τ, P τ → Q τ) {n : Nat} {Γ : Ctx n} (hΓ : ClosedCtx P Γ) :
    ClosedCtx Q Γ := by
  induction hΓ with
  | nil => exact .nil
  | snoc _ hτ ih => exact .snoc ih (h _ hτ)

end TypeTheory

namespace Constructive.Universes

open Constructible Constructible.Modal
open Truth
open TypeTheory

universe v u

section

variable [Truth] {S : Type v} {B : Type u} {M : UniverseFrame S B}

theorem tv_U (p : Prop) : M.mem (M.tv p) (M.U 0) := by
  rw [M.U_zero]
  exact M.tv_mem p

/-- **The value of `Nonempty A`** holds exactly when `A` has a member under the modality. -/
theorem nonempty_iff {n : Nat} (u : Nat) (A : Tm n) (ρ : Env S n) :
    M.mem M.emp (den M (TypeTheory.nonemptyTm u A) ρ) ↔ J (∃ a, M.mem a (den M A ρ)) := by
  constructor
  · intro h
    have h1 := ((M.mem_pi0 _ _ _ _).1 h).2 (M.tv (∃ a, M.mem a (den M A ρ))) (tv_U _)
    have h2 := ((M.mem_pi0 _ _ _ _).1 h1).2 M.emp ((M.mem_pi0 _ _ _ _).2 ⟨rfl, fun a ha =>
      M.emp_mem_tv.2 (ret ⟨a, by rwa [den_wk] at ha⟩)⟩)
    exact M.emp_mem_tv.1 h2
  · intro h
    refine (M.mem_pi0 _ _ _ _).2 ⟨rfl, fun Pv hP => (M.mem_pi0 _ _ _ _).2 ⟨rfl, fun f hf => ?_⟩⟩
    jobtain ⟨a, ha⟩ := h
    exact ((M.mem_pi0 _ _ _ _).1 hf).2 a (by rwa [den_wk])

/-- A member of the value of `Nonempty A` is the empty set. -/
theorem nonempty_mem {n : Nat} (u : Nat) (A : Tm n) (ρ : Env S n) {p : S}
    (h : M.mem p (den M (TypeTheory.nonemptyTm u A) ρ)) : J (∃ a, M.mem a (den M A ρ)) :=
  (nonempty_iff u A ρ).1 (((M.mem_pi0 _ _ _ _).1 h).1 ▸ h)

/-- The value of `Nonempty α` for a variable `α`, as a definable term of `α`. -/
theorem nonempty_dt (u : Nat) {E : Type v} {V : (E → S) → Prop} {α : E → S} (hα : M.DT V α) :
    M.DT V fun e => den M (TypeTheory.nonemptyTm u (.var fz) : Tm 1) (ext Fin.elim0 (α e)) := by
  refine M.dt_pi _ 0 (M.dt_const _ _) (M.dt_pi _ 0 (M.dt_pi _ 0 ?_ ?_) ?_)
  · exact M.dt_wk hα _
  · exact M.dt_wk (M.dt_snd (M.dt_const _ (M.U 0))) _
  · exact M.dt_wk (M.dt_snd (M.dt_const _ (M.U 0))) _

/-- **The type of `choice` at the level `u` has a member.** -/
theorem choice_valid {u : Nat} (hu : M.Lv (u + 1)) (ρ : Env S 0) :
    ∃ c, M.mem c (den M (TypeTheory.choiceTy u) ρ) := by
  have eρ : ρ = Fin.elim0 := funext fun i => i.elim0
  subst eρ
  let ne : S → S := fun α => den M (TypeTheory.nonemptyTm u (.var fz) : Tm 1) (ext Fin.elim0 α)
  have hne' : ∀ α p, M.mem p (ne α) → J (∃ a, M.mem a α) := fun α p hp =>
    nonempty_mem (M := M) u (.var fz : Tm 1) (ext Fin.elim0 α) hp
  cases u with
  | zero =>
    refine ⟨M.emp, ?_⟩
    show M.mem M.emp (M.piV .small 0 (M.U 0) fun α => M.piV .small 0 (ne α) fun _ => α)
    refine (M.mem_pi0 _ _ _ _).2 ⟨rfl, fun α hα => (M.mem_pi0 _ _ _ _).2 ⟨rfl, fun p hp => ?_⟩⟩
    jobtain ⟨a, ha⟩ := hne' α p hp
    rw [M.mem_of_two _ _ (M.mem_two hα) ha] at ha
    exact ha
  | succ k =>
    have hα : M.DT (Constructive.base M.mem (M.U (k + 1))) fun α : El M.mem (M.U (k + 1)) => α.1 := M.dt_base _
    have hne : M.DT (Constructive.base M.mem (M.U (k + 1))) fun α : El M.mem (M.U (k + 1)) => ne α.1 :=
      nonempty_dt (k + 1) hα
    have hm : ∀ α, M.mem α (M.U (k + 1)) → ∀ p, M.mem p (ne α) → M.mem (M.least α) α := fun α h p hp =>
      M.least_mem α (M.U_sub (M.lv_pred hu) _ h) (hne' α p hp)
    refine ⟨M.lamV (k + 1) (M.U (k + 1)) fun α => M.lamV (k + 1) (ne α) fun _ => M.least α, ?_⟩
    show M.mem _ (M.piV .small (k + 1) (M.U (k + 1)) fun α => M.piV .small (k + 1) (ne α) fun _ => α)
    refine M.lamV_mem _ k _ _ _ ?_ ?_ (fun α h => ?_) (P_small _ _)
    · exact M.dt_pi _ (k + 1) hne (M.dt_wk hα _)
    · exact M.dt_lam (k + 1) hne (M.dt_wk (M.dt_least hα) _)
    · exact M.lamV_mem _ k _ _ _ (M.dt_const _ α) (M.dt_const _ _) (hm α h) (P_small _ _)

/-- The value of a closed term does not depend on the valuation. -/
theorem den_wkClosed {n : Nat} (A : Tm 0) (ρ : Env S n) : den M (wkClosed A) ρ = den M A Fin.elim0 := by
  rw [show wkClosed A = A.ren Fin.elim0 from rfl, den_ren]
  exact congrArg (den M A) (funext fun i => i.elim0)

/-- **The value of a numeral.** -/
theorem den_numeral {n : Nat} (k : Nat) (ρ : Env S n) : den M (numeral k) ρ = M.nu k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg M.suc ih

/-- **If the value of `∃ y, a y = b y` holds, the values of `a` and `b` agree at a numeral**, under the
modality. -/
theorem exEq_holds {n : Nat} (a b : Tm (n + 1)) (ρ : Env S n)
    (h : M.mem M.emp (den M (TypeTheory.exEqTy a b) ρ)) :
    J (∃ j, den M a (ext ρ (M.nu j)) = den M b (ext ρ (M.nu j))) := by
  have hr : ∀ (c : Tm (n + 1)) (Pv y : S),
      den M (c.ren (Tm.liftR Fin.succ)) (ext (ext ρ Pv) y) = den M c (ext ρ y) := fun c Pv y => by
    rw [den_ren, ext_liftR]
    rfl
  let Q : Prop := ∃ j, den M a (ext ρ (M.nu j)) = den M b (ext ρ (M.nu j))
  have h1 := ((M.mem_pi0 _ _ _ _).1 h).2 (M.tv Q) (tv_U _)
  refine M.emp_mem_tv.1 (((M.mem_pi0 _ _ _ _).1 h1).2 M.emp ((M.mem_pi0 _ _ _ _).2 ⟨rfl, fun y hy =>
    (M.mem_pi0 _ _ _ _).2 ⟨rfl, fun p hp => ?_⟩⟩))
  have hp' := ((M.mem_tv _ p).1 hp).2
  refine M.emp_mem_tv.2 ?_
  jobtain ⟨j, rfl⟩ := M.mem_om y hy
  jobtain hp'' := hp'
  rw [hr, hr] at hp''
  exact ret ⟨j, hp''⟩

/-- **`Π⁰₂` statements over a frame with universes**: `∀ x, ∃ y, a x y = b x y` derived in a context with a
valuation holds under the modality. -/
theorem pi02 (M : UniverseFrame S B) {N : Nat} (hN : ∀ l, l + 2 < N → M.Lv (l + 1)) {n : Nat} {Γ : Ctx n}
    {ρ : Env S n} (hρ : Valid M Γ ρ) {e e' : Tm n} {a b : Tm (n + 2)}
    (d : TypeTheory.Der Γ e e' (.pi 1 0 .nat (exEqTy a b))) (hd : d.Bounded N) (f g : Nat → Nat → Nat)
    (da : ∀ k j, ∃ d : TypeTheory.Der Γ (a.inst2 (numeral k) (numeral j)) (numeral (f k j)) .nat, d.Bounded N)
    (db : ∀ k j, ∃ d : TypeTheory.Der Γ (b.inst2 (numeral k) (numeral j)) (numeral (g k j)) .nat, d.Bounded N) :
    ∀ k, J (∃ j, f k j = g k j) := by
  intro k
  have h := (sound (M := M) hN d hd).mem_pi ρ hρ
  have h1 : M.mem M.emp (den M (exEqTy a b) (ext ρ (M.nu k))) :=
    ((M.mem_pi0 _ _ _ _).1 h).2 (M.nu k) (M.nu_mem k)
  have key : ∀ (c : Tm (n + 2)) (F : Nat → Nat → Nat) (j : Nat),
      (∃ d : TypeTheory.Der Γ (c.inst2 (numeral k) (numeral j)) (numeral (F k j)) .nat, d.Bounded N) →
      den M c (ext (ext ρ (M.nu k)) (M.nu j)) = M.nu (F k j) := fun c F j hc => by
    obtain ⟨dc, hdc⟩ := hc
    have := (sound (M := M) hN dc hdc).eq ρ hρ
    rwa [den_inst2, den_numeral, den_numeral, den_numeral] at this
  jobtain ⟨j, hj⟩ := exEq_holds a b (ext ρ (M.nu k)) h1
  rw [key a f j (da k j), key b g j (db k j)] at hj
  jobtain e := M.nu_inj _ _ hj
  exact ret ⟨j, e⟩

/-! ## Truth values -/

/-- **Membership of `∅` in a truth value is stable under the modality.** -/
theorem two_stable (hE : M.toGFrame.ExtTwo) {C : S} (hC : M.mem C M.two) (h : J (M.mem M.emp C)) :
    M.mem M.emp C := by
  have e : C = M.tv True := (M.eq_cl C (M.tv True)).out (map (fun h' =>
    hE C (M.tv True) hC (M.tv_mem True) ⟨fun _ => M.emp_mem_tv.2 (ret trivial), fun _ => h'⟩) h)
  rw [e]
  exact M.emp_mem_tv.2 (ret trivial)

/-- A member of the value of `Prop` is a truth value. -/
theorem mem_two_of_sort {n : Nat} {ρ' : Env S n} {C : S} (h : M.mem C (den M (.sort 0) ρ')) :
    M.mem C M.two := M.mem_two h

/-- **The type of `propext` has a member**, over a frame with extensionality for truth values. -/
theorem propext_valid (hE : M.toGFrame.ExtTwo) (ρ : Env S 0) : M.mem M.emp (den M propextTy ρ) := by
  refine (M.mem_pi0 _ _ _ _).2 ⟨rfl, fun a ha => (M.mem_pi0 _ _ _ _).2 ⟨rfl, fun b hb =>
    (M.mem_pi0 _ _ _ _).2 ⟨rfl, fun h1 hh1 => (M.mem_pi0 _ _ _ _).2 ⟨rfl, fun h2 hh2 => ?_⟩⟩⟩⟩
  have h12 := ((M.mem_pi0 _ _ _ _).1 hh1).2
  have h21 := ((M.mem_pi0 _ _ _ _).1 hh2).2
  exact M.emp_mem_tv.2 (ret (hE a b (M.mem_two ha) (M.mem_two hb)
    ⟨fun h => h12 M.emp h, fun h => h21 M.emp h⟩))

end

/-! ## Contexts of closed types that hold -/

/-- **The closed type `τ` holds at `k`**: it has a member in every frame with universes that has the level `k` and
extensionality for truth values, at every modality. -/
def HoldsAt (k : Nat) (τ : Tm 0) : Prop :=
  ∀ [Truth] {S : Type v} {B : Type u} (M : UniverseFrame S B), M.toGFrame.ExtTwo → M.Lv k →
    ∃ c, M.mem c (den M τ Fin.elim0)

/-- `choice` holds at every level below `k`. -/
theorem holdsAt_choice {k u : Nat} (hu : u < k) : HoldsAt.{v, u} k (choiceTy u) :=
  fun M _ hM => choice_valid (M := M) (M.lv_le hu hM) Fin.elim0

/-- `propext` holds. -/
theorem holdsAt_propext (k : Nat) : HoldsAt.{v, u} k propextTy :=
  fun M hE _ => ⟨M.emp, propext_valid hE Fin.elim0⟩

/-- **A context of closed types that hold has a valuation.** -/
theorem closedCtx_valid [Truth] {S : Type v} {B : Type u} {M : UniverseFrame S B} {k : Nat}
    (hE : M.toGFrame.ExtTwo) (hM : M.Lv k) {n : Nat} {Γ : Ctx n} (h : ClosedCtx (HoldsAt.{v, u} k) Γ) :
    ∃ ρ : Env S n, Valid M Γ ρ := by
  induction h with
  | nil => exact ⟨Fin.elim0, valid_nil _⟩
  | snoc _ hτ ih =>
    obtain ⟨ρ, hρ⟩ := ih
    obtain ⟨c, hc⟩ := hτ M hE hM
    exact ⟨ext ρ c, valid_ext hρ (by rw [den_wkClosed]; exact hc)⟩

/-- **From derivations in a context of closed types that hold to the numbers**, under the modality: a term of
type `∃ y, a' y = b' y` in such a context, where `a'` and `b'` compute `F` and `G` on numerals, gives
`∃ j, F j = G j`. -/
theorem pi02_of_holds [Truth] {S : Type v} {B : Type u} (M : UniverseFrame S B) (hE : M.toGFrame.ExtTwo)
    {k : Nat} (hM : M.Lv k) {m : Nat} {Γ' : Ctx m} (hΓ : ClosedCtx (HoldsAt.{v, u} k) Γ') {F G : Nat → Nat}
    (h : ∃ (a' b' : Tm 1) (x : Tm m) (d : TypeTheory.Der Γ' x x (wkClosed (exEqTy a' b'))), d.Bounded (k + 2) ∧
      (∀ j, ∃ dj : TypeTheory.Der .nil (a'.inst (numeral j)) (numeral (F j)) .nat, dj.Bounded (k + 2)) ∧
      (∀ j, ∃ dj : TypeTheory.Der .nil (b'.inst (numeral j)) (numeral (G j)) .nat, dj.Bounded (k + 2))) :
    J (∃ j, F j = G j) := by
  obtain ⟨a', b', x, d, hd, hda, hdb⟩ := h
  have hLv : ∀ l, l + 2 < k + 2 → M.Lv (l + 1) := fun l hl =>
    M.lv_le (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hl)) hM
  obtain ⟨ρ, hρ⟩ := closedCtx_valid hE hM hΓ
  have h0 := (sound (M := M) hLv d hd).mem ρ hρ
  rw [den_wkClosed] at h0
  have h1 : M.mem M.emp (den M (exEqTy a' b') Fin.elim0) := ((M.mem_pi0 _ _ _ _).1 h0).1 ▸ h0
  have key : ∀ (t : Tm 1) (H : Nat → Nat) (j : Nat),
      (∃ dj : TypeTheory.Der .nil (t.inst (numeral j)) (numeral (H j)) .nat, dj.Bounded (k + 2)) →
      den M t (ext Fin.elim0 (M.nu j)) = M.nu (H j) := fun t H j ht => by
    obtain ⟨dj, hj⟩ := ht
    have h2 := (sound (M := M) hLv dj hj).eq Fin.elim0 (valid_nil _)
    rwa [den_inst, den_numeral, den_numeral] at h2
  jobtain ⟨j, hj⟩ := exEq_holds a' b' Fin.elim0 h1
  rw [key a' F j (hda j), key b' G j (hdb j)] at hj
  jobtain e := M.nu_inj _ _ hj
  exact ret ⟨j, e⟩

/-! ## The statement of the end theorem -/

/-- **`Π⁰₂` conservativity of the type theory with `k` universes and axioms with the property `P`.** Let the types of
the context `Γ` be closed and have the property `P`. Let the term `e` have the type `∀ x : ℕ, ∃ y : ℕ, a x y = b x y`
in `Γ`, and let `a` and `b` compute `f` and `g` on numerals. The derivations have the sorts `Sort 0, …, Sort (k - 1)`
and the types that these generate (`Der.Bounded (k + 2)`). Then for every `i` there is a `j` with `f i j = g i j`. -/
def Pi02Conservative (k : Nat) (P : Tm 0 → Prop) : Prop :=
  ∀ {m : Nat} {Γ : Ctx m} (_ : ClosedCtx P Γ) {e : Tm m} {a b : Tm (m + 2)}
    (d : TypeTheory.Der Γ e e (.pi 1 0 .nat (exEqTy a b))) (_ : d.Bounded (k + 2)) (f g : Nat → Nat → Nat)
    (_ : ∀ i j, ∃ d : TypeTheory.Der Γ (a.inst2 (numeral i) (numeral j)) (numeral (f i j)) .nat, d.Bounded (k + 2))
    (_ : ∀ i j, ∃ d : TypeTheory.Der Γ (b.inst2 (numeral i) (numeral j)) (numeral (g i j)) .nat, d.Bounded (k + 2)),
    ∀ i, ∃ j, f i j = g i j

/-- **The end theorem from frames with universes**: if for every proposition `A` there is a frame with the level `k`
and extensionality for truth values at the modality `J P := (P → A) → A`, then the type theory with `k` universes and
axioms that hold at `k` is conservative for `Π⁰₂` statements. -/
theorem pi02Conservative_of_frame {k : Nat}
    (H : ∀ A : Prop, ∃ (S : Type v) (B : Type u) (M : @UniverseFrame (Truth.friedman A) S B),
      @UniverseFrame.Lv (Truth.friedman A) S B M k ∧
        @GFrame.ExtTwo (Truth.friedman A) S B (@UniverseFrame.toGFrame (Truth.friedman A) S B M)) :
    Pi02Conservative k (HoldsAt.{v, u} k) := by
  intro m Γ hΓ e a b d hd f g da db i
  obtain ⟨S, B, M, hM, hE⟩ := H (∃ j, f i j = g i j)
  let _ := Truth.friedman (∃ j, f i j = g i j)
  obtain ⟨ρ, hρ⟩ := closedCtx_valid (M := M) hE hM hΓ
  exact pi02 M (fun l hl => M.lv_le (Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ hl)) hM) hρ d hd f g da db i id

end Constructive.Universes
