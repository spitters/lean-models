/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructive.TypeTheory.Syntax

/-!
# Shapes of types

Under `Der.Bounded 5` (the sorts `Sort 0`, `Sort 1`, `Sort 2`) a term of type `Sort 2` is a former applied to parts,
hereditarily (`Wf`), and two convertible terms of type `Sort 2` have the same shape (`sh`).

* `Sh`, `sh`: the shape of a term, read off the syntax;
* `Wf`: the term is a former of level `2` whose parts of level `2` are again such formers;
* `noBad3`: no subject of a bounded derivation is `Sort l` with `3 ≤ l`, or a variable whose type is such a
  sort; `noBad2`: nor a variable of type `Sort 2`;
* `sort2_type`: a judgement with the subject `Sort 2` has the type `Sort 3`;
* `type_ok`: the type of a judgement is not `Sort l` with `4 ≤ l`, nor a variable whose type is `Sort l`, `3 ≤ l`;
* `shape_aux`, `shape_sort2`: **convertible types have the same shape**.

The proofs are inductions on the derivation; no model is used.
-/

set_option autoImplicit false

namespace TypeTheory.Shape

open TypeTheory

/-- Shapes: `ty` for the sort `Sort 1`, `arr`, `prod`, `sum`, `quot` for `Π`, `Σ`, sums and quotients of level `2`,
and `small` for every other term. -/
inductive Sh : Type
  | small : Sh
  | ty : Sh
  | arr (a b : Sh) : Sh
  | prod (a b : Sh) : Sh
  | sum (a b : Sh) : Sh
  | quot (a : Sh) : Sh

/-- The shape of a part of level `l`: its shape at level `2`, and `small` below. -/
def shl (l : Nat) (s : Sh) : Sh := if l = 2 then s else .small

theorem shl_congr {l : Nat} {s s' : Sh} (h : l = 2 → s = s') : shl l s = shl l s' := by
  unfold shl
  split
  · exact h ‹_›
  · rfl

/-- **The shape of a term**, by recursion on the syntax. -/
def sh : {n : Nat} → Tm n → Sh
  | _, .var _ => .small
  | _, .sort l => if l = 1 then .ty else .small
  | _, .pi l₁ l₂ A B => if TypeTheory.imax l₁ l₂ = 2 then .arr (shl l₁ (sh A)) (shl l₂ (sh B)) else .small
  | _, .lam _ _ _ _ _ => .small
  | _, .app _ _ _ _ _ _ => .small
  | _, .nat => .small
  | _, .zero => .small
  | _, .succ _ => .small
  | _, .natRec _ _ _ _ _ => .small
  | _, .letE _ _ _ => .small
  | _, .eq _ _ _ _ => .small
  | _, .refl _ _ _ => .small
  | _, .eqRec _ _ _ _ _ _ _ _ => .small
  | _, .sig l₁ l₂ A B => if max 1 (max l₁ l₂) = 2 then .prod (shl l₁ (sh A)) (shl l₂ (sh B)) else .small
  | _, .pair _ _ _ _ _ _ => .small
  | _, .fst _ _ _ _ _ => .small
  | _, .snd _ _ _ _ _ => .small
  | _, .quot l A _ => if l = 2 then .quot (sh A) else .small
  | _, .quotMk _ _ _ _ => .small
  | _, .quotSound _ _ _ _ _ _ => .small
  | _, .quotLift _ _ _ _ _ _ _ _ => .small
  | _, .quotInd _ _ _ _ _ _ => .small
  | _, .sum l A B => if l = 2 then .sum (sh A) (sh B) else .small
  | _, .inl _ _ _ _ => .small
  | _, .inr _ _ _ _ => .small
  | _, .sumRec _ _ _ _ _ _ _ _ => .small
  | _, .unit _ => .small
  | _, .star _ => .small

theorem sh_pi {n : Nat} (l₁ l₂ : Nat) (A : Tm n) (B : Tm (n + 1)) : sh (.pi l₁ l₂ A B) =
    if TypeTheory.imax l₁ l₂ = 2 then .arr (shl l₁ (sh A)) (shl l₂ (sh B)) else .small := rfl

theorem sh_sig {n : Nat} (l₁ l₂ : Nat) (A : Tm n) (B : Tm (n + 1)) : sh (.sig l₁ l₂ A B) =
    if max 1 (max l₁ l₂) = 2 then .prod (shl l₁ (sh A)) (shl l₂ (sh B)) else .small := rfl

theorem sh_quot {n : Nat} (l : Nat) (A r : Tm n) : sh (.quot l A r) = if l = 2 then .quot (sh A) else .small := rfl

theorem sh_sum {n : Nat} (l : Nat) (A B : Tm n) : sh (.sum l A B) = if l = 2 then .sum (sh A) (sh B) else .small :=
  rfl

/-- **Hereditary formers of level `2`.** -/
def Wf : {n : Nat} → Tm n → Prop
  | _, .var _ => False
  | _, .sort l => l = 1
  | _, .pi l₁ l₂ A B => TypeTheory.imax l₁ l₂ = 2 ∧ (l₁ = 2 → Wf A) ∧ (l₂ = 2 → Wf B)
  | _, .lam _ _ _ _ _ => False
  | _, .app _ _ _ _ _ _ => False
  | _, .nat => False
  | _, .zero => False
  | _, .succ _ => False
  | _, .natRec _ _ _ _ _ => False
  | _, .letE _ _ _ => False
  | _, .eq _ _ _ _ => False
  | _, .refl _ _ _ => False
  | _, .eqRec _ _ _ _ _ _ _ _ => False
  | _, .sig l₁ l₂ A B => max 1 (max l₁ l₂) = 2 ∧ (l₁ = 2 → Wf A) ∧ (l₂ = 2 → Wf B)
  | _, .pair _ _ _ _ _ _ => False
  | _, .fst _ _ _ _ _ => False
  | _, .snd _ _ _ _ _ => False
  | _, .quot l A _ => l = 2 ∧ Wf A
  | _, .quotMk _ _ _ _ => False
  | _, .quotSound _ _ _ _ _ _ => False
  | _, .quotLift _ _ _ _ _ _ _ _ => False
  | _, .quotInd _ _ _ _ _ _ => False
  | _, .sum l A B => l = 2 ∧ Wf A ∧ Wf B
  | _, .inl _ _ _ _ => False
  | _, .inr _ _ _ _ => False
  | _, .sumRec _ _ _ _ _ _ _ _ => False
  | _, .unit l => l = 2
  | _, .star _ => False

/-! ## Substitution and renaming at sorts and variables -/

theorem fin_cases {n : Nat} (i : Fin (n + 1)) : i = fz ∨ ∃ j : Fin n, i = j.succ :=
  fcases (α := fun i => i = fz ∨ ∃ j : Fin n, i = j.succ) (Or.inl rfl) (fun j => Or.inr ⟨j, rfl⟩) i

theorem subst_eq_sort {n m : Nat} {σ : Fin n → Tm m} {x : Tm n} {l : Nat} (h : x.subst σ = .sort l) :
    x = .sort l ∨ ∃ i, x = .var i ∧ σ i = .sort l := by
  cases x <;> first | exact Or.inr ⟨_, rfl, h⟩ | (cases h; exact Or.inl rfl) | cases h

theorem subst_eq_sort_of {n m : Nat} {σ : Fin n → Tm m} {x : Tm n} {l : Nat} (hσ : ∀ i, σ i ≠ .sort l)
    (h : x.subst σ = .sort l) : x = .sort l := by
  rcases subst_eq_sort h with e | ⟨i, _, e⟩
  · exact e
  · exact absurd e (hσ i)

theorem ren_eq_sort {n m : Nat} {r : Fin n → Fin m} {x : Tm n} {l : Nat} (h : x.ren r = .sort l) :
    x = .sort l := by
  cases x <;> first | (cases h; rfl) | cases h

theorem inst_eq_sort {n : Nat} {b : Tm (n + 1)} {a : Tm n} {l : Nat} (h : b.inst a = .sort l) :
    b = .sort l ∨ (b = .var fz ∧ a = .sort l) := by
  rcases subst_eq_sort h with e | ⟨i, e1, e2⟩
  · exact Or.inl e
  · rcases fin_cases i with rfl | ⟨j, rfl⟩
    · exact Or.inr ⟨e1, e2⟩
    · cases e2

theorem inst_ne_sort {n : Nat} {b : Tm (n + 1)} {a : Tm n} {l : Nat} (hb : b ≠ .sort l) (ha : a ≠ .sort l) :
    b.inst a ≠ .sort l := fun h => by
  rcases inst_eq_sort h with e | ⟨_, e⟩
  · exact hb e
  · exact ha e

theorem inst2_eq_sort {n : Nat} {x : Tm (n + 2)} {a b : Tm n} {l : Nat} (h : x.inst2 a b = .sort l) :
    x = .sort l ∨ a = .sort l ∨ b = .sort l := by
  rcases subst_eq_sort h with e | ⟨i, _, e2⟩
  · exact Or.inl e
  · rcases fin_cases i with rfl | ⟨j, rfl⟩
    · exact Or.inr (Or.inr e2)
    · rcases fin_cases j with rfl | ⟨k, rfl⟩
      · exact Or.inr (Or.inl e2)
      · cases e2

theorem inst2_ne_sort {n : Nat} {x : Tm (n + 2)} {a b : Tm n} {l : Nat} (hx : x ≠ .sort l) (ha : a ≠ .sort l)
    (hb : b ≠ .sort l) : x.inst2 a b ≠ .sort l := fun h => by
  rcases inst2_eq_sort h with e | e | e
  · exact hx e
  · exact ha e
  · exact hb e

theorem instSucc_eq_sort {n : Nat} {C : Tm (n + 1)} {l : Nat} (h : C.instSucc = .sort l) : C = .sort l := by
  rcases subst_eq_sort h with e | ⟨i, _, e⟩
  · exact e
  · rcases fin_cases i with rfl | ⟨j, rfl⟩ <;> cases e

theorem instInl_eq_sort {n : Nat} {k : Nat} {A B : Tm n} {C : Tm (n + 1)} {l : Nat}
    (h : Tm.instInl k A B C = .sort l) : C = .sort l := by
  rcases subst_eq_sort h with e | ⟨i, _, e⟩
  · exact e
  · rcases fin_cases i with rfl | ⟨j, rfl⟩ <;> cases e

theorem instInr_eq_sort {n : Nat} {k : Nat} {A B : Tm n} {C : Tm (n + 1)} {l : Nat}
    (h : Tm.instInr k A B C = .sort l) : C = .sort l := by
  rcases subst_eq_sort h with e | ⟨i, _, e⟩
  · exact e
  · rcases fin_cases i with rfl | ⟨j, rfl⟩ <;> cases e

theorem subst_eq_var {n m : Nat} {σ : Fin n → Tm m} {x : Tm n} {j : Fin m} (h : x.subst σ = .var j) :
    ∃ i, x = .var i ∧ σ i = .var j := by
  cases x <;> first | exact ⟨_, rfl, h⟩ | cases h

theorem wk_eq_var {n : Nat} {x : Tm n} {j : Fin (n + 1)} (h : x.wk = .var j) : ∃ i, x = .var i ∧ j = i.succ := by
  cases x <;> first | (cases h; exact ⟨_, rfl, rfl⟩) | cases h

theorem inst_eq_var {n : Nat} {b : Tm (n + 1)} {a : Tm n} {j : Fin n} (h : b.inst a = .var j) :
    b = .var j.succ ∨ (b = .var fz ∧ a = .var j) := by
  obtain ⟨i, e1, e2⟩ := subst_eq_var h
  rcases fin_cases i with rfl | ⟨k, rfl⟩
  · exact Or.inr ⟨e1, e2⟩
  · cases e2
    exact Or.inl e1

theorem inst2_eq_var {n : Nat} {x : Tm (n + 2)} {a b : Tm n} {j : Fin n} (h : x.inst2 a b = .var j) :
    x = .var j.succ.succ ∨ (x = .var (Fin.succ fz) ∧ a = .var j) ∨ (x = .var fz ∧ b = .var j) := by
  obtain ⟨i, e1, e2⟩ := subst_eq_var h
  rcases fin_cases i with rfl | ⟨k, rfl⟩
  · exact Or.inr (Or.inr ⟨e1, e2⟩)
  · rcases fin_cases k with rfl | ⟨k', rfl⟩
    · exact Or.inr (Or.inl ⟨e1, e2⟩)
    · cases e2
      exact Or.inl e1

/-- The head of `e` is a former of level `2`. -/
def L2 : {n : Nat} → Tm n → Prop
  | _, .var _ => False
  | _, .sort l => l = 1
  | _, .pi l₁ l₂ _ _ => TypeTheory.imax l₁ l₂ = 2
  | _, .lam _ _ _ _ _ => False
  | _, .app _ _ _ _ _ _ => False
  | _, .nat => False
  | _, .zero => False
  | _, .succ _ => False
  | _, .natRec _ _ _ _ _ => False
  | _, .letE _ _ _ => False
  | _, .eq _ _ _ _ => False
  | _, .refl _ _ _ => False
  | _, .eqRec _ _ _ _ _ _ _ _ => False
  | _, .sig l₁ l₂ _ _ => max 1 (max l₁ l₂) = 2
  | _, .pair _ _ _ _ _ _ => False
  | _, .fst _ _ _ _ _ => False
  | _, .snd _ _ _ _ _ => False
  | _, .quot l _ _ => l = 2
  | _, .quotMk _ _ _ _ => False
  | _, .quotSound _ _ _ _ _ _ => False
  | _, .quotLift _ _ _ _ _ _ _ _ => False
  | _, .quotInd _ _ _ _ _ _ => False
  | _, .sum l _ _ => l = 2
  | _, .inl _ _ _ _ => False
  | _, .inr _ _ _ _ => False
  | _, .sumRec _ _ _ _ _ _ _ _ => False
  | _, .unit l => l = 2
  | _, .star _ => False

theorem L2.of_subst {n m : Nat} {σ : Fin n → Tm m} {x : Tm n} (h : L2 (x.subst σ)) :
    L2 x ∨ ∃ i, x = .var i ∧ L2 (σ i) := by
  cases x <;> first | exact Or.inr ⟨_, rfl, h⟩ | exact Or.inl h

theorem L2.of_ren {n m : Nat} {r : Fin n → Fin m} {x : Tm n} (h : L2 (x.ren r)) : L2 x := by
  cases x <;> exact h

theorem L2.of_inst {n : Nat} {b : Tm (n + 1)} {a : Tm n} (h : L2 (b.inst a)) : L2 b ∨ (b = .var fz ∧ L2 a) := by
  rcases L2.of_subst h with h | ⟨i, e1, e2⟩
  · exact Or.inl h
  · rcases fin_cases i with rfl | ⟨k, rfl⟩
    · exact Or.inr ⟨e1, e2⟩
    · exact False.elim e2

theorem L2.of_inst2 {n : Nat} {x : Tm (n + 2)} {a b : Tm n} (h : L2 (x.inst2 a b)) : L2 x ∨ L2 a ∨ L2 b := by
  rcases L2.of_subst h with h | ⟨i, _, e2⟩
  · exact Or.inl h
  · rcases fin_cases i with rfl | ⟨k, rfl⟩
    · exact Or.inr (Or.inr e2)
    · rcases fin_cases k with rfl | ⟨k', rfl⟩
      · exact Or.inr (Or.inl e2)
      · exact False.elim e2

/-- A hereditary former has a former of level `2` at its head. -/
theorem Wf.l2 {n : Nat} {x : Tm n} (h : Wf x) : L2 x := by
  cases x <;> first | exact h.1 | exact h

/-! ## `Wf` and `sh` under substitution, renaming and the skeletons -/

theorem wf_subst {n : Nat} (x : Tm n) : ∀ {m : Nat} (σ : Fin n → Tm m), Wf x →
    Wf (x.subst σ) ∧ sh (x.subst σ) = sh x := by
  induction x with
  | sort l => intro m σ h; exact ⟨h, rfl⟩
  | pi l₁ l₂ A B ihA ihB =>
    intro m σ h
    obtain ⟨h0, h1, h2⟩ := h
    refine ⟨⟨h0, fun e => (ihA σ (h1 e)).1, fun e => (ihB _ (h2 e)).1⟩, ?_⟩
    show sh (.pi l₁ l₂ (A.subst σ) (B.subst (Tm.liftS σ))) = _
    rw [sh_pi, sh_pi, shl_congr fun e => (ihA σ (h1 e)).2, shl_congr fun e => (ihB _ (h2 e)).2]
  | sig l₁ l₂ A B ihA ihB =>
    intro m σ h
    obtain ⟨h0, h1, h2⟩ := h
    refine ⟨⟨h0, fun e => (ihA σ (h1 e)).1, fun e => (ihB _ (h2 e)).1⟩, ?_⟩
    show sh (.sig l₁ l₂ (A.subst σ) (B.subst (Tm.liftS σ))) = _
    rw [sh_sig, sh_sig, shl_congr fun e => (ihA σ (h1 e)).2, shl_congr fun e => (ihB _ (h2 e)).2]
  | quot l A r ihA _ =>
    intro m σ h
    obtain ⟨h0, h1⟩ := h
    refine ⟨⟨h0, (ihA σ h1).1⟩, ?_⟩
    show sh (.quot l (A.subst σ) (r.subst σ)) = _
    rw [sh_quot, sh_quot, (ihA σ h1).2]
  | sum l A B ihA ihB =>
    intro m σ h
    obtain ⟨h0, h1, h2⟩ := h
    refine ⟨⟨h0, (ihA σ h1).1, (ihB σ h2).1⟩, ?_⟩
    show sh (.sum l (A.subst σ) (B.subst σ)) = _
    rw [sh_sum, sh_sum, (ihA σ h1).2, (ihB σ h2).2]
  | unit l => intro m σ h; exact ⟨h, rfl⟩
  | _ => intro m σ h; exact False.elim h

theorem wf_ren {n : Nat} (x : Tm n) : ∀ {m : Nat} (r : Fin n → Fin m), Wf x →
    Wf (x.ren r) ∧ sh (x.ren r) = sh x := by
  induction x with
  | sort l => intro m r h; exact ⟨h, rfl⟩
  | pi l₁ l₂ A B ihA ihB =>
    intro m r h
    obtain ⟨h0, h1, h2⟩ := h
    refine ⟨⟨h0, fun e => (ihA r (h1 e)).1, fun e => (ihB _ (h2 e)).1⟩, ?_⟩
    show sh (.pi l₁ l₂ (A.ren r) (B.ren (Tm.liftR r))) = _
    rw [sh_pi, sh_pi, shl_congr fun e => (ihA r (h1 e)).2, shl_congr fun e => (ihB _ (h2 e)).2]
  | sig l₁ l₂ A B ihA ihB =>
    intro m r h
    obtain ⟨h0, h1, h2⟩ := h
    refine ⟨⟨h0, fun e => (ihA r (h1 e)).1, fun e => (ihB _ (h2 e)).1⟩, ?_⟩
    show sh (.sig l₁ l₂ (A.ren r) (B.ren (Tm.liftR r))) = _
    rw [sh_sig, sh_sig, shl_congr fun e => (ihA r (h1 e)).2, shl_congr fun e => (ihB _ (h2 e)).2]
  | quot l A q ihA _ =>
    intro m r h
    obtain ⟨h0, h1⟩ := h
    refine ⟨⟨h0, (ihA r h1).1⟩, ?_⟩
    show sh (.quot l (A.ren r) (q.ren r)) = _
    rw [sh_quot, sh_quot, (ihA r h1).2]
  | sum l A B ihA ihB =>
    intro m r h
    obtain ⟨h0, h1, h2⟩ := h
    refine ⟨⟨h0, (ihA r h1).1, (ihB r h2).1⟩, ?_⟩
    show sh (.sum l (A.ren r) (B.ren r)) = _
    rw [sh_sum, sh_sum, (ihA r h1).2, (ihB r h2).2]
  | unit l => intro m r h; exact ⟨h, rfl⟩
  | _ => intro m r h; exact False.elim h

theorem sh_skel {n : Nat} (x : Tm n) : sh x.skel = sh x := by
  induction x with
  | pi l₁ l₂ A B ihA ihB =>
    show sh (.pi l₁ l₂ A.skel B.skel) = _
    rw [sh_pi, sh_pi, ihA, ihB]
  | sum l A B ihA ihB =>
    show sh (.sum l A.skel B.skel) = _
    rw [sh_sum, sh_sum, ihA, ihB]
  | _ => rfl

theorem sh_skelSig {n : Nat} (x : Tm n) : sh x.skelSig = sh x := by
  induction x with
  | pi l₁ l₂ A B ihA ihB =>
    show sh (.pi l₁ l₂ A.skelSig B.skelSig) = _
    rw [sh_pi, sh_pi, ihA, ihB]
  | sig l₁ l₂ A B ihA ihB =>
    show sh (.sig l₁ l₂ A.skelSig B.skelSig) = _
    rw [sh_sig, sh_sig, ihA, ihB]
  | sum l A B ihA ihB =>
    show sh (.sum l A.skelSig B.skelSig) = _
    rw [sh_sum, sh_sum, ihA, ihB]
  | _ => rfl

theorem sh_skelQ {n : Nat} (x : Tm n) : sh x.skelQ = sh x := by
  induction x with
  | pi l₁ l₂ A B ihA ihB =>
    show sh (.pi l₁ l₂ A.skelQ B.skelQ) = _
    rw [sh_pi, sh_pi, ihA, ihB]
  | sig l₁ l₂ A B ihA ihB =>
    show sh (.sig l₁ l₂ A.skelQ B.skelQ) = _
    rw [sh_sig, sh_sig, ihA, ihB]
  | quot l A r ihA _ =>
    show sh (.quot l A.skelQ r.skelQ) = _
    rw [sh_quot, sh_quot, ihA]
  | sum l A B ihA ihB =>
    show sh (.sum l A.skelQ B.skelQ) = _
    rw [sh_sum, sh_sum, ihA, ihB]
  | _ => rfl

/-! ## Arithmetic of the levels below `5` -/

theorem le2_cases : ∀ {l : Nat}, l + 2 < 5 → l = 0 ∨ l = 1 ∨ l = 2
  | 0, _ => Or.inl rfl
  | 1, _ => Or.inr (Or.inl rfl)
  | 2, _ => Or.inr (Or.inr rfl)
  | k + 3, h => absurd h (Nat.not_lt_of_le (Nat.le_add_left 5 k))

theorem lt5 {l : Nat} (h : l + 2 < 5) (h3 : 3 ≤ l) : False := by
  rcases le2_cases h with rfl | rfl | rfl <;> exact absurd h3 (by decide)

theorem imax_lt {l₁ l₂ : Nat} (h₁ : l₁ + 2 < 5) (h₂ : l₂ + 2 < 5) : ¬ 4 ≤ TypeTheory.imax l₁ l₂ := by
  rcases le2_cases h₁ with rfl | rfl | rfl <;> rcases le2_cases h₂ with rfl | rfl | rfl <;> decide

theorem max_lt {l₁ l₂ : Nat} (h₁ : l₁ + 2 < 5) (h₂ : l₂ + 2 < 5) : ¬ 4 ≤ max 1 (max l₁ l₂) := by
  rcases le2_cases h₁ with rfl | rfl | rfl <;> rcases le2_cases h₂ with rfl | rfl | rfl <;> decide

theorem sort_ne3 {n l : Nat} (h : l + 2 < 5) : (Tm.sort l : Tm n) ≠ .sort 3 := fun e => by
  cases e
  exact absurd h (by decide)

/-! ## Subjects that do not occur -/

/-- `e` is `Sort l` with `ks ≤ l`, or a variable whose type is `Sort l` with `kv ≤ l`. -/
def Bad (ks kv : Nat) : {n : Nat} → Ctx n → Tm n → Prop
  | _, Γ, .var i => ∃ l, kv ≤ l ∧ Γ.get i = .sort l
  | _, _, .sort l => ks ≤ l
  | _, _, .pi _ _ _ _ => False
  | _, _, .lam _ _ _ _ _ => False
  | _, _, .app _ _ _ _ _ _ => False
  | _, _, .nat => False
  | _, _, .zero => False
  | _, _, .succ _ => False
  | _, _, .natRec _ _ _ _ _ => False
  | _, _, .letE _ _ _ => False
  | _, _, .eq _ _ _ _ => False
  | _, _, .refl _ _ _ => False
  | _, _, .eqRec _ _ _ _ _ _ _ _ => False
  | _, _, .sig _ _ _ _ => False
  | _, _, .pair _ _ _ _ _ _ => False
  | _, _, .fst _ _ _ _ _ => False
  | _, _, .snd _ _ _ _ _ => False
  | _, _, .quot _ _ _ => False
  | _, _, .quotMk _ _ _ _ => False
  | _, _, .quotSound _ _ _ _ _ _ => False
  | _, _, .quotLift _ _ _ _ _ _ _ _ => False
  | _, _, .quotInd _ _ _ _ _ _ => False
  | _, _, .sum _ _ _ => False
  | _, _, .inl _ _ _ _ => False
  | _, _, .inr _ _ _ _ => False
  | _, _, .sumRec _ _ _ _ _ _ _ _ => False
  | _, _, .unit _ => False
  | _, _, .star _ => False

section Bad

variable {ks kv : Nat}

theorem Bad.mono {n : Nat} {Γ : Ctx n} {e : Tm n} (h : Bad 4 kv Γ e) : Bad 3 kv Γ e := by
  cases e <;> first | exact Nat.le_trans (by decide) h | exact h

theorem Bad.of_subst {n m : Nat} {Γ : Ctx n} {Δ : Ctx m} {σ : Fin n → Tm m}
    (hσ : ∀ i, Bad ks kv Δ (σ i) → Bad ks kv Γ (.var i)) {x : Tm n} (h : Bad ks kv Δ (x.subst σ)) :
    Bad ks kv Γ x := by
  cases x <;> first | exact hσ _ h | exact h

theorem Bad.var_succ {n : Nat} {Γ : Ctx n} {A : Tm n} {i : Fin n} (h : Bad ks kv Γ (.var i)) :
    Bad ks kv (Γ.snoc A) (.var i.succ) := by
  obtain ⟨l, hl, e⟩ := h
  refine ⟨l, hl, ?_⟩
  show (Γ.get i).wk = .sort l
  rw [e]
  rfl

theorem Bad.of_inst {n : Nat} {Γ : Ctx n} {A a : Tm n} {b : Tm (n + 1)} (ha : ¬ Bad ks kv Γ a)
    (h : Bad ks kv Γ (b.inst a)) : Bad ks kv (Γ.snoc A) b :=
  Bad.of_subst (σ := fcases a Tm.var) (fun i hi => by
    rcases fin_cases i with rfl | ⟨j, rfl⟩
    · exact absurd hi ha
    · exact Bad.var_succ hi) h

theorem Bad.of_inst2 {n : Nat} {Γ : Ctx n} {A a b : Tm n} {B : Tm (n + 1)} {x : Tm (n + 2)}
    (ha : ¬ Bad ks kv Γ a) (hb : ¬ Bad ks kv Γ b) (h : Bad ks kv Γ (x.inst2 a b)) :
    Bad ks kv ((Γ.snoc A).snoc B) x :=
  Bad.of_subst (σ := fcases b (fcases a Tm.var)) (fun i hi => by
    rcases fin_cases i with rfl | ⟨j, rfl⟩
    · exact absurd hi hb
    · rcases fin_cases j with rfl | ⟨k, rfl⟩
      · exact absurd hi ha
      · exact Bad.var_succ (Bad.var_succ hi)) h

theorem Bad.of_wk {n : Nat} {Γ : Ctx n} {A x : Tm n} (h : Bad ks kv (Γ.snoc A) x.wk) : Bad ks kv Γ x := by
  cases x with
  | var i =>
    obtain ⟨l, hl, e⟩ := h
    exact ⟨l, hl, ren_eq_sort (r := Fin.succ) e⟩
  | _ => exact h

theorem Bad.to_wk {n : Nat} {Γ : Ctx n} {A x : Tm n} (h : Bad ks kv Γ x) : Bad ks kv (Γ.snoc A) x.wk := by
  cases x with
  | var i => exact Bad.var_succ h
  | _ => exact h

theorem Bad.of_ctx {n : Nat} {Γ : Ctx n} {A₁ A₂ : Tm n} {x : Tm (n + 1)} (h : Bad ks kv (Γ.snoc A₂) x) :
    Bad ks kv (Γ.snoc A₁) x ∨ ∃ l, kv ≤ l ∧ A₂ = .sort l := by
  cases x with
  | var i =>
    rcases fin_cases i with rfl | ⟨j, rfl⟩
    · obtain ⟨l, hl, e⟩ := h
      exact Or.inr ⟨l, hl, ren_eq_sort (r := Fin.succ) e⟩
    · exact Or.inl h
  | _ => exact Or.inl h

end Bad

/-- The subjects of a bounded derivation are not `Sort l` with `3 ≤ l`, and not variables of type `Sort l` with
`kv ≤ l`, when no bounded derivation of a judgement of type `Sort l'`, `l' ≤ 2`, has a subject `Sort l` with
`kv ≤ l < 3`. -/
theorem noBad_aux (kv : Nat)
    (H : ∀ {n : Nat} {Γ : Ctx n} {e₁ e₂ : Tm n} {l l' : Nat} (d : Der Γ e₁ e₂ (.sort l')), d.Bounded 5 →
      l' + 2 < 5 → kv ≤ l → l < 3 → (e₁ = .sort l ∨ e₂ = .sort l) → False) :
    ∀ {n : Nat} {Γ : Ctx n} {e₁ e₂ t : Tm n} (d : Der Γ e₁ e₂ t), d.Bounded 5 →
      ¬ Bad 3 kv Γ e₁ ∧ ¬ Bad 3 kv Γ e₂ := by
  intro n Γ e₁ e₂ t d
  induction d with
  | var i l d ih =>
    intro hd
    obtain ⟨hl, hd⟩ := hd
    constructor <;>
    · rintro ⟨l₀, h0, e⟩
      have h1 := (ih hd).1
      rw [e] at h1
      exact H d hd hl h0 (Nat.lt_of_not_le h1) (Or.inl e)
  | symm d ih => intro hd; exact ⟨(ih hd).2, (ih hd).1⟩
  | trans d₁ d₂ ih₁ ih₂ => intro hd; exact ⟨(ih₁ hd.1).1, (ih₂ hd.2).2⟩
  | sortDF l => intro hd; exact ⟨lt5 hd, lt5 hd⟩
  | defeqDF l dt d iht ih => intro hd; exact ih hd.2.2
  | beta l₁ l₂ dA dB db da ihA ihB ihb iha =>
    intro hd
    obtain ⟨_, _, _, _, hb, ha⟩ := hd
    exact ⟨id, fun h => (ihb hb).1 (Bad.of_inst (iha ha).1 h)⟩
  | eta l₁ l₂ dA dB df ihA ihB ihf => intro hd; exact ⟨id, (ihf hd.2.2.2.2).1⟩
  | proofIrrel dp d₁ d₂ ihp ih₁ ih₂ => intro hd; exact ⟨(ih₁ hd.2.2.1).1, (ih₂ hd.2.2.2).1⟩
  | zeta l₁ l₂ dA dv dr db ihA ihv ihr ihb => intro hd; exact ⟨id, (ihb hd.2.2.2.2.2).1⟩
  | eqIota l₁ l dA da dC dr ihA iha ihC ihr => intro hd; exact ⟨id, (ihr hd.2.2.2.2.2).1⟩
  | fstBeta l₁ l₂ dA dB da db ihA ihB iha ihb => intro hd; exact ⟨id, (iha hd.2.2.2.2.2.1).1⟩
  | sndBeta l₁ l₂ dA dB da db ihA ihB iha ihb => intro hd; exact ⟨id, (ihb hd.2.2.2.2.2.2).1⟩
  | sigEta l₁ l₂ dA dB dp ihA ihB ihp => intro hd; exact ⟨id, (ihp hd.2.2.2.2.2).1⟩
  | iotaZero l dC dz ds ihC ihz ihs => intro hd; exact ⟨id, (ihz hd.2.2.2.1).1⟩
  | iotaSucc l dC dz ds de ihC ihz ihs ihe =>
    intro hd
    obtain ⟨_, _, _, _, hs, he⟩ := hd
    exact ⟨id, fun h => (ihs hs).1 (Bad.of_inst2 (ihe he).1 id h)⟩
  | iotaInl l l' dA dB dC dc₁ dc₂ da ihA ihB ihC ih₁ ih₂ iha =>
    intro hd
    obtain ⟨_, _, _, _, _, _, h1, _, ha⟩ := hd
    exact ⟨id, fun h => (ih₁ h1).1 (Bad.of_inst (iha ha).1 h)⟩
  | iotaInr l l' dA dB dC dc₁ dc₂ db ihA ihB ihC ih₁ ih₂ ihb =>
    intro hd
    obtain ⟨_, _, _, _, _, _, _, h2, hb⟩ := hd
    exact ⟨id, fun h => (ih₂ h2).1 (Bad.of_inst (ihb hb).1 h)⟩
  | unitEta l d ih => intro hd; exact ⟨(ih hd.2.2).1, id⟩
  | appAnn l₁ l₂ dA dB d ihA ihB ih => intro hd; exact ⟨(ih hd.2.2.2.2).1, id⟩
  | lamAnn l₁ l₂ dA dB d ihA ihB ih => intro hd; exact ⟨(ih hd.2.2.2.2).1, id⟩
  | sumRecAnn l l' dA dB d ihA ihB ih => intro hd; exact ⟨(ih hd.2.2.2.2).1, id⟩
  | annCoh hx hy hs dx dy ihx ihy => intro hd; exact ⟨(ihx hd.1).1, (ihy hd.2).1⟩
  | annCohSig hx hy hs dx dy ihx ihy => intro hd; exact ⟨(ihx hd.1).1, (ihy hd.2).1⟩
  | annCohQ hx hy hs dx dy ihx ihy => intro hd; exact ⟨(ihx hd.1).1, (ihy hd.2).1⟩
  | wkDF l dA d ihA ih =>
    intro hd
    exact ⟨fun h => (ih hd.2.2).1 (Bad.of_wk h), fun h => (ih hd.2.2).2 (Bad.of_wk h)⟩
  | instDF da d iha ih =>
    intro hd
    exact ⟨fun h => (ih hd.2).1 (Bad.of_inst (iha hd.1).1 h), fun h => (ih hd.2).2 (Bad.of_inst (iha hd.1).1 h)⟩
  | @ctxConv n Γ l A₁ A₂ x y t dA d ihA ih =>
    intro hd
    obtain ⟨hl, hA, hd⟩ := hd
    have key : ∀ z, ¬ Bad 3 kv (Γ.snoc A₁) z → ¬ Bad 3 kv (Γ.snoc A₂) z := fun z hz h => by
      rcases Bad.of_ctx (A₁ := A₁) h with h | ⟨l₀, h0, e⟩
      · exact hz h
      · have h1 := (ihA hA).2
        rw [e] at h1
        exact H dA hA hl h0 (Nat.lt_of_not_le h1) (Or.inr e)
    exact ⟨key _ (ih hd).1, key _ (ih hd).2⟩
  | substDF σ dσ d ihσ ih =>
    intro hd
    obtain ⟨hσ, hd⟩ := hd
    exact ⟨fun h => (ih hd).1 (Bad.of_subst (fun i hi => absurd hi (ihσ i (hσ i)).1) h),
      fun h => (ih hd).2 (Bad.of_subst (fun i hi => absurd hi (ihσ i (hσ i)).1) h)⟩
  | _ => intro _; exact ⟨id, id⟩

/-- No subject of a bounded derivation is `Sort l` with `3 ≤ l`, or a variable whose type is such a
sort. -/
theorem noBad3 {n : Nat} {Γ : Ctx n} {e₁ e₂ t : Tm n} (d : Der Γ e₁ e₂ t) (hd : d.Bounded 5) :
    ¬ Bad 3 3 Γ e₁ ∧ ¬ Bad 3 3 Γ e₂ :=
  noBad_aux 3 (fun _ _ _ h1 h2 _ => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h2 h1)) d hd

/-- No subject of a bounded derivation is `Sort l` with `3 ≤ l`. -/
theorem subj_ne_sort {n : Nat} {Γ : Ctx n} {e₁ e₂ t : Tm n} (d : Der Γ e₁ e₂ t) (hd : d.Bounded 5) (l : Nat)
    (hl : 3 ≤ l) : e₁ ≠ .sort l ∧ e₂ ≠ .sort l :=
  ⟨fun e => (noBad3 d hd).1 (by rw [e]; exact hl), fun e => (noBad3 d hd).2 (by rw [e]; exact hl)⟩

theorem subj_ne_sort3 {n : Nat} {Γ : Ctx n} {e₁ e₂ t : Tm n} (d : Der Γ e₁ e₂ t) (hd : d.Bounded 5) :
    e₁ ≠ .sort 3 ∧ e₂ ≠ .sort 3 := subj_ne_sort d hd 3 (Nat.le_refl 3)

/-- No subject of a bounded derivation is a variable whose type is `Sort l` with `3 ≤ l`. -/
theorem subj_ne_var3 {n : Nat} {Γ : Ctx n} {e₁ e₂ t : Tm n} (d : Der Γ e₁ e₂ t) (hd : d.Bounded 5) (i : Fin n)
    (l : Nat) (hl : 3 ≤ l) (hi : Γ.get i = .sort l) : e₁ ≠ .var i ∧ e₂ ≠ .var i :=
  ⟨fun e => (noBad3 d hd).1 (by rw [e]; exact ⟨l, hl, hi⟩), fun e => (noBad3 d hd).2 (by rw [e]; exact ⟨l, hl, hi⟩)⟩

/-- A judgement of a bounded derivation with the subject `Sort 2` has the type `Sort 3`. -/
theorem sort2_type : ∀ {n : Nat} {Γ : Ctx n} {e₁ e₂ t : Tm n} (d : Der Γ e₁ e₂ t), d.Bounded 5 →
    (e₁ = .sort 2 → t = .sort 3) ∧ (e₂ = .sort 2 → t = .sort 3) := by
  intro n Γ e₁ e₂ t d
  induction d with
  | symm d ih => intro hd; exact ⟨(ih hd).2, (ih hd).1⟩
  | trans d₁ d₂ ih₁ ih₂ => intro hd; exact ⟨(ih₁ hd.1).1, (ih₂ hd.2).2⟩
  | sortDF l => intro _; exact ⟨fun e => by cases e; rfl, fun e => by cases e; rfl⟩
  | defeqDF l dt d iht ih =>
    intro hd
    obtain ⟨_, hdt, hd⟩ := hd
    exact ⟨fun e => absurd ((ih hd).1 e) (subj_ne_sort3 dt hdt).1,
      fun e => absurd ((ih hd).2 e) (subj_ne_sort3 dt hdt).1⟩
  | beta l₁ l₂ dA dB db da ihA ihB ihb iha =>
    intro hd
    obtain ⟨_, _, hA, hB, hb, ha⟩ := hd
    refine ⟨nofun, fun e => ?_⟩
    rcases inst_eq_sort e with e' | ⟨_, e'⟩
    · exact absurd ((ihb hb).1 e') (subj_ne_sort3 dB hB).1
    · exact absurd ((iha ha).1 e') (subj_ne_sort3 dA hA).1
  | eta l₁ l₂ dA dB df ihA ihB ihf =>
    intro hd
    exact ⟨nofun, fun e => absurd ((ihf hd.2.2.2.2).1 e) nofun⟩
  | proofIrrel dp d₁ d₂ ihp ih₁ ih₂ =>
    intro hd
    obtain ⟨_, hp, h1, h2⟩ := hd
    exact ⟨fun e => absurd ((ih₁ h1).1 e) (subj_ne_sort3 dp hp).1,
      fun e => absurd ((ih₂ h2).1 e) (subj_ne_sort3 dp hp).1⟩
  | zeta l₁ l₂ dA dv dr db ihA ihv ihr ihb =>
    intro hd
    obtain ⟨_, _, _, _, hr, hb⟩ := hd
    exact ⟨nofun, fun e => absurd ((ihb hb).1 e) (subj_ne_sort3 dr hr).1⟩
  | eqIota l₁ l dA da dC dr ihA iha ihC ihr =>
    intro hd
    obtain ⟨_, _, _, ha, hC, hr⟩ := hd
    refine ⟨nofun, fun e => ?_⟩
    rcases inst2_eq_sort ((ihr hr).1 e) with e' | e' | e'
    · exact absurd e' (subj_ne_sort3 dC hC).1
    · exact absurd e' (subj_ne_sort3 da ha).1
    · cases e'
  | fstBeta l₁ l₂ dA dB da db ihA ihB iha ihb =>
    intro hd
    obtain ⟨_, _, _, hA, _, ha, _⟩ := hd
    exact ⟨nofun, fun e => absurd ((iha ha).1 e) (subj_ne_sort3 dA hA).1⟩
  | sndBeta l₁ l₂ dA dB da db ihA ihB iha ihb =>
    intro hd
    obtain ⟨_, _, _, _, hB, ha, hb⟩ := hd
    refine ⟨nofun, fun e => ?_⟩
    rcases inst_eq_sort ((ihb hb).1 e) with e' | ⟨_, e'⟩
    · exact absurd e' (subj_ne_sort3 dB hB).1
    · exact absurd e' (subj_ne_sort3 da ha).1
  | sigEta l₁ l₂ dA dB dp ihA ihB ihp =>
    intro hd
    exact ⟨nofun, fun e => absurd ((ihp hd.2.2.2.2.2).1 e) nofun⟩
  | iotaZero l dC dz ds ihC ihz ihs =>
    intro hd
    obtain ⟨_, _, hC, hz, _⟩ := hd
    refine ⟨nofun, fun e => ?_⟩
    rcases inst_eq_sort ((ihz hz).1 e) with e' | ⟨_, e'⟩
    · exact absurd e' (subj_ne_sort3 dC hC).1
    · cases e'
  | iotaSucc l dC dz ds de ihC ihz ihs ihe =>
    intro hd
    obtain ⟨_, _, hC, _, hs, he⟩ := hd
    refine ⟨nofun, fun e => ?_⟩
    rcases inst2_eq_sort e with e' | e' | e'
    · exact absurd (instSucc_eq_sort ((ihs hs).1 e')) (subj_ne_sort3 dC hC).1
    · exact absurd ((ihe he).1 e') nofun
    · cases e'
  | iotaInl l l' dA dB dC dc₁ dc₂ da ihA ihB ihC ih₁ ih₂ iha =>
    intro hd
    obtain ⟨_, _, _, hA, _, hC, h1, _, ha⟩ := hd
    refine ⟨nofun, fun e => ?_⟩
    rcases inst_eq_sort e with e' | ⟨_, e'⟩
    · exact absurd (instInl_eq_sort ((ih₁ h1).1 e')) (subj_ne_sort3 dC hC).1
    · exact absurd ((iha ha).1 e') (subj_ne_sort3 dA hA).1
  | iotaInr l l' dA dB dC dc₁ dc₂ db ihA ihB ihC ih₁ ih₂ ihb =>
    intro hd
    obtain ⟨_, _, _, _, hB, hC, _, h2, hb⟩ := hd
    refine ⟨nofun, fun e => ?_⟩
    rcases inst_eq_sort e with e' | ⟨_, e'⟩
    · exact absurd (instInr_eq_sort ((ih₂ h2).1 e')) (subj_ne_sort3 dC hC).1
    · exact absurd ((ihb hb).1 e') (subj_ne_sort3 dB hB).1
  | unitEta l d ih =>
    intro hd
    exact ⟨fun e => absurd ((ih hd.2.2).1 e) nofun, nofun⟩
  | appAnn l₁ l₂ dA dB d ihA ihB ih => intro hd; exact ⟨(ih hd.2.2.2.2).1, nofun⟩
  | lamAnn l₁ l₂ dA dB d ihA ihB ih => intro hd; exact ⟨(ih hd.2.2.2.2).1, nofun⟩
  | sumRecAnn l l' dA dB d ihA ihB ih => intro hd; exact ⟨(ih hd.2.2.2.2).1, nofun⟩
  | annCoh hx hy hs dx dy ihx ihy => intro hd; exact ⟨(ihx hd.1).1, (ihy hd.2).1⟩
  | annCohSig hx hy hs dx dy ihx ihy => intro hd; exact ⟨(ihx hd.1).1, (ihy hd.2).1⟩
  | annCohQ hx hy hs dx dy ihx ihy => intro hd; exact ⟨(ihx hd.1).1, (ihy hd.2).1⟩
  | wkDF l dA d ihA ih =>
    intro hd
    exact ⟨fun e => by rw [(ih hd.2.2).1 (ren_eq_sort e)]; rfl, fun e => by rw [(ih hd.2.2).2 (ren_eq_sort e)]; rfl⟩
  | instDF da d iha ih =>
    intro hd
    obtain ⟨ha, hd⟩ := hd
    constructor
    · intro e
      rcases inst_eq_sort e with e' | ⟨e1, e2⟩
      · rw [(ih hd).1 e']; rfl
      · exfalso
        apply (noBad3 d hd).1
        rw [e1]
        refine ⟨3, Nat.le_refl 3, ?_⟩
        show Tm.wk _ = _
        rw [(iha ha).1 e2]
        rfl
    · intro e
      rcases inst_eq_sort e with e' | ⟨e1, e2⟩
      · rw [(ih hd).2 e']; rfl
      · exfalso
        apply (noBad3 d hd).2
        rw [e1]
        refine ⟨3, Nat.le_refl 3, ?_⟩
        show Tm.wk _ = _
        rw [(iha ha).1 e2]
        rfl
  | ctxConv l dA d ihA ih => intro hd; exact ih hd.2.2
  | substDF σ dσ d ihσ ih =>
    intro hd
    obtain ⟨hσ, hd⟩ := hd
    have key : ∀ i, σ i = .sort 2 → ¬ Bad 3 3 _ (.var i) → False := fun i e2 hb => by
      rcases subst_eq_sort ((ihσ i (hσ i)).1 e2) with e3 | ⟨k, _, e4⟩
      · exact hb ⟨3, Nat.le_refl 3, e3⟩
      · exact absurd e4 (subj_ne_sort3 (dσ k) (hσ k)).1
    constructor
    · intro e
      rcases subst_eq_sort e with e' | ⟨i, e1, e2⟩
      · rw [(ih hd).1 e']; rfl
      · exact False.elim (key i e2 (e1 ▸ (noBad3 d hd).1))
    · intro e
      rcases subst_eq_sort e with e' | ⟨i, e1, e2⟩
      · rw [(ih hd).2 e']; rfl
      · exact False.elim (key i e2 (e1 ▸ (noBad3 d hd).2))
  | _ => intro _; exact ⟨nofun, nofun⟩

/-- A subject of a bounded derivation whose type is not `Sort 3` is not `Sort 2`. -/
theorem not_s2 {n : Nat} {Γ : Ctx n} {e₁ e₂ t : Tm n} (d : Der Γ e₁ e₂ t) (hd : d.Bounded 5) (ht : t ≠ .sort 3) :
    e₁ ≠ .sort 2 ∧ e₂ ≠ .sort 2 :=
  ⟨fun e => ht ((sort2_type d hd).1 e), fun e => ht ((sort2_type d hd).2 e)⟩

/-- No subject of a bounded derivation is `Sort l` with `3 ≤ l`, or a variable of type `Sort l` with
`2 ≤ l`. -/
theorem noBad2 {n : Nat} {Γ : Ctx n} {e₁ e₂ t : Tm n} (d : Der Γ e₁ e₂ t) (hd : d.Bounded 5) :
    ¬ Bad 3 2 Γ e₁ ∧ ¬ Bad 3 2 Γ e₂ :=
  noBad_aux 2 (fun {_ _ _ _ l _} d hd hl' h1 h2 h => by
    have e : l = 2 := Nat.le_antisymm (Nat.le_of_lt_succ h2) h1
    subst e
    rcases h with h | h
    · exact sort_ne3 hl' ((sort2_type d hd).1 h)
    · exact sort_ne3 hl' ((sort2_type d hd).2 h)) d hd

/-- No subject of a bounded derivation is a variable of type `Sort 2`. -/
theorem subj_ne_var2 {n : Nat} {Γ : Ctx n} {e₁ e₂ t : Tm n} (d : Der Γ e₁ e₂ t) (hd : d.Bounded 5) (i : Fin n)
    (hi : Γ.get i = .sort 2) : e₁ ≠ .var i ∧ e₂ ≠ .var i :=
  ⟨fun e => (noBad2 d hd).1 (by rw [e]; exact ⟨2, Nat.le_refl 2, hi⟩),
    fun e => (noBad2 d hd).2 (by rw [e]; exact ⟨2, Nat.le_refl 2, hi⟩)⟩

/-- The subjects are not `Sort l` with `4 ≤ l`, nor variables of type `Sort l` with `3 ≤ l`. -/
theorem subj_ok {n : Nat} {Γ : Ctx n} {e₁ e₂ t : Tm n} (d : Der Γ e₁ e₂ t) (hd : d.Bounded 5) :
    ¬ Bad 4 3 Γ e₁ ∧ ¬ Bad 4 3 Γ e₂ :=
  ⟨fun h => (noBad3 d hd).1 h.mono, fun h => (noBad3 d hd).2 h.mono⟩

/-- The type of a judgement of a bounded derivation is not `Sort l` with `4 ≤ l`, nor a variable whose type
is `Sort l` with `3 ≤ l`. -/
theorem type_ok : ∀ {n : Nat} {Γ : Ctx n} {e₁ e₂ t : Tm n} (d : Der Γ e₁ e₂ t), d.Bounded 5 → ¬ Bad 4 3 Γ t := by
  intro n Γ e₁ e₂ t d
  induction d with
  | var i l d ih => intro hd; exact (subj_ok d hd.2).1
  | symm d ih => intro hd; exact ih hd
  | trans d₁ d₂ ih₁ ih₂ => intro hd; exact ih₁ hd.1
  | sortDF l => intro hd; exact fun h => lt5 hd (Nat.le_of_succ_le_succ h)
  | piDF l₁ l₂ dA dB₁ dB₂ ihA ih₁ ih₂ => intro hd; exact imax_lt hd.1 hd.2.1
  | appDF l₁ l₂ dA dB df da ihA ihB ihf iha =>
    intro hd
    obtain ⟨_, _, _, hB, _, ha⟩ := hd
    exact fun h => (subj_ok dB hB).1 (Bad.of_inst (subj_ok da ha).1 h)
  | defeqDF l dt d iht ih => intro hd; exact (subj_ok dt hd.2.1).2
  | beta l₁ l₂ dA dB db da ihA ihB ihb iha =>
    intro hd
    obtain ⟨_, _, _, hB, _, ha⟩ := hd
    exact fun h => (subj_ok dB hB).1 (Bad.of_inst (subj_ok da ha).1 h)
  | proofIrrel dp d₁ d₂ ihp ih₁ ih₂ => intro hd; exact (subj_ok dp hd.2.1).1
  | zeta l₁ l₂ dA dv dr db ihA ihv ihr ihb => intro hd; exact (subj_ok dr hd.2.2.2.2.1).1
  | eqDF l dA da db ihA iha ihb => intro _; exact Nat.not_succ_le_zero _
  | eqRecDF l₁ l dA da dC dr db dp ihA iha ihC ihr ihb ihp =>
    intro hd
    obtain ⟨_, _, _, _, hC, _, hb, hp⟩ := hd
    exact fun h => (subj_ok dC hC).1 (Bad.of_inst2 (subj_ok db hb).1 (subj_ok dp hp).1 h)
  | eqIota l₁ l dA da dC dr ihA iha ihC ihr =>
    intro hd
    obtain ⟨_, _, _, ha, hC, _⟩ := hd
    exact fun h => (subj_ok dC hC).1 (Bad.of_inst2 (subj_ok da ha).1 id h)
  | sigDF l₁ l₂ dA dB₁ dB₂ ihA ih₁ ih₂ => intro hd; exact max_lt hd.1 hd.2.1
  | fstDF l₁ l₂ dA dB dp ihA ihB ihp => intro hd; exact (subj_ok dA hd.2.2.2.1).1
  | sndDF l₁ l₂ dA dB dp ihA ihB ihp =>
    intro hd
    exact fun h => (subj_ok dB hd.2.2.2.2.1).1 (Bad.of_inst id h)
  | fstBeta l₁ l₂ dA dB da db ihA ihB iha ihb => intro hd; exact (subj_ok dA hd.2.2.2.1).1
  | sndBeta l₁ l₂ dA dB da db ihA ihB iha ihb =>
    intro hd
    obtain ⟨_, _, _, _, hB, ha, _⟩ := hd
    exact fun h => (subj_ok dB hB).1 (Bad.of_inst (subj_ok da ha).1 h)
  | quotDF l dA dr ihA ihr => intro hd; exact fun h => lt5 hd.1 (Nat.le_trans (by decide) h)
  | quotLiftDF l l₂ dA dr dB df dh dq ihA ihr ihB ihf ihh ihq => intro hd; exact (subj_ok dB hd.2.2.2.2.2.1).1
  | quotIndDF l dA dr dβ dh dq ihA ihr ihβ ihh ihq =>
    intro hd
    obtain ⟨_, _, _, _, hβ, _, hq⟩ := hd
    exact fun h => (subj_ok dβ hβ).1 (Bad.of_inst (subj_ok dq hq).1 h)
  | quotLiftIota l l₂ dA dr dB df dh da ihA ihr ihB ihf ihh iha => intro hd; exact (subj_ok dB hd.2.2.2.2.2.1).1
  | natDF => intro _; exact fun h => absurd h (by decide : ¬ 4 ≤ 1)
  | recDF l dC dz ds de ihC ihz ihs ihe =>
    intro hd
    obtain ⟨_, _, hC, _, _, he⟩ := hd
    exact fun h => (subj_ok dC hC).1 (Bad.of_inst (subj_ok de he).1 h)
  | iotaZero l dC dz ds ihC ihz ihs =>
    intro hd
    exact fun h => (subj_ok dC hd.2.2.1).1 (Bad.of_inst id h)
  | iotaSucc l dC dz ds de ihC ihz ihs ihe =>
    intro hd
    exact fun h => (subj_ok dC hd.2.2.1).1 (Bad.of_inst id h)
  | sumDF l dA dB ihA ihB => intro hd; exact fun h => lt5 hd.2.1 (Nat.le_trans (by decide) h)
  | sumRecDF l l' dA dB dC dc₁ dc₂ de ihA ihB ihC ih₁ ih₂ ihe =>
    intro hd
    obtain ⟨_, _, _, _, _, hC, _, _, he⟩ := hd
    exact fun h => (subj_ok dC hC).1 (Bad.of_inst (subj_ok de he).1 h)
  | iotaInl l l' dA dB dC dc₁ dc₂ da ihA ihB ihC ih₁ ih₂ iha =>
    intro hd
    exact fun h => (subj_ok dC hd.2.2.2.2.2.1).1 (Bad.of_inst id h)
  | iotaInr l l' dA dB dC dc₁ dc₂ db ihA ihB ihC ih₁ ih₂ ihb =>
    intro hd
    exact fun h => (subj_ok dC hd.2.2.2.2.2.1).1 (Bad.of_inst id h)
  | unitDF l => intro hd; exact fun h => lt5 hd.2 (Nat.le_trans (by decide) h)
  | appAnn l₁ l₂ dA dB d ihA ihB ih => intro hd; exact ih hd.2.2.2.2
  | lamAnn l₁ l₂ dA dB d ihA ihB ih => intro hd; exact ih hd.2.2.2.2
  | sumRecAnn l l' dA dB d ihA ihB ih => intro hd; exact ih hd.2.2.2.2
  | annCoh hx hy hs dx dy ihx ihy => intro hd; exact ihx hd.1
  | annCohSig hx hy hs dx dy ihx ihy => intro hd; exact ihx hd.1
  | annCohQ hx hy hs dx dy ihx ihy => intro hd; exact ihx hd.1
  | wkDF l dA d ihA ih => intro hd; exact fun h => ih hd.2.2 (Bad.of_wk h)
  | instDF da d iha ih => intro hd; exact fun h => ih hd.2 (Bad.of_inst (subj_ok da hd.1).1 h)
  | @ctxConv n Γ l A₁ A₂ x y t dA d ihA ih =>
    intro hd
    obtain ⟨_, hA, hd⟩ := hd
    intro h
    rcases Bad.of_ctx (A₁ := A₁) h with h | ⟨l₀, h0, e⟩
    · exact ih hd h
    · exact (subj_ne_sort dA hA l₀ h0).2 e
  | substDF σ dσ d ihσ ih =>
    intro hd
    obtain ⟨hσ, hd⟩ := hd
    exact fun h => ih hd (Bad.of_subst (fun i hi => absurd hi (subj_ok (dσ i) (hσ i)).1) h)
  | _ => intro _; exact id

/-- The type of a variable that is a subject of a bounded derivation is not `Sort l` with `3 ≤ l`, nor a variable
whose type is such a sort. -/
theorem var_type_ok : ∀ {n : Nat} {Γ : Ctx n} {e₁ e₂ t : Tm n} (d : Der Γ e₁ e₂ t), d.Bounded 5 →
    (∀ i, e₁ = .var i → ¬ Bad 3 3 Γ (Γ.get i)) ∧ (∀ i, e₂ = .var i → ¬ Bad 3 3 Γ (Γ.get i)) := by
  intro n Γ e₁ e₂ t d
  induction d with
  | @var n Γ i l d ih =>
    intro hd
    have key : ∀ j, Tm.var i = .var j → ¬ Bad 3 3 Γ (Γ.get j) := fun j e => by
      cases e
      exact (noBad3 d hd.2).1
    exact ⟨key, key⟩
  | symm d ih => intro hd; exact ⟨(ih hd).2, (ih hd).1⟩
  | trans d₁ d₂ ih₁ ih₂ => intro hd; exact ⟨(ih₁ hd.1).1, (ih₂ hd.2).2⟩
  | defeqDF l dt d iht ih => intro hd; exact ih hd.2.2
  | beta l₁ l₂ dA dB db da ihA ihB ihb iha =>
    intro hd
    obtain ⟨_, _, _, _, hb, ha⟩ := hd
    refine ⟨(fun _ h => nomatch h), fun j e => ?_⟩
    rcases inst_eq_var e with e' | ⟨_, e'⟩
    · exact fun hbad => (ihb hb).1 _ e' (Bad.to_wk hbad)
    · exact (iha ha).1 j e'
  | eta l₁ l₂ dA dB df ihA ihB ihf => intro hd; exact ⟨(fun _ h => nomatch h), (ihf hd.2.2.2.2).1⟩
  | proofIrrel dp d₁ d₂ ihp ih₁ ih₂ => intro hd; exact ⟨(ih₁ hd.2.2.1).1, (ih₂ hd.2.2.2).1⟩
  | zeta l₁ l₂ dA dv dr db ihA ihv ihr ihb => intro hd; exact ⟨(fun _ h => nomatch h), (ihb hd.2.2.2.2.2).1⟩
  | eqIota l₁ l dA da dC dr ihA iha ihC ihr => intro hd; exact ⟨(fun _ h => nomatch h), (ihr hd.2.2.2.2.2).1⟩
  | fstBeta l₁ l₂ dA dB da db ihA ihB iha ihb =>
    intro hd; exact ⟨(fun _ h => nomatch h), (iha hd.2.2.2.2.2.1).1⟩
  | sndBeta l₁ l₂ dA dB da db ihA ihB iha ihb =>
    intro hd; exact ⟨(fun _ h => nomatch h), (ihb hd.2.2.2.2.2.2).1⟩
  | sigEta l₁ l₂ dA dB dp ihA ihB ihp => intro hd; exact ⟨(fun _ h => nomatch h), (ihp hd.2.2.2.2.2).1⟩
  | iotaZero l dC dz ds ihC ihz ihs => intro hd; exact ⟨(fun _ h => nomatch h), (ihz hd.2.2.2.1).1⟩
  | iotaSucc l dC dz ds de ihC ihz ihs ihe =>
    intro hd
    obtain ⟨_, _, _, _, hs, he⟩ := hd
    refine ⟨(fun _ h => nomatch h), fun j e => ?_⟩
    rcases inst2_eq_var e with e' | ⟨_, e'⟩ | ⟨_, e'⟩
    · exact fun hbad => (ihs hs).1 _ e' (Bad.to_wk (Bad.to_wk hbad))
    · exact (ihe he).1 j e'
    · cases e'
  | iotaInl l l' dA dB dC dc₁ dc₂ da ihA ihB ihC ih₁ ih₂ iha =>
    intro hd
    obtain ⟨_, _, _, _, _, _, h1, _, ha⟩ := hd
    refine ⟨(fun _ h => nomatch h), fun j e => ?_⟩
    rcases inst_eq_var e with e' | ⟨_, e'⟩
    · exact fun hbad => (ih₁ h1).1 _ e' (Bad.to_wk hbad)
    · exact (iha ha).1 j e'
  | iotaInr l l' dA dB dC dc₁ dc₂ db ihA ihB ihC ih₁ ih₂ ihb =>
    intro hd
    obtain ⟨_, _, _, _, _, _, _, h2, hb⟩ := hd
    refine ⟨(fun _ h => nomatch h), fun j e => ?_⟩
    rcases inst_eq_var e with e' | ⟨_, e'⟩
    · exact fun hbad => (ih₂ h2).1 _ e' (Bad.to_wk hbad)
    · exact (ihb hb).1 j e'
  | unitEta l d ih => intro hd; exact ⟨(ih hd.2.2).1, (fun _ h => nomatch h)⟩
  | appAnn l₁ l₂ dA dB d ihA ihB ih => intro hd; exact ⟨(ih hd.2.2.2.2).1, (fun _ h => nomatch h)⟩
  | lamAnn l₁ l₂ dA dB d ihA ihB ih => intro hd; exact ⟨(ih hd.2.2.2.2).1, (fun _ h => nomatch h)⟩
  | sumRecAnn l l' dA dB d ihA ihB ih => intro hd; exact ⟨(ih hd.2.2.2.2).1, (fun _ h => nomatch h)⟩
  | annCoh hx hy hs dx dy ihx ihy => intro hd; exact ⟨(ihx hd.1).1, (ihy hd.2).1⟩
  | annCohSig hx hy hs dx dy ihx ihy => intro hd; exact ⟨(ihx hd.1).1, (ihy hd.2).1⟩
  | annCohQ hx hy hs dx dy ihx ihy => intro hd; exact ⟨(ihx hd.1).1, (ihy hd.2).1⟩
  | @wkDF n Γ l A x y t dA d ihA ih =>
    intro hd
    have key : ∀ z : Tm n, (∀ i, z = .var i → ¬ Bad 3 3 Γ (Γ.get i)) →
        ∀ j, z.wk = .var j → ¬ Bad 3 3 (Γ.snoc A) ((Γ.snoc A).get j) := fun z hz j e hbad => by
      obtain ⟨i, e1, rfl⟩ := wk_eq_var e
      exact hz i e1 (Bad.of_wk (x := Γ.get i) hbad)
    exact ⟨key _ (ih hd.2.2).1, key _ (ih hd.2.2).2⟩
  | @instDF n Γ A a x y t da d iha ih =>
    intro hd
    have key : ∀ z : Tm (n + 1), (∀ i, z = .var i → ¬ Bad 3 3 (Γ.snoc A) ((Γ.snoc A).get i)) →
        ∀ j, z.inst a = .var j → ¬ Bad 3 3 Γ (Γ.get j) := fun z hz j e => by
      rcases inst_eq_var e with e' | ⟨_, e'⟩
      · exact fun hbad => hz _ e' (Bad.to_wk (A := A) hbad)
      · exact (iha hd.1).1 j e'
    exact ⟨key _ (ih hd.2).1, key _ (ih hd.2).2⟩
  | @ctxConv n Γ l A₁ A₂ x y t dA d ihA ih =>
    intro hd
    obtain ⟨_, hA, hd⟩ := hd
    have key : ∀ z : Tm (n + 1), (∀ j, z = .var j → ¬ Bad 3 3 (Γ.snoc A₁) ((Γ.snoc A₁).get j)) →
        ∀ j, z = .var j → ¬ Bad 3 3 (Γ.snoc A₂) ((Γ.snoc A₂).get j) := fun z hz j e hbad => by
      rcases fin_cases j with rfl | ⟨k, rfl⟩
      · exact (noBad3 dA hA).2 (Bad.of_wk (x := A₂) hbad)
      · exact hz _ e (Bad.to_wk (A := A₁) (Bad.of_wk (x := Γ.get k) hbad))
    exact ⟨key _ (ih hd).1, key _ (ih hd).2⟩
  | substDF σ dσ d ihσ ih =>
    intro hd
    obtain ⟨hσ, hd⟩ := hd
    exact ⟨fun j e => by obtain ⟨i, _, e2⟩ := subst_eq_var e; exact (ihσ i (hσ i)).1 j e2,
      fun j e => by obtain ⟨i, _, e2⟩ := subst_eq_var e; exact (ihσ i (hσ i)).1 j e2⟩
  | _ => intro _; exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩

/-- A judgement of a bounded derivation whose subject has a former of level `2` at its head has the type
`Sort 2`. -/
theorem l2_type : ∀ {n : Nat} {Γ : Ctx n} {e₁ e₂ t : Tm n} (d : Der Γ e₁ e₂ t), d.Bounded 5 →
    (L2 e₁ → t = .sort 2) ∧ (L2 e₂ → t = .sort 2) := by
  intro n Γ e₁ e₂ t d
  induction d with
  | symm d ih => intro hd; exact ⟨(ih hd).2, (ih hd).1⟩
  | trans d₁ d₂ ih₁ ih₂ => intro hd; exact ⟨(ih₁ hd.1).1, (ih₂ hd.2).2⟩
  | sortDF l =>
    intro _
    exact ⟨fun (h : l = 1) => by rw [h], fun (h : l = 1) => by rw [h]⟩
  | piDF l₁ l₂ dA dB₁ dB₂ ihA ih₁ ih₂ =>
    intro _
    exact ⟨fun (h : TypeTheory.imax l₁ l₂ = 2) => by rw [h], fun (h : TypeTheory.imax l₁ l₂ = 2) => by rw [h]⟩
  | sigDF l₁ l₂ dA dB₁ dB₂ ihA ih₁ ih₂ =>
    intro _
    exact ⟨fun (h : max 1 (max l₁ l₂) = 2) => by rw [h], fun (h : max 1 (max l₁ l₂) = 2) => by rw [h]⟩
  | quotDF l dA dr ihA ihr =>
    intro _
    exact ⟨fun (h : l = 2) => by rw [h], fun (h : l = 2) => by rw [h]⟩
  | sumDF l dA dB ihA ihB =>
    intro _
    exact ⟨fun (h : l = 2) => by rw [h], fun (h : l = 2) => by rw [h]⟩
  | unitDF l =>
    intro _
    exact ⟨fun (h : l = 2) => by rw [h], fun (h : l = 2) => by rw [h]⟩
  | defeqDF l dt d iht ih =>
    intro hd
    obtain ⟨hl, hdt, hd⟩ := hd
    exact ⟨fun h => absurd ((ih hd).1 h) (not_s2 dt hdt (sort_ne3 hl)).1,
      fun h => absurd ((ih hd).2 h) (not_s2 dt hdt (sort_ne3 hl)).1⟩
  | beta l₁ l₂ dA dB db da ihA ihB ihb iha =>
    intro hd
    obtain ⟨h1, h2, hA, hB, hb, ha⟩ := hd
    refine ⟨False.elim, fun h => ?_⟩
    rcases L2.of_inst h with h' | ⟨_, h'⟩
    · exact absurd ((ihb hb).1 h') (not_s2 dB hB (sort_ne3 h2)).1
    · exact absurd ((iha ha).1 h') (not_s2 dA hA (sort_ne3 h1)).1
  | eta l₁ l₂ dA dB df ihA ihB ihf =>
    intro hd
    exact ⟨False.elim, fun h => by cases (ihf hd.2.2.2.2).1 h⟩
  | proofIrrel dp d₁ d₂ ihp ih₁ ih₂ =>
    intro hd
    obtain ⟨h0, hp, h1, h2⟩ := hd
    exact ⟨fun h => absurd ((ih₁ h1).1 h) (not_s2 dp hp (sort_ne3 (l := 0) h0)).1,
      fun h => absurd ((ih₂ h2).1 h) (not_s2 dp hp (sort_ne3 (l := 0) h0)).1⟩
  | zeta l₁ l₂ dA dv dr db ihA ihv ihr ihb =>
    intro hd
    obtain ⟨_, h2, _, _, hr, hb⟩ := hd
    exact ⟨False.elim, fun h => absurd ((ihb hb).1 h) (not_s2 dr hr (sort_ne3 h2)).1⟩
  | eqIota l₁ l dA da dC dr ihA iha ihC ihr =>
    intro hd
    obtain ⟨_, hl, hA, ha, hC, hr⟩ := hd
    refine ⟨False.elim, fun h => ?_⟩
    rcases inst2_eq_sort ((ihr hr).1 h) with e | e | e
    · exact absurd e (not_s2 dC hC (sort_ne3 hl)).1
    · exact absurd e (not_s2 da ha (subj_ne_sort3 dA hA).1).1
    · cases e
  | fstBeta l₁ l₂ dA dB da db ihA ihB iha ihb =>
    intro hd
    obtain ⟨h1, _, _, hA, _, ha, _⟩ := hd
    exact ⟨False.elim, fun h => absurd ((iha ha).1 h) (not_s2 dA hA (sort_ne3 h1)).1⟩
  | sndBeta l₁ l₂ dA dB da db ihA ihB iha ihb =>
    intro hd
    obtain ⟨_, h2, _, hA, hB, ha, hb⟩ := hd
    refine ⟨False.elim, fun h => ?_⟩
    rcases inst_eq_sort ((ihb hb).1 h) with e | ⟨_, e⟩
    · exact absurd e (not_s2 dB hB (sort_ne3 h2)).1
    · exact absurd e (not_s2 da ha (subj_ne_sort3 dA hA).1).1
  | sigEta l₁ l₂ dA dB dp ihA ihB ihp =>
    intro hd
    exact ⟨False.elim, fun h => by cases (ihp hd.2.2.2.2.2).1 h⟩
  | iotaZero l dC dz ds ihC ihz ihs =>
    intro hd
    obtain ⟨_, hl, hC, hz, _⟩ := hd
    refine ⟨False.elim, fun h => ?_⟩
    rcases inst_eq_sort ((ihz hz).1 h) with e | ⟨_, e⟩
    · exact absurd e (not_s2 dC hC (sort_ne3 hl)).1
    · cases e
  | iotaSucc l dC dz ds de ihC ihz ihs ihe =>
    intro hd
    obtain ⟨_, hl, hC, _, hs, he⟩ := hd
    refine ⟨False.elim, fun h => ?_⟩
    rcases L2.of_inst2 h with h' | h' | h'
    · exact absurd (instSucc_eq_sort ((ihs hs).1 h')) (not_s2 dC hC (sort_ne3 hl)).1
    · cases (ihe he).1 h'
    · exact False.elim h'
  | iotaInl l l' dA dB dC dc₁ dc₂ da ihA ihB ihC ih₁ ih₂ iha =>
    intro hd
    obtain ⟨_, hl, hl', hA, _, hC, h1, _, ha⟩ := hd
    refine ⟨False.elim, fun h => ?_⟩
    rcases L2.of_inst h with h' | ⟨_, h'⟩
    · exact absurd (instInl_eq_sort ((ih₁ h1).1 h')) (not_s2 dC hC (sort_ne3 hl')).1
    · exact absurd ((iha ha).1 h') (not_s2 dA hA (sort_ne3 hl)).1
  | iotaInr l l' dA dB dC dc₁ dc₂ db ihA ihB ihC ih₁ ih₂ ihb =>
    intro hd
    obtain ⟨_, hl, hl', _, hB, hC, _, h2, hb⟩ := hd
    refine ⟨False.elim, fun h => ?_⟩
    rcases L2.of_inst h with h' | ⟨_, h'⟩
    · exact absurd (instInr_eq_sort ((ih₂ h2).1 h')) (not_s2 dC hC (sort_ne3 hl')).1
    · exact absurd ((ihb hb).1 h') (not_s2 dB hB (sort_ne3 hl)).1
  | unitEta l d ih =>
    intro hd
    exact ⟨(fun h => nomatch (ih hd.2.2).1 h), False.elim⟩
  | appAnn l₁ l₂ dA dB d ihA ihB ih => intro hd; exact ⟨(ih hd.2.2.2.2).1, False.elim⟩
  | lamAnn l₁ l₂ dA dB d ihA ihB ih => intro hd; exact ⟨(ih hd.2.2.2.2).1, False.elim⟩
  | sumRecAnn l l' dA dB d ihA ihB ih => intro hd; exact ⟨(ih hd.2.2.2.2).1, False.elim⟩
  | annCoh hx hy hs dx dy ihx ihy => intro hd; exact ⟨(ihx hd.1).1, (ihy hd.2).1⟩
  | annCohSig hx hy hs dx dy ihx ihy => intro hd; exact ⟨(ihx hd.1).1, (ihy hd.2).1⟩
  | annCohQ hx hy hs dx dy ihx ihy => intro hd; exact ⟨(ihx hd.1).1, (ihy hd.2).1⟩
  | wkDF l dA d ihA ih =>
    intro hd
    exact ⟨fun h => by rw [(ih hd.2.2).1 (L2.of_ren h)]; rfl, fun h => by rw [(ih hd.2.2).2 (L2.of_ren h)]; rfl⟩
  | instDF da d iha ih =>
    intro hd
    obtain ⟨ha, hd⟩ := hd
    constructor
    · intro h
      rcases L2.of_inst h with h' | ⟨e1, h'⟩
      · rw [(ih hd).1 h']; rfl
      · exfalso
        apply (noBad2 d hd).1
        rw [e1]
        refine ⟨2, Nat.le_refl 2, ?_⟩
        show Tm.wk _ = _
        rw [(iha ha).1 h']
        rfl
    · intro h
      rcases L2.of_inst h with h' | ⟨e1, h'⟩
      · rw [(ih hd).2 h']; rfl
      · exfalso
        apply (noBad2 d hd).2
        rw [e1]
        refine ⟨2, Nat.le_refl 2, ?_⟩
        show Tm.wk _ = _
        rw [(iha ha).1 h']
        rfl
  | ctxConv l dA d ihA ih => intro hd; exact ih hd.2.2
  | @substDF n m Γ Δ σ x y t dσ d ihσ ih =>
    intro hd
    obtain ⟨hσ, hd⟩ := hd
    have key : ∀ i, L2 (σ i) → ¬ Bad 3 2 Γ (.var i) → ¬ Bad 3 3 Γ (Γ.get i) → False := fun i h' hb hv => by
      rcases subst_eq_sort ((ihσ i (hσ i)).1 h') with e3 | ⟨k, e3, e4⟩
      · exact hb ⟨2, Nat.le_refl 2, e3⟩
      · rcases subst_eq_sort ((sort2_type (dσ k) (hσ k)).1 e4) with e5 | ⟨k', _, e6⟩
        · apply hv
          rw [e3]
          exact ⟨3, Nat.le_refl 3, e5⟩
        · exact (subj_ne_sort3 (dσ k') (hσ k')).1 e6
    constructor
    · intro h
      rcases L2.of_subst h with h' | ⟨i, e1, h'⟩
      · rw [(ih hd).1 h']; rfl
      · exact False.elim (key i h' (e1 ▸ (noBad2 d hd).1) ((var_type_ok d hd).1 i e1))
    · intro h
      rcases L2.of_subst h with h' | ⟨i, e1, h'⟩
      · rw [(ih hd).2 h']; rfl
      · exact False.elim (key i h' (e1 ▸ (noBad2 d hd).2) ((var_type_ok d hd).2 i e1))
  | _ => intro _; exact ⟨False.elim, False.elim⟩

/-- A type of `Sort l` with `l ≠ 2` (in a bounded derivation) has no former of level `2` at its head. -/
theorem not_l2_of_small {n : Nat} {Γ : Ctx n} {e₁ e₂ : Tm n} {l : Nat} (d : Der Γ e₁ e₂ (.sort l))
    (hd : d.Bounded 5) (hl : l ≠ 2) : ¬ L2 e₁ ∧ ¬ L2 e₂ :=
  ⟨fun h => hl (by have e := (l2_type d hd).1 h; injection e),
    fun h => hl (by have e := (l2_type d hd).2 h; injection e)⟩

/-- In a bounded derivation, the subjects of a judgement of type `Sort 2` are hereditary formers with the
same shape. -/
theorem shape_aux : ∀ {n : Nat} {Γ : Ctx n} {e₁ e₂ t : Tm n} (d : Der Γ e₁ e₂ t), d.Bounded 5 →
    t = .sort 2 → Wf e₁ ∧ Wf e₂ ∧ sh e₁ = sh e₂ := by
  intro n Γ e₁ e₂ t d
  induction d with
  | var i l d ih =>
    intro hd ht
    exact absurd ht (not_s2 d hd.2 (sort_ne3 hd.1)).1
  | symm d ih =>
    intro hd ht
    obtain ⟨a, b, c⟩ := ih hd ht
    exact ⟨b, a, c.symm⟩
  | trans d₁ d₂ ih₁ ih₂ =>
    intro hd ht
    exact ⟨(ih₁ hd.1 ht).1, (ih₂ hd.2 ht).2.1, (ih₁ hd.1 ht).2.2.trans (ih₂ hd.2 ht).2.2⟩
  | sortDF l =>
    intro _ ht
    cases ht
    exact ⟨rfl, rfl, rfl⟩
  | piDF l₁ l₂ dA dB₁ dB₂ ihA ih₁ ih₂ =>
    intro hd ht
    obtain ⟨_, _, hA, hB, _⟩ := hd
    have hi : TypeTheory.imax l₁ l₂ = 2 := by injection ht
    have iA := fun e : l₁ = 2 => ihA hA (by rw [e])
    have iB := fun e : l₂ = 2 => ih₁ hB (by rw [e])
    refine ⟨⟨hi, fun e => (iA e).1, fun e => (iB e).1⟩, ⟨hi, fun e => (iA e).2.1, fun e => (iB e).2.1⟩, ?_⟩
    rw [sh_pi, sh_pi, shl_congr fun e => (iA e).2.2, shl_congr fun e => (iB e).2.2]
  | appDF l₁ l₂ dA dB df da ihA ihB ihf iha =>
    intro hd ht
    obtain ⟨_, h2, hA, hB, _, ha⟩ := hd
    exact absurd ht (inst_ne_sort (not_s2 dB hB (sort_ne3 h2)).1 (not_s2 da ha (subj_ne_sort3 dA hA).1).1)
  | defeqDF l dt d iht ih =>
    intro hd ht
    exact absurd ht (not_s2 dt hd.2.1 (sort_ne3 hd.1)).2
  | beta l₁ l₂ dA dB db da ihA ihB ihb iha =>
    intro hd ht
    obtain ⟨_, h2, hA, hB, _, ha⟩ := hd
    exact absurd ht (inst_ne_sort (not_s2 dB hB (sort_ne3 h2)).1 (not_s2 da ha (subj_ne_sort3 dA hA).1).1)
  | proofIrrel dp d₁ d₂ ihp ih₁ ih₂ =>
    intro hd ht
    exact absurd ht (not_s2 dp hd.2.1 (sort_ne3 (l := 0) hd.1)).1
  | zeta l₁ l₂ dA dv dr db ihA ihv ihr ihb =>
    intro hd ht
    exact absurd ht (not_s2 dr hd.2.2.2.2.1 (sort_ne3 hd.2.1)).1
  | eqRecDF l₁ l dA da dC dr db dp ihA iha ihC ihr ihb ihp =>
    intro hd ht
    obtain ⟨_, hl, hA, _, hC, _, hb, hp⟩ := hd
    exact absurd ht (inst2_ne_sort (not_s2 dC hC (sort_ne3 hl)).1 (not_s2 db hb (subj_ne_sort3 dA hA).1).1
      (not_s2 dp hp nofun).1)
  | eqIota l₁ l dA da dC dr ihA iha ihC ihr =>
    intro hd ht
    obtain ⟨_, hl, hA, ha, hC, _⟩ := hd
    exact absurd ht (inst2_ne_sort (not_s2 dC hC (sort_ne3 hl)).1 (not_s2 da ha (subj_ne_sort3 dA hA).1).1 nofun)
  | sigDF l₁ l₂ dA dB₁ dB₂ ihA ih₁ ih₂ =>
    intro hd ht
    obtain ⟨_, _, _, hA, hB, _⟩ := hd
    have hi : max 1 (max l₁ l₂) = 2 := by injection ht
    have iA := fun e : l₁ = 2 => ihA hA (by rw [e])
    have iB := fun e : l₂ = 2 => ih₁ hB (by rw [e])
    refine ⟨⟨hi, fun e => (iA e).1, fun e => (iB e).1⟩, ⟨hi, fun e => (iA e).2.1, fun e => (iB e).2.1⟩, ?_⟩
    rw [sh_sig, sh_sig, shl_congr fun e => (iA e).2.2, shl_congr fun e => (iB e).2.2]
  | fstDF l₁ l₂ dA dB dp ihA ihB ihp =>
    intro hd ht
    exact absurd ht (not_s2 dA hd.2.2.2.1 (sort_ne3 hd.1)).1
  | sndDF l₁ l₂ dA dB dp ihA ihB ihp =>
    intro hd ht
    exact absurd ht (inst_ne_sort (not_s2 dB hd.2.2.2.2.1 (sort_ne3 hd.2.1)).1 nofun)
  | fstBeta l₁ l₂ dA dB da db ihA ihB iha ihb =>
    intro hd ht
    exact absurd ht (not_s2 dA hd.2.2.2.1 (sort_ne3 hd.1)).1
  | sndBeta l₁ l₂ dA dB da db ihA ihB iha ihb =>
    intro hd ht
    obtain ⟨_, h2, _, hA, hB, ha, _⟩ := hd
    exact absurd ht (inst_ne_sort (not_s2 dB hB (sort_ne3 h2)).1 (not_s2 da ha (subj_ne_sort3 dA hA).1).1)
  | quotDF l dA dr ihA ihr =>
    intro hd ht
    have hl : l = 2 := by injection ht
    subst hl
    obtain ⟨a, b, c⟩ := ihA hd.2.2.1 rfl
    exact ⟨⟨rfl, a⟩, ⟨rfl, b⟩, by rw [sh_quot, sh_quot, c]⟩
  | quotLiftDF l l₂ dA dr dB df dh dq ihA ihr ihB ihf ihh ihq =>
    intro hd ht
    exact absurd ht (not_s2 dB hd.2.2.2.2.2.1 (sort_ne3 hd.2.2.1)).1
  | quotIndDF l dA dr dβ dh dq ihA ihr ihβ ihh ihq =>
    intro hd ht
    obtain ⟨_, _, _, _, hβ, _, hq⟩ := hd
    exact absurd ht (inst_ne_sort (not_s2 dβ hβ (sort_ne3 (l := 0) (by decide))).1 (not_s2 dq hq nofun).1)
  | quotLiftIota l l₂ dA dr dB df dh da ihA ihr ihB ihf ihh iha =>
    intro hd ht
    exact absurd ht (not_s2 dB hd.2.2.2.2.2.1 (sort_ne3 hd.2.2.1)).1
  | recDF l dC dz ds de ihC ihz ihs ihe =>
    intro hd ht
    obtain ⟨_, hl, hC, _, _, he⟩ := hd
    exact absurd ht (inst_ne_sort (not_s2 dC hC (sort_ne3 hl)).1 (not_s2 de he nofun).1)
  | iotaZero l dC dz ds ihC ihz ihs =>
    intro hd ht
    exact absurd ht (inst_ne_sort (not_s2 dC hd.2.2.1 (sort_ne3 hd.2.1)).1 nofun)
  | iotaSucc l dC dz ds de ihC ihz ihs ihe =>
    intro hd ht
    exact absurd ht (inst_ne_sort (not_s2 dC hd.2.2.1 (sort_ne3 hd.2.1)).1 nofun)
  | sumDF l dA dB ihA ihB =>
    intro hd ht
    have hl : l = 2 := by injection ht
    subst hl
    obtain ⟨a, b, c⟩ := ihA hd.2.2.1 rfl
    obtain ⟨a', b', c'⟩ := ihB hd.2.2.2 rfl
    exact ⟨⟨rfl, a, a'⟩, ⟨rfl, b, b'⟩, by rw [sh_sum, sh_sum, c, c']⟩
  | sumRecDF l l' dA dB dC dc₁ dc₂ de ihA ihB ihC ih₁ ih₂ ihe =>
    intro hd ht
    obtain ⟨_, _, hl', _, _, hC, _, _, he⟩ := hd
    exact absurd ht (inst_ne_sort (not_s2 dC hC (sort_ne3 hl')).1 (not_s2 de he nofun).1)
  | iotaInl l l' dA dB dC dc₁ dc₂ da ihA ihB ihC ih₁ ih₂ iha =>
    intro hd ht
    exact absurd ht (inst_ne_sort (not_s2 dC hd.2.2.2.2.2.1 (sort_ne3 hd.2.2.1)).1 nofun)
  | iotaInr l l' dA dB dC dc₁ dc₂ db ihA ihB ihC ih₁ ih₂ ihb =>
    intro hd ht
    exact absurd ht (inst_ne_sort (not_s2 dC hd.2.2.2.2.2.1 (sort_ne3 hd.2.2.1)).1 nofun)
  | unitDF l =>
    intro _ ht
    have hl : l = 2 := by injection ht
    subst hl
    exact ⟨rfl, rfl, rfl⟩
  | appAnn l₁ l₂ dA dB d ihA ihB ih => intro hd ht; exact False.elim (ih hd.2.2.2.2 ht).2.1
  | lamAnn l₁ l₂ dA dB d ihA ihB ih => intro hd ht; exact False.elim (ih hd.2.2.2.2 ht).2.1
  | sumRecAnn l l' dA dB d ihA ihB ih => intro hd ht; exact False.elim (ih hd.2.2.2.2 ht).2.1
  | annCoh hx hy hs dx dy ihx ihy =>
    intro hd ht
    exact ⟨(ihx hd.1 ht).1, (ihy hd.2 ht).1, (sh_skel _).symm.trans ((congrArg sh hs).trans (sh_skel _))⟩
  | annCohSig hx hy hs dx dy ihx ihy =>
    intro hd ht
    exact ⟨(ihx hd.1 ht).1, (ihy hd.2 ht).1, (sh_skelSig _).symm.trans ((congrArg sh hs).trans (sh_skelSig _))⟩
  | annCohQ hx hy hs dx dy ihx ihy =>
    intro hd ht
    exact ⟨(ihx hd.1 ht).1, (ihy hd.2 ht).1, (sh_skelQ _).symm.trans ((congrArg sh hs).trans (sh_skelQ _))⟩
  | wkDF l dA d ihA ih =>
    intro hd ht
    obtain ⟨a, b, c⟩ := ih hd.2.2 (ren_eq_sort ht)
    exact ⟨(wf_ren _ _ a).1, (wf_ren _ _ b).1, (wf_ren _ _ a).2.trans (c.trans (wf_ren _ _ b).2.symm)⟩
  | instDF da d iha ih =>
    intro hd ht
    obtain ⟨ha, hd⟩ := hd
    rcases inst_eq_sort ht with e | ⟨e1, e2⟩
    · obtain ⟨a, b, c⟩ := ih hd e
      exact ⟨(wf_subst _ _ a).1, (wf_subst _ _ b).1, (wf_subst _ _ a).2.trans (c.trans (wf_subst _ _ b).2.symm)⟩
    · exfalso
      apply type_ok d hd
      rw [e1]
      refine ⟨3, Nat.le_refl 3, ?_⟩
      show Tm.wk _ = _
      rw [(sort2_type da ha).1 e2]
      rfl
  | ctxConv l dA d ihA ih => intro hd ht; exact ih hd.2.2 ht
  | substDF σ dσ d ihσ ih =>
    intro hd ht
    obtain ⟨hσ, hd⟩ := hd
    rcases subst_eq_sort ht with e | ⟨i, e1, e2⟩
    · obtain ⟨a, b, c⟩ := ih hd e
      exact ⟨(wf_subst _ _ a).1, (wf_subst _ _ b).1, (wf_subst _ _ a).2.trans (c.trans (wf_subst _ _ b).2.symm)⟩
    · exfalso
      rcases subst_eq_sort ((sort2_type (dσ i) (hσ i)).1 e2) with e3 | ⟨k, _, e4⟩
      · apply type_ok d hd
        rw [e1]
        exact ⟨3, Nat.le_refl 3, e3⟩
      · exact (subj_ne_sort3 (dσ k) (hσ k)).1 e4
  | _ => intro _; exact nofun

/-- **Convertible types have the same shape.** Under `Der.Bounded 5` a term of type `Sort 2` is a former applied to
parts, hereditarily, and convertible terms of type `Sort 2` have the same shape. -/
theorem shape_sort2 {n : Nat} {Γ : Ctx n} {A A' : Tm n} (d : Der Γ A A' (.sort 2)) (hd : d.Bounded 5) :
    Wf A ∧ Wf A' ∧ sh A = sh A' := shape_aux d hd rfl

end TypeTheory.Shape
