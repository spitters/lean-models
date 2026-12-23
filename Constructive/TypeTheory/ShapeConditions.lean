/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructive.TypeTheory.Shape

/-!
# Syntactic side conditions of the soundness proof over `GFrame`

Consequences of the invariants of `Constructive.TypeTheory.Shape` for bounded derivations (`Der.Bounded 5`), in the
form in which the rules of `Sem` (`Constructive.Interpretation.Interface`) take them:

* `ty_small`, `ty_sh_eq`: a type of level `≠ 2` has the shape `small`; convertible types have the same shape;
* `elt_small`, `elt_small_of_ne`: an element of a type is not a former of level `2`, so its shape is `small`;
* `ty_ne_sort`, `elt_ne_sort`, `type_ne_sort`, `type_wf`: which sorts occur as subjects and as types;
* `inst_ne_big`, `inst2_ne_big`, `instSucc_ne_big`, `wk_ne_big`, `ren_ne_big`, `subst_ne_big`: instances are not sorts
  from `Sort 2` on;
* `wf_inst`, `wf_inst2`, `wf_instSucc`, `wf_wk`: the shape of a hereditary former under instantiation and weakening.
-/

set_option autoImplicit false

namespace TypeTheory.Shape

open TypeTheory

/-- A term whose head is not a former of level `2` has the shape `small`. -/
theorem sh_small_of_not_l2 {n : Nat} {e : Tm n} (h : ¬ L2 e) : sh e = .small := by
  cases e with
  | var i => rfl
  | sort l =>
    show (if l = 1 then Sh.ty else Sh.small) = .small
    split
    · exact absurd ‹l = 1› h
    · rfl
  | pi l₁ l₂ A B =>
    show (if TypeTheory.imax l₁ l₂ = 2 then Sh.arr (shl l₁ (sh A)) (shl l₂ (sh B)) else Sh.small) = .small
    split
    · exact absurd ‹TypeTheory.imax l₁ l₂ = 2› h
    · rfl
  | lam l₁ l₂ A B b => rfl
  | app l₁ l₂ A B f a => rfl
  | nat => rfl
  | zero => rfl
  | succ e => rfl
  | natRec l C z s e => rfl
  | letE A v b => rfl
  | eq l A a b => rfl
  | refl l A a => rfl
  | eqRec l₁ l A a C x b p => rfl
  | sig l₁ l₂ A B =>
    show (if max 1 (max l₁ l₂) = 2 then Sh.prod (shl l₁ (sh A)) (shl l₂ (sh B)) else Sh.small) = .small
    split
    · exact absurd ‹max 1 (max l₁ l₂) = 2› h
    · rfl
  | pair l₁ l₂ A B a b => rfl
  | fst l₁ l₂ A B p => rfl
  | snd l₁ l₂ A B p => rfl
  | quot l A q =>
    show (if l = 2 then Sh.quot (sh A) else Sh.small) = .small
    split
    · exact absurd ‹l = 2› h
    · rfl
  | quotMk l A q a => rfl
  | quotSound l A q a b p => rfl
  | quotLift l l₂ A q B f h' e => rfl
  | quotInd l A q β h' e => rfl
  | sum l A B =>
    show (if l = 2 then Sh.sum (sh A) (sh B) else Sh.small) = .small
    split
    · exact absurd ‹l = 2› h
    · rfl
  | inl l A B a => rfl
  | inr l A B b => rfl
  | sumRec l l' A B C c₁ c₂ e => rfl
  | unit l => rfl
  | star l => rfl

section

variable {n : Nat} {Γ : Ctx n}

/-- A type of a level other than `2` has the shape `small`. -/
theorem ty_small {X X' : Tm n} {l : Nat} (d : Der Γ X X' (.sort l)) (hd : d.Bounded 5) (hl : l ≠ 2) :
    sh X = .small ∧ sh X' = .small :=
  ⟨sh_small_of_not_l2 (not_l2_of_small d hd hl).1, sh_small_of_not_l2 (not_l2_of_small d hd hl).2⟩

/-- Convertible types have the same shape. -/
theorem ty_sh_eq {X X' : Tm n} {l : Nat} (d : Der Γ X X' (.sort l)) (hd : d.Bounded 5) : sh X = sh X' := by
  cases Nat.decEq l 2 with
  | isTrue h =>
    subst h
    exact (shape_sort2 d hd).2.2
  | isFalse h => exact (ty_small d hd h).1.trans (ty_small d hd h).2.symm

/-- An element of a type other than `Sort 2` has the shape `small`. -/
theorem elt_small_of_ne {a a' A : Tm n} (d : Der Γ a a' A) (hd : d.Bounded 5) (hA : A ≠ .sort 2) :
    sh a = .small ∧ sh a' = .small :=
  ⟨sh_small_of_not_l2 fun h => hA ((l2_type d hd).1 h), sh_small_of_not_l2 fun h => hA ((l2_type d hd).2 h)⟩

/-- A type of a level `≤ 2` is not `Sort 2`. -/
theorem ty_ne_sort2 {A A'' : Tm n} {l : Nat} (dA : Der Γ A A'' (.sort l)) (hA : dA.Bounded 5) (hl : l ≤ 2) :
    A ≠ .sort 2 := fun e => by
  have h := (sort2_type dA hA).1 e
  cases h
  exact absurd hl (by decide)

/-- An element of a type of a level `≤ 2` has the shape `small`. -/
theorem elt_small {a a' A A'' : Tm n} {l : Nat} (d : Der Γ a a' A) (hd : d.Bounded 5)
    (dA : Der Γ A A'' (.sort l)) (hA : dA.Bounded 5) (hl : l ≤ 2) : sh a = .small ∧ sh a' = .small :=
  elt_small_of_ne d hd (ty_ne_sort2 dA hA hl)

/-- A type of a level `≤ 2` is not a sort from `Sort 2` on. -/
theorem ty_ne_sort {X X' : Tm n} {l : Nat} (d : Der Γ X X' (.sort l)) (hd : d.Bounded 5) (hl : l ≤ 2) :
    (∀ k, X ≠ .sort (k + 2)) ∧ (∀ k, X' ≠ .sort (k + 2)) := by
  have key : ∀ k, X ≠ .sort (k + 2) ∧ X' ≠ .sort (k + 2)
    | 0 => by
      refine ⟨fun e => ?_, fun e => ?_⟩
      · have h := (sort2_type d hd).1 e
        cases h
        exact absurd hl (by decide)
      · have h := (sort2_type d hd).2 e
        cases h
        exact absurd hl (by decide)
    | k + 1 => subj_ne_sort d hd (k + 3) (Nat.le_add_left 3 k)
  exact ⟨fun k => (key k).1, fun k => (key k).2⟩

/-- An element of a type is not a sort from `Sort 2` on. -/
theorem elt_ne_sort {a a' A A'' : Tm n} {l : Nat} (d : Der Γ a a' A) (hd : d.Bounded 5)
    (dA : Der Γ A A'' (.sort l)) (hA : dA.Bounded 5) :
    (∀ k, a ≠ .sort (k + 2)) ∧ (∀ k, a' ≠ .sort (k + 2)) := by
  have h3 : A ≠ .sort 3 := (subj_ne_sort dA hA 3 (Nat.le_refl 3)).1
  have key : ∀ k, a ≠ .sort (k + 2) ∧ a' ≠ .sort (k + 2)
    | 0 => ⟨fun e => h3 ((sort2_type d hd).1 e), fun e => h3 ((sort2_type d hd).2 e)⟩
    | k + 1 => subj_ne_sort d hd (k + 3) (Nat.le_add_left 3 k)
  exact ⟨fun k => (key k).1, fun k => (key k).2⟩

/-- The type of a judgement is not a sort from `Sort 4` on. -/
theorem type_ne_sort {e₁ e₂ t : Tm n} (d : Der Γ e₁ e₂ t) (hd : d.Bounded 5) (k : Nat) : t ≠ .sort (k + 4) :=
  fun e => by
    subst e
    exact type_ok d hd (show 4 ≤ k + 4 from Nat.le_add_left 4 k)

/-- The type of a judgement is `Sort 2`, `Sort 3`, or not a sort from `Sort 2` on. -/
theorem type_wf {e₁ e₂ t : Tm n} (d : Der Γ e₁ e₂ t) (hd : d.Bounded 5) :
    t = .sort 2 ∨ t = .sort 3 ∨ ∀ k, t ≠ .sort (k + 2) := by
  have h4 := type_ne_sort d hd
  cases t with
  | var i => exact Or.inr (Or.inr fun k e => by cases e)
  | sort l =>
    match l, h4 with
    | 0, _ => exact Or.inr (Or.inr fun k e => by cases e)
    | 1, _ => exact Or.inr (Or.inr fun k e => by cases e)
    | 2, _ => exact Or.inl rfl
    | 3, _ => exact Or.inr (Or.inl rfl)
    | k + 4, h4 => exact absurd rfl (h4 k)
  | pi l₁ l₂ A B => exact Or.inr (Or.inr fun k e => by cases e)
  | lam l₁ l₂ A B b => exact Or.inr (Or.inr fun k e => by cases e)
  | app l₁ l₂ A B f a => exact Or.inr (Or.inr fun k e => by cases e)
  | nat => exact Or.inr (Or.inr fun k e => by cases e)
  | zero => exact Or.inr (Or.inr fun k e => by cases e)
  | succ e => exact Or.inr (Or.inr fun k e => by cases e)
  | natRec l C z s e => exact Or.inr (Or.inr fun k e => by cases e)
  | letE A v b => exact Or.inr (Or.inr fun k e => by cases e)
  | eq l A a b => exact Or.inr (Or.inr fun k e => by cases e)
  | refl l A a => exact Or.inr (Or.inr fun k e => by cases e)
  | eqRec l₁ l A a C x b p => exact Or.inr (Or.inr fun k e => by cases e)
  | sig l₁ l₂ A B => exact Or.inr (Or.inr fun k e => by cases e)
  | pair l₁ l₂ A B a b => exact Or.inr (Or.inr fun k e => by cases e)
  | fst l₁ l₂ A B p => exact Or.inr (Or.inr fun k e => by cases e)
  | snd l₁ l₂ A B p => exact Or.inr (Or.inr fun k e => by cases e)
  | quot l A q => exact Or.inr (Or.inr fun k e => by cases e)
  | quotMk l A q a => exact Or.inr (Or.inr fun k e => by cases e)
  | quotSound l A q a b p => exact Or.inr (Or.inr fun k e => by cases e)
  | quotLift l l₂ A q B f h' e => exact Or.inr (Or.inr fun k e => by cases e)
  | quotInd l A q β h' e => exact Or.inr (Or.inr fun k e => by cases e)
  | sum l A B => exact Or.inr (Or.inr fun k e => by cases e)
  | inl l A B a => exact Or.inr (Or.inr fun k e => by cases e)
  | inr l A B b => exact Or.inr (Or.inr fun k e => by cases e)
  | sumRec l l' A B C c₁ c₂ e => exact Or.inr (Or.inr fun k e => by cases e)
  | unit l => exact Or.inr (Or.inr fun k e => by cases e)
  | star l => exact Or.inr (Or.inr fun k e => by cases e)

end

/-! ## Instances are not sorts from `Sort 2` on -/

theorem subst_ne_big {n m : Nat} {σ : Fin n → Tm m} {X : Tm n} (hX : ∀ k, X ≠ .sort (k + 2))
    (hσ : ∀ i k, σ i ≠ .sort (k + 2)) : ∀ k, X.subst σ ≠ .sort (k + 2) := fun k h =>
  hX k (subst_eq_sort_of (fun i => hσ i k) h)

theorem inst_ne_big {n : Nat} {X : Tm (n + 1)} {a : Tm n} (hX : ∀ k, X ≠ .sort (k + 2))
    (ha : ∀ k, a ≠ .sort (k + 2)) : ∀ k, X.inst a ≠ .sort (k + 2) := fun k => inst_ne_sort (hX k) (ha k)

theorem inst2_ne_big {n : Nat} {X : Tm (n + 2)} {a b : Tm n} (hX : ∀ k, X ≠ .sort (k + 2))
    (ha : ∀ k, a ≠ .sort (k + 2)) (hb : ∀ k, b ≠ .sort (k + 2)) : ∀ k, X.inst2 a b ≠ .sort (k + 2) :=
  fun k => inst2_ne_sort (hX k) (ha k) (hb k)

theorem instSucc_ne_big {n : Nat} {C : Tm (n + 1)} (hC : ∀ k, C ≠ .sort (k + 2)) :
    ∀ k, C.instSucc ≠ .sort (k + 2) := fun k h => hC k (instSucc_eq_sort h)

theorem wk_ne_big {n : Nat} {X : Tm n} (hX : ∀ k, X ≠ .sort (k + 2)) : ∀ k, X.wk ≠ .sort (k + 2) :=
  fun k h => hX k (ren_eq_sort h)

theorem ren_ne_big {n m : Nat} {r : Fin n → Fin m} {X : Tm n} (hX : ∀ k, X ≠ .sort (k + 2)) :
    ∀ k, X.ren r ≠ .sort (k + 2) := fun k h => hX k (ren_eq_sort h)

/-! ## The shape of a hereditary former under instantiation -/

theorem wf_inst {n : Nat} {X : Tm (n + 1)} (a : Tm n) (h : Wf X) : Wf (X.inst a) ∧ sh (X.inst a) = sh X :=
  wf_subst X _ h

theorem wf_inst2 {n : Nat} {X : Tm (n + 2)} (a b : Tm n) (h : Wf X) :
    Wf (X.inst2 a b) ∧ sh (X.inst2 a b) = sh X := wf_subst X _ h

theorem wf_instSucc {n : Nat} {C : Tm (n + 1)} (h : Wf C) : Wf C.instSucc ∧ sh C.instSucc = sh C :=
  wf_subst C _ h

theorem wf_wk {n : Nat} {X : Tm n} (h : Wf X) : Wf X.wk ∧ sh X.wk = sh X := wf_ren X _ h

end TypeTheory.Shape
