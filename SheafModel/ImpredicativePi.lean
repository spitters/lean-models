/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.Recursor

/-!
# `Π` in a model of the fragment

`piFamily`, `lamFamily` and `appProp` are product, abstraction and application for families into `Prop`, with their laws. For a
family into a higher level, which the fragment excludes, `piFamily` is the unit type.
-/

set_option autoImplicit false

namespace SheafModel

universe v w

open TypeTheory Sheaf

variable {Goal : Prop} {K : BasePreorder.{v}} {N : Nat} (M : FragmentModel.{v, w} Goal K N)

/-- Case analysis on `max` by its branch condition. -/
theorem max_rec {a b : Nat} {P : Nat → Prop} (ha : ¬ a ≤ b → P a) (hb : a ≤ b → P b) :
    P (max a b) := by
  show P (@ite _ (a ≤ b) (Nat.decLe a b) b a)
  generalize Nat.decLe a b = d
  cases d with
  | isFalse h => exact ha h
  | isTrue h => exact hb h

theorem one_le_imax_succ (ℓ k : Nat) : 1 ≤ TypeTheory.imax ℓ (k + 1) :=
  max_rec (P := fun x => 1 ≤ x)
    (fun h => Nat.le_trans (Nat.succ_le_succ (Nat.zero_le k)) (Nat.le_of_lt (Nat.gt_of_not_le h)))
    (fun _ => Nat.succ_le_succ (Nat.zero_le k))

theorem imax_succ_le {ℓ k N : Nat} (h : ℓ ≤ N) (h' : k + 1 ≤ N) : TypeTheory.imax ℓ (k + 1) ≤ N :=
  max_rec (P := fun x => x ≤ N) (fun _ => h) (fun _ => h')

/-- **`Π` over a Kripke family**: `pi` at codomain level `0`, the unit code above. -/
def piFamily {p : K.P} {ℓ : Nat} : (ℓ' : Nat) → ℓ ≤ N → ℓ' ≤ N → (A : (M.C.S p).U ℓ) →
    KripkeFamily M.C A ℓ' → (M.C.S p).U (TypeTheory.imax ℓ ℓ')
  | 0, _, _, A, B => M.pi A B
  | k + 1, h, h', _, _ => M.unitCode p (one_le_imax_succ _ k) (imax_succ_le h h')

/-- **Abstraction**: `lam` at codomain level `0`, the element of the unit code above. -/
def lamFamily {p : K.P} {ℓ : Nat} : {ℓ' : Nat} → (h : ℓ ≤ N) → (h' : ℓ' ≤ N) →
    {A : (M.C.S p).U ℓ} → {B : KripkeFamily M.C A ℓ'} → KripkeFunction M.C A B → (M.C.S p).El (piFamily M ℓ' h h' A B)
  | 0, _, _, _, _, f => M.lam (fun hq y => f.f hq y)
  | k + 1, h, h', _, _, _ => M.starEl p (one_le_imax_succ _ k) (imax_succ_le h h')

/-- **Application** at codomain level `0`, as a Kripke dependent function. -/
def appProp {p : K.P} {ℓ : Nat} (h : ℓ ≤ N) (h' : 0 ≤ N) {A : (M.C.S p).U ℓ} {B : KripkeFamily M.C A 0}
    (F : (M.C.S p).El (piFamily M 0 h h' A B)) : KripkeFunction M.C A B :=
  ⟨fun hq y => M.app F hq y, fun {_} _ {_ _} _ => M.C.prop_irrel _ _,
    fun {_ _} _ _ _ => M.C.prop_irrel _ _⟩

variable {M}

/-- `Π` respects code equality. -/
theorem piFamily_congr {p : K.P} {ℓ : Nat} : ∀ {ℓ' : Nat} (h : ℓ ≤ N) (h' : ℓ' ≤ N)
    {A A' : (M.C.S p).U ℓ} {B : KripkeFamily M.C A ℓ'} {B' : KripkeFamily M.C A' ℓ'}, (M.C.S p).CodeEq A A' →
    (∀ {q : K.P} (hq : K.le q p) (y : (M.C.S q).El (M.C.resU hq A))
      (y' : (M.C.S q).El (M.C.resU hq A')),
      Related (M.C.S q) y y' → (M.C.S q).CodeEq (B.fam hq y) (B'.fam hq y')) →
    (M.C.S p).CodeEq (piFamily M ℓ' h h' A B) (piFamily M ℓ' h h' A' B')
  | 0, _, _, _, _, _, _, cA, hB => M.pi_congr cA hB
  | _ + 1, _, _, _, _, _, _, _, _ => (M.C.S p).codeEq_refl _

/-- `Π` is natural along restriction. -/
theorem res_piFamily {p q : K.P} (hq : K.le q p) {ℓ : Nat} : ∀ {ℓ' : Nat} (h : ℓ ≤ N) (h' : ℓ' ≤ N)
    {A : (M.C.S p).U ℓ} {B : KripkeFamily M.C A ℓ'},
    (M.C.S q).CodeEq (M.C.resU hq (piFamily M ℓ' h h' A B)) (piFamily M ℓ' h h' (M.C.resU hq A) (B.res hq))
  | 0, _, _, _, _ => M.res_pi hq
  | _ + 1, _, _, _, _ => M.res_unitCode hq _ _

/-- `β` at codomain level `0`. -/
theorem appProp_lam {p : K.P} {ℓ : Nat} (h : ℓ ≤ N) (h' : 0 ≤ N)
    {A : (M.C.S p).U ℓ} {B : KripkeFamily M.C A 0} (f : KripkeFunction M.C A B) {q : K.P} (hq : K.le q p)
    (y : (M.C.S q).El (M.C.resU hq A)) :
    (M.C.S q).Eqv (B.fam hq y) ((appProp M h h' (lamFamily M h h' f)).f hq y) (f.f hq y) :=
  M.C.prop_irrel _ _

/-- Elements of `Π` into `Prop` are related. -/
theorem piProp_eqv {p : K.P} {ℓ : Nat} (h : ℓ ≤ N) (h' : 0 ≤ N)
    {A : (M.C.S p).U ℓ} {B : KripkeFamily M.C A 0} (F G : (M.C.S p).El (piFamily M 0 h h' A B)) :
    (M.C.S p).Eqv _ F G :=
  M.C.prop_irrel _ _

/-- Application along equal codes, at codomain level `0`. -/
theorem appFamily_hEqv {p : K.P} {ℓ : Nat} (h : ℓ ≤ N) (h' : 0 ≤ N)
    {A A' : (M.C.S p).U ℓ} {B : KripkeFamily M.C A 0} {B' : KripkeFamily M.C A' 0}
    (F : (M.C.S p).El (piFamily M 0 h h' A B)) (F' : (M.C.S p).El (piFamily M 0 h h' A' B'))
    (_r : Related (M.C.S p) F F') {q : K.P} (hq : K.le q p) (y : (M.C.S q).El (M.C.resU hq A))
    (y' : (M.C.S q).El (M.C.resU hq A')) (_ry : Related (M.C.S q) y y')
    (cB : (M.C.S q).CodeEq (B.fam hq y) (B'.fam hq y')) :
    Related (M.C.S q) ((appProp M h h' F).f hq y) ((appProp M h h' F').f hq y') :=
  ⟨cB, M.C.prop_irrel _ _⟩

/-- Application of a restricted function is application at the composite stage (codomain level
`0`). -/
theorem appFamily_res {p q : K.P} (hq : K.le q p) {ℓ : Nat} (h : ℓ ≤ N) (h' : 0 ≤ N)
    {A : (M.C.S p).U ℓ} {B : KripkeFamily M.C A 0} (F : (M.C.S p).El (piFamily M 0 h h' A B)) {s : K.P}
    (hs : K.le s q) (y : (M.C.S s).El (M.C.resU hs (M.C.resU hq A))) :
    Related (M.C.S s) ((appProp M h h' ((M.C.S q).cast (res_piFamily hq h h') (M.C.resEl hq F))).f hs y)
      ((appProp M h h' F).f (K.trans hs hq) ((M.C.S s).cast (M.C.resU_trans hq hs A) y)) :=
  ⟨(M.C.S _).codeEq_refl _, M.C.prop_irrel _ _⟩

/-- **Abstractions of related functions are related.** -/
theorem lamFamily_related {p : K.P} {ℓ ℓ' : Nat} (h : ℓ ≤ N) (h' : ℓ' ≤ N) {A A' : (M.C.S p).U ℓ}
    {B : KripkeFamily M.C A ℓ'} {B' : KripkeFamily M.C A' ℓ'} (f : KripkeFunction M.C A B) (f' : KripkeFunction M.C A' B')
    (cA : (M.C.S p).CodeEq A A')
    (cB : ∀ {q : K.P} (hq : K.le q p) (y : (M.C.S q).El (M.C.resU hq A))
      (y' : (M.C.S q).El (M.C.resU hq A')), Related (M.C.S q) y y' →
        (M.C.S q).CodeEq (B.fam hq y) (B'.fam hq y'))
    (_hf : ∀ {q : K.P} (hq : K.le q p) (y : (M.C.S q).El (M.C.resU hq A))
      (y' : (M.C.S q).El (M.C.resU hq A')), Related (M.C.S q) y y' → Related (M.C.S q) (f.f hq y) (f'.f hq y')) :
    Related (M.C.S p) (lamFamily M h h' f) (lamFamily M h h' f') := by
  refine ⟨piFamily_congr h h' cA cB, ?_⟩
  cases ℓ' with
  | zero => exact M.C.prop_irrel _ _
  | succ k => exact M.unitCode_eqv _ _ _ _

/-- **Abstraction is natural along restriction.** -/
theorem res_lamFamily {p q : K.P} (hq : K.le q p) {ℓ ℓ' : Nat} (h : ℓ ≤ N) (h' : ℓ' ≤ N)
    {A : (M.C.S p).U ℓ} {B : KripkeFamily M.C A ℓ'} (f : KripkeFunction M.C A B) :
    (M.C.S q).Eqv _ ((M.C.S q).cast (res_piFamily hq h h') (M.C.resEl hq (lamFamily M h h' f)))
      (lamFamily M h h' (f.res hq)) := by
  cases ℓ' with
  | zero => exact M.C.prop_irrel _ _
  | succ k => exact M.unitCode_eqv _ _ _ _

end SheafModel
