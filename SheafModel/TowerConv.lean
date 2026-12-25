/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.TowerLow

/-!
# Families, functions and relations of the step as those of the model below

For codes of the step of levels up to `n`:

* `famT P hA hB B`: the family of `T` over `codeT P A hA` of a family `B` over `A`;
* `funT`, `funC`: a function of the step into `B` is a function of `T` into `famT B`, and conversely;
* `relT P hA R`: the relation of `T` on `codeT P A hA` of a relation on `A`;
* the relations along an arrow of stages correspond (`codeAlong_iff`, `elAlong_iff`, `famT_along`, `funT_along`,
  `funC_along`, `relT_along`).
-/

set_option autoImplicit false

universe u v w

namespace SheafModel

open Sheaf

namespace Tower

variable {K₁ : BasePreorder.{u + 1}} {n : Nat} {T : FullFormers.{u + 1, u + 1} False K₁ n} (P : PropSieve T.C)

/-! ## Auxiliary lemmas -/

/-- The values of a Kripke function at related elements are related. -/
theorem fun_related {K : BasePreorder.{v}} {C : KripkeCore.{v, w} K} {p : K.P} {ℓ ℓ' : Nat} {A : (C.S p).U ℓ}
    {B : KripkeFamily C A ℓ'} (f : KripkeFunction C A B) {q : K.P} (h : K.le q p)
    {y y' : (C.S q).El (C.resU h A)} (r : Related (C.S q) y y') : Related (C.S q) (f.f h y) (f.f h y') :=
  ⟨B.resp h (Related.eqv r), f.resp h (Related.eqv r)⟩

/-- The restriction of a value of a Kripke function is its value at every element related to the restriction. -/
theorem fun_res_related {K : BasePreorder.{v}} {C : KripkeCore.{v, w} K} {p : K.P} {ℓ ℓ' : Nat} {A : (C.S p).U ℓ}
    {B : KripkeFamily C A ℓ'} (f : KripkeFunction C A B) {q s : K.P} (h : K.le q p) (h' : K.le s q)
    (y : (C.S q).El (C.resU h A)) (y' : (C.S s).El (C.resU (K.trans h' h) A))
    (r : Related (C.S s) (C.resEl h' y) y') : Related (C.S s) (C.resEl h' (f.f h y)) (f.f (K.trans h' h) y') :=
  Related.trans ⟨B.nat h h' y, f.nat h h' y⟩
    (fun_related f (K.trans h' h) (Related.trans (Related.symm (Related.cast (C.resU_trans h h' A) (C.resEl h' y))) r))

/-- The restriction of the element of the step of an element of `T` is the element of the step of every element
related to the restriction. -/
theorem elRes'_res {p : (BasePreorder.lift K₁).P} {ℓ : Nat} (A : ((core T.C n).S p).U ℓ) (hA : ℓ ≤ n)
    {q s : (BasePreorder.lift K₁).P} (h : (BasePreorder.lift K₁).le q p) (h' : (BasePreorder.lift K₁).le s q)
    (y : (T.C.S q.down).El (T.C.resU h (codeT P A hA)))
    (y' : (T.C.S s.down).El (T.C.resU ((BasePreorder.lift K₁).trans h' h) (codeT P A hA)))
    (r : Related (T.C.S s.down) (T.C.resEl h' y) y') :
    Related ((core T.C n).S s) ((core T.C n).resEl h' (elRes' P A hA h y))
      (elRes' P A hA ((BasePreorder.lift K₁).trans h' h) y') :=
  (elT_related_iff P hA _ _).mpr
    (Related.trans (elT_res P h' hA (elRes' P A hA h y))
      (Related.trans (T.C.resEl_related h' (elT_elRes' P A hA h y))
        (Related.trans r (Related.symm (elT_elRes' P A hA ((BasePreorder.lift K₁).trans h' h) y')))))

/-- The restriction of the element of `T` of an element of the step is the element of `T` of every element related
to the restriction. -/
theorem elRes_res {p : (BasePreorder.lift K₁).P} {ℓ : Nat} (A : ((core T.C n).S p).U ℓ) (hA : ℓ ≤ n)
    {q s : (BasePreorder.lift K₁).P} (h : (BasePreorder.lift K₁).le q p) (h' : (BasePreorder.lift K₁).le s q)
    (x : ((core T.C n).S q).El ((core T.C n).resU h A))
    (x' : ((core T.C n).S s).El ((core T.C n).resU ((BasePreorder.lift K₁).trans h' h) A))
    (r : Related ((core T.C n).S s) ((core T.C n).resEl h' x) x') :
    Related (T.C.S s.down) (T.C.resEl h' (elRes P A hA h x))
      (elRes P A hA ((BasePreorder.lift K₁).trans h' h) x') :=
  Related.trans (T.C.resEl_related h' (elRes_related P A hA h x))
    (Related.trans (Related.symm (elT_res P h' hA x))
      (Related.trans ((elT_related_iff P hA _ _).mp r)
        (Related.symm (elRes_related P A hA ((BasePreorder.lift K₁).trans h' h) x'))))

/-- The element of `T` of a cast of the element of the step of an element of `T` is that element. -/
theorem elT_cast_elT' {p : (BasePreorder.lift K₁).P} {ℓ : Nat} {X Y : ((core T.C n).S p).U ℓ} (h : ℓ ≤ n)
    (c : ((core T.C n).S p).CodeEq X Y) (y : (T.C.S p.down).El (codeT P X h)) :
    Related (T.C.S p.down) (elT P Y h (((core T.C n).S p).cast c (elT' P X h y))) y :=
  Related.trans
    ((elT_related_iff P h _ _).mp (Related.symm (Related.cast (S := (core T.C n).S p) c (elT' P X h y))))
    (Related.of_eqv (elT_elT' P X h y))

/-! ## Families -/

/-- **The family of `T` of a family of the step.** -/
noncomputable def famT {p : (BasePreorder.lift K₁).P} {ℓ ℓ' : Nat} {A : ((core T.C n).S p).U ℓ} (hA : ℓ ≤ n)
    (hB : ℓ' ≤ n) (B : KripkeFamily (core T.C n) A ℓ') : KripkeFamily T.C (codeT P A hA) ℓ' where
  fam := fun {q} h y => codeT P (B.fam (q := ⟨q⟩) h (elRes' P A hA (q := ⟨q⟩) h y)) hB
  resp := fun {q} h {y y'} r => (codeT_eq_iff P _ _ hB).mp
    (B.resp (q := ⟨q⟩) h (Related.eqv ((elRes'_related_iff P hA (q := ⟨q⟩) h h y y').mpr (Related.of_eqv r))))
  nat := fun {q s} h h' y => ((T.C.S s).codeEq_equiv ℓ').trans
    (((T.C.S s).codeEq_equiv ℓ').symm (codeT_res P (p := ⟨q⟩) (q := ⟨s⟩) h' _ hB))
    ((codeT_eq_iff P _ _ hB).mp ((((core T.C n).S ⟨s⟩).codeEq_equiv ℓ').trans
      (B.nat (q := ⟨q⟩) (s := ⟨s⟩) h h' (elRes' P A hA (q := ⟨q⟩) h y))
      (B.resp_related (q := ⟨s⟩) _ _ (Related.trans (Related.symm (Related.cast _ _))
        (elRes'_res P A hA (q := ⟨q⟩) (s := ⟨s⟩) h h' y _ (Related.cast _ _))))))

/-- The value of the family of `T` at the element of `T` of an element. -/
theorem famT_elRes {p : (BasePreorder.lift K₁).P} {ℓ ℓ' : Nat} {A : ((core T.C n).S p).U ℓ} (hA : ℓ ≤ n)
    (hB : ℓ' ≤ n) (B : KripkeFamily (core T.C n) A ℓ') {q : (BasePreorder.lift K₁).P}
    (h : (BasePreorder.lift K₁).le q p) (x : ((core T.C n).S q).El ((core T.C n).resU h A)) :
    (T.C.S q.down).CodeEq ((famT P hA hB B).fam h (elRes P A hA h x)) (codeT P (B.fam h x) hB) :=
  (codeT_eq_iff P _ _ hB).mp (B.resp h (elRes'_elRes P A hA h x))

/-- Families that restrict to each other have families of `T` that restrict to each other. -/
theorem famT_along {p q : (BasePreorder.lift K₁).P} (hq : (BasePreorder.lift K₁).le q p) {ℓ ℓ' : Nat}
    {A : ((core T.C n).S p).U ℓ} {A₁ : ((core T.C n).S q).U ℓ} (hA : ℓ ≤ n) (hB : ℓ' ≤ n)
    {B : KripkeFamily (core T.C n) A ℓ'} {B₁ : KripkeFamily (core T.C n) A₁ ℓ'}
    (c : FamilyAlong (core T.C n) hq B B₁) : FamilyAlong T.C hq (famT P hA hB B) (famT P hA hB B₁) :=
  fun {s} h' y y₁ r => (codeT_eq_iff P _ _ hB).mp
    (c (s := ⟨s⟩) h' _ _ ((elRes'_related_iff P hA (q := ⟨s⟩) _ _ y y₁).mpr r))

/-! ## Codes and elements along an arrow -/

theorem codeAlong_iff {p q : (BasePreorder.lift K₁).P} (hq : (BasePreorder.lift K₁).le q p) {ℓ : Nat}
    (A : ((core T.C n).S p).U ℓ) (A₁ : ((core T.C n).S q).U ℓ) (hA : ℓ ≤ n) :
    CodeAlong (core T.C n) hq A A₁ ↔ CodeAlong T.C hq (codeT P A hA) (codeT P A₁ hA) :=
  ⟨fun c => ((T.C.S q.down).codeEq_equiv ℓ).trans (((T.C.S q.down).codeEq_equiv ℓ).symm (codeT_res P hq A hA))
      ((codeT_eq_iff P _ _ hA).mp c),
    fun c => (codeT_eq_iff P _ _ hA).mpr (((T.C.S q.down).codeEq_equiv ℓ).trans (codeT_res P hq A hA) c)⟩

theorem elAlong_iff {p q : (BasePreorder.lift K₁).P} (hq : (BasePreorder.lift K₁).le q p) {ℓ : Nat}
    {A : ((core T.C n).S p).U ℓ} {A₁ : ((core T.C n).S q).U ℓ} (hA : ℓ ≤ n) (x : ((core T.C n).S p).El A)
    (x₁ : ((core T.C n).S q).El A₁) :
    ElAlong (core T.C n) hq x x₁ ↔ ElAlong T.C hq (elT P A hA x) (elT P A₁ hA x₁) :=
  ⟨fun r => Related.trans (Related.symm (elT_res P hq hA x)) ((elT_related_iff P hA _ _).mp r),
    fun r => (elT_related_iff P hA _ _).mpr (Related.trans (elT_res P hq hA x) r)⟩

/-! ## Functions -/

/-- **The function of `T` of a function of the step.** -/
noncomputable def funT {p : (BasePreorder.lift K₁).P} {ℓ ℓ' : Nat} {A : ((core T.C n).S p).U ℓ} (hA : ℓ ≤ n)
    (hB : ℓ' ≤ n) {B : KripkeFamily (core T.C n) A ℓ'} (f : KripkeFunction (core T.C n) A B) :
    KripkeFunction T.C (codeT P A hA) (famT P hA hB B) where
  f := fun {q} h y => elT P _ hB (f.f (q := ⟨q⟩) h (elRes' P A hA (q := ⟨q⟩) h y))
  resp := fun {q} h {y y'} r => Related.hEqv ((elT_related_iff P hB _ _).mp
    (fun_related f (q := ⟨q⟩) h ((elRes'_related_iff P hA (q := ⟨q⟩) h h y y').mpr (Related.of_eqv r)))) _
  nat := fun {q s} h h' y => Related.hEqv
    (Related.trans (Related.symm (elT_res P (p := ⟨q⟩) (q := ⟨s⟩) h' hB _))
      ((elT_related_iff P hB _ _).mp (fun_res_related f (q := ⟨q⟩) (s := ⟨s⟩) h h' _ _
        (elRes'_res P A hA (q := ⟨q⟩) (s := ⟨s⟩) h h' y _ (Related.cast _ _))))) _

/-- **The function of the step of a function of `T`.** -/
noncomputable def funC {p : (BasePreorder.lift K₁).P} {ℓ ℓ' : Nat} {A : ((core T.C n).S p).U ℓ} (hA : ℓ ≤ n)
    (hB : ℓ' ≤ n) {B : KripkeFamily (core T.C n) A ℓ'} (g : KripkeFunction T.C (codeT P A hA) (famT P hA hB B)) :
    KripkeFunction (core T.C n) A B where
  f := fun {q} h x => ((core T.C n).S q).cast (B.resp h (elRes'_elRes P A hA h x))
    (elT' P _ hB (g.f h (elRes P A hA h x)))
  resp := fun {_} h {x x'} r => Related.hEqv ((elT_related_iff P hB _ _).mpr
    (Related.trans (elT_cast_elT' P hB _ _)
      (Related.trans (fun_related g h ((elRes_related_iff P hA h h x x').mp (Related.of_eqv r)))
        (Related.symm (elT_cast_elT' P hB _ _))))) _
  nat := fun {_ _} h h' x => Related.hEqv ((elT_related_iff P hB _ _).mpr
    (Related.trans (elT_res P h' hB _)
      (Related.trans (T.C.resEl_related h' (elT_cast_elT' P hB _ _))
        (Related.trans (fun_res_related g h h' _ _ (elRes_res P A hA h h' x _ (Related.cast _ _)))
          (Related.symm (elT_cast_elT' P hB _ _)))))) _

/-- The value of the function of `T` at the element of `T` of an element. -/
theorem funT_elRes {p : (BasePreorder.lift K₁).P} {ℓ ℓ' : Nat} {A : ((core T.C n).S p).U ℓ} (hA : ℓ ≤ n)
    (hB : ℓ' ≤ n) {B : KripkeFamily (core T.C n) A ℓ'} (f : KripkeFunction (core T.C n) A B)
    {q : (BasePreorder.lift K₁).P} (h : (BasePreorder.lift K₁).le q p)
    (x : ((core T.C n).S q).El ((core T.C n).resU h A)) :
    Related (T.C.S q.down) ((funT P hA hB f).f h (elRes P A hA h x)) (elT P _ hB (f.f h x)) :=
  (elT_related_iff P hB _ _).mp (fun_related f h (Related.of_eqv (elRes'_elRes P A hA h x)))

/-- The element of `T` of the value of the function of the step. -/
theorem elT_funC {p : (BasePreorder.lift K₁).P} {ℓ ℓ' : Nat} {A : ((core T.C n).S p).U ℓ} (hA : ℓ ≤ n)
    (hB : ℓ' ≤ n) {B : KripkeFamily (core T.C n) A ℓ'} (g : KripkeFunction T.C (codeT P A hA) (famT P hA hB B))
    {q : (BasePreorder.lift K₁).P} (h : (BasePreorder.lift K₁).le q p)
    (x : ((core T.C n).S q).El ((core T.C n).resU h A)) :
    Related (T.C.S q.down) (elT P _ hB ((funC P hA hB g).f h x)) (g.f h (elRes P A hA h x)) :=
  elT_cast_elT' P hB (B.resp h (elRes'_elRes P A hA h x)) _

theorem funT_funC {p : (BasePreorder.lift K₁).P} {ℓ ℓ' : Nat} {A : ((core T.C n).S p).U ℓ} (hA : ℓ ≤ n)
    (hB : ℓ' ≤ n) {B : KripkeFamily (core T.C n) A ℓ'} (g : KripkeFunction T.C (codeT P A hA) (famT P hA hB B))
    {q : K₁.P} (h : K₁.le q p.down) (y : (T.C.S q).El (T.C.resU h (codeT P A hA))) :
    (T.C.S q).Eqv _ ((funT P hA hB (funC P hA hB g)).f h y) (g.f h y) :=
  Related.eqv (Related.trans (elT_funC P hA hB g (q := ⟨q⟩) h _)
    (fun_related g h (Related.of_eqv (elRes_elRes' P A hA (q := ⟨q⟩) h y))))

theorem funC_funT {p : (BasePreorder.lift K₁).P} {ℓ ℓ' : Nat} {A : ((core T.C n).S p).U ℓ} (hA : ℓ ≤ n)
    (hB : ℓ' ≤ n) {B : KripkeFamily (core T.C n) A ℓ'} (f : KripkeFunction (core T.C n) A B)
    {q : (BasePreorder.lift K₁).P} (h : (BasePreorder.lift K₁).le q p)
    (x : ((core T.C n).S q).El ((core T.C n).resU h A)) :
    ((core T.C n).S q).Eqv _ ((funC P hA hB (funT P hA hB f)).f h x) (f.f h x) :=
  Related.eqv ((elT_related_iff P hB _ _).mpr
    (Related.trans (elT_funC P hA hB (funT P hA hB f) h x) (funT_elRes P hA hB f h x)))

theorem funT_along {p q : (BasePreorder.lift K₁).P} (hq : (BasePreorder.lift K₁).le q p) {ℓ ℓ' : Nat}
    {A : ((core T.C n).S p).U ℓ} {A₁ : ((core T.C n).S q).U ℓ} (hA : ℓ ≤ n) (hB : ℓ' ≤ n)
    {B : KripkeFamily (core T.C n) A ℓ'} {B₁ : KripkeFamily (core T.C n) A₁ ℓ'}
    {f : KripkeFunction (core T.C n) A B} {f₁ : KripkeFunction (core T.C n) A₁ B₁}
    (c : FunctionAlong (core T.C n) hq f f₁) : FunctionAlong T.C hq (funT P hA hB f) (funT P hA hB f₁) :=
  fun {s} h' y y₁ r => (elT_related_iff P hB _ _).mp
    (c (s := ⟨s⟩) h' _ _ ((elRes'_related_iff P hA (q := ⟨s⟩) _ _ y y₁).mpr r))

theorem funC_along {p q : (BasePreorder.lift K₁).P} (hq : (BasePreorder.lift K₁).le q p) {ℓ ℓ' : Nat}
    {A : ((core T.C n).S p).U ℓ} {A₁ : ((core T.C n).S q).U ℓ} (hA : ℓ ≤ n) (hB : ℓ' ≤ n)
    {B : KripkeFamily (core T.C n) A ℓ'} {B₁ : KripkeFamily (core T.C n) A₁ ℓ'}
    {g : KripkeFunction T.C (codeT P A hA) (famT P hA hB B)}
    {g₁ : KripkeFunction T.C (codeT P A₁ hA) (famT P hA hB B₁)}
    (c : FunctionAlong T.C hq g g₁) : FunctionAlong (core T.C n) hq (funC P hA hB g) (funC P hA hB g₁) :=
  fun {_} h' y y₁ r => (elT_related_iff P hB _ _).mpr
    (Related.trans (elT_funC P hA hB g ((BasePreorder.lift K₁).trans h' hq) y)
      (Related.trans (c h' _ _ ((elRes_related_iff P hA _ _ y y₁).mp r))
        (Related.symm (elT_funC P hA hB g₁ h' y₁))))

/-! ## Relations -/

/-- **The relation of `T` of a relation of the step.** -/
noncomputable def relT {p : (BasePreorder.lift K₁).P} {ℓ : Nat} {A : ((core T.C n).S p).U ℓ} (hA : ℓ ≤ n)
    (R : KripkeRelation (core T.C n) A) : KripkeRelation T.C (codeT P A hA) where
  rel := fun {q} h x y =>
    codeT P (R.rel (q := ⟨q⟩) h (elRes' P A hA (q := ⟨q⟩) h x) (elRes' P A hA (q := ⟨q⟩) h y)) (Nat.zero_le n)
  coh := fun {q s} h h' x y x' y' rx ry => ((T.C.S s).codeEq_equiv 0).trans
    (((T.C.S s).codeEq_equiv 0).symm (codeT_res P (p := ⟨q⟩) (q := ⟨s⟩) h' _ (Nat.zero_le n)))
    ((codeT_eq_iff P _ _ (Nat.zero_le n)).mp (R.coh (q := ⟨q⟩) (s := ⟨s⟩) h h' _ _ _ _
      (elRes'_res P A hA (q := ⟨q⟩) (s := ⟨s⟩) h h' x x' rx)
      (elRes'_res P A hA (q := ⟨q⟩) (s := ⟨s⟩) h h' y y' ry)))

theorem relT_along {p q : (BasePreorder.lift K₁).P} (hq : (BasePreorder.lift K₁).le q p) {ℓ : Nat}
    {A : ((core T.C n).S p).U ℓ} {A₁ : ((core T.C n).S q).U ℓ} (hA : ℓ ≤ n)
    {R : KripkeRelation (core T.C n) A} {R₁ : KripkeRelation (core T.C n) A₁}
    (c : RelationAlong (core T.C n) hq R R₁) : RelationAlong T.C hq (relT P hA R) (relT P hA R₁) :=
  fun {s} h' x y x₁ y₁ rx ry => (codeT_eq_iff P _ _ (Nat.zero_le n)).mp
    (c (s := ⟨s⟩) h' _ _ _ _ ((elRes'_related_iff P hA (q := ⟨s⟩) _ _ x x₁).mpr rx)
      ((elRes'_related_iff P hA (q := ⟨s⟩) _ _ y y₁).mpr ry))

end Tower

end SheafModel
