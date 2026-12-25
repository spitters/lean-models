/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.StepBase
import SheafModel.TowerPi

/-!
# Dependent products of the general step from `n` universes to `n + 1`

`stepPi S : FullPi S.core`, for the data `S : StepBase Goal K n` of a step. This is `SheafModel/TowerPi.lean` with the
presheaf model replaced by the model above `S.B`.

The first part is `SheafModel/TowerConv.lean` for the general step. For codes of the step of levels up to `n`:

* `StepPi.famT S hA hB B`: the family of the model below over `S.codeT A hA` of a family `B` over `A`;
* `StepPi.funT`, `StepPi.funC`: a function of the step into `B` is a function of the model below into `famT B`, and
  conversely;
* `StepPi.relT S hA R`: the relation of the model below on `S.codeT A hA` of a relation on `A`;
* the relations along an arrow of stages correspond (`StepPi.codeAlong_iff`, `StepPi.elAlong_iff`,
  `StepPi.famT_along`, `StepPi.funT_along`, `StepPi.funC_along`, `StepPi.relT_along`).

The second part is the product, by the kind `Tower.lvl n ℓ''` of the level `ℓ'' = imax ℓ ℓ'` of the product:

* at the level `0` and the levels above `n` (`StepPi.piD`, `StepPi.lamD`, `StepPi.appD`) the product is that of the
  model above on the first components, and all the clauses are those of the model above;
* at the levels `1` to `n` (`StepPi.piL`, `StepPi.lamL`, `StepPi.appL`) the levels of the domain and of the codomain
  are at most `n` too (`Tower.Pi.le_of_imax`), and the product is that of the model below, through `codeT`, `famT`,
  `funT`, `funC`, `ofCodeT`, `ofElT` and `toElT`.
-/

set_option autoImplicit false

universe v w

namespace SheafModel

open Sheaf

namespace StepPi

variable {Goal : Prop} {K : BasePreorder.{v}} {n : Nat} (S : StepBase.{v, w} Goal K n)

/-! ## Auxiliary lemmas -/

/-- The restriction of the element of the step of an element of the model below is the element of the step of every
element related to the restriction. -/
theorem elRes'_res {p : K.P} {ℓ : Nat} (A : (S.core.S p).U ℓ) (hA : ℓ ≤ n) {q s : K.P} (h : K.le q p)
    (h' : K.le s q) (y : (S.T.C.S q).El (S.T.C.resU h (S.codeT A hA)))
    (y' : (S.T.C.S s).El (S.T.C.resU (K.trans h' h) (S.codeT A hA)))
    (r : Related (S.T.C.S s) (S.T.C.resEl h' y) y') :
    Related (S.core.S s) (S.core.resEl h' (S.elRes' A hA h y)) (S.elRes' A hA (K.trans h' h) y') :=
  (S.elT_related_iff hA _ _).mpr
    (Related.trans (S.elT_res h' hA (S.elRes' A hA h y))
      (Related.trans (S.T.C.resEl_related h' (S.elT_elRes' A hA h y))
        (Related.trans r (Related.symm (S.elT_elRes' A hA (K.trans h' h) y')))))

/-- The restriction of the element of the model below of an element of the step is the element of the model below of
every element related to the restriction. -/
theorem elRes_res {p : K.P} {ℓ : Nat} (A : (S.core.S p).U ℓ) (hA : ℓ ≤ n) {q s : K.P} (h : K.le q p)
    (h' : K.le s q) (x : (S.core.S q).El (S.core.resU h A))
    (x' : (S.core.S s).El (S.core.resU (K.trans h' h) A))
    (r : Related (S.core.S s) (S.core.resEl h' x) x') :
    Related (S.T.C.S s) (S.T.C.resEl h' (S.elRes A hA h x)) (S.elRes A hA (K.trans h' h) x') :=
  Related.trans (S.T.C.resEl_related h' (S.elRes_related A hA h x))
    (Related.trans (Related.symm (S.elT_res h' hA x))
      (Related.trans ((S.elT_related_iff hA _ _).mp r)
        (Related.symm (S.elRes_related A hA (K.trans h' h) x'))))

/-- The element of the model below of a cast of the element of the step of an element of the model below is that
element. -/
theorem elT_cast_elT' {p : K.P} {ℓ : Nat} {X Y : (S.core.S p).U ℓ} (h : ℓ ≤ n) (c : (S.core.S p).CodeEq X Y)
    (y : (S.T.C.S p).El (S.codeT X h)) :
    Related (S.T.C.S p) (S.elT Y h ((S.core.S p).cast c (S.elT' X h y))) y :=
  Related.trans
    ((S.elT_related_iff h _ _).mp (Related.symm (Related.cast (S := S.core.S p) c (S.elT' X h y))))
    (Related.of_eqv (S.elT_elT' X h y))

/-! ## Families -/

/-- **The family of the model below of a family of the step.** -/
def famT {p : K.P} {ℓ ℓ' : Nat} {A : (S.core.S p).U ℓ} (hA : ℓ ≤ n) (hB : ℓ' ≤ n)
    (B : KripkeFamily S.core A ℓ') : KripkeFamily S.T.C (S.codeT A hA) ℓ' where
  fam := fun {_} h y => S.codeT (B.fam h (S.elRes' A hA h y)) hB
  resp := fun {_} h {y y'} r => (S.codeT_eq_iff _ _ hB).mp
    (B.resp h (Related.eqv ((S.elRes'_related_iff hA h h y y').mpr (Related.of_eqv r))))
  nat := fun {_ s} h h' y => ((S.T.C.S s).codeEq_equiv ℓ').trans
    (((S.T.C.S s).codeEq_equiv ℓ').symm (S.codeT_res h' _ hB))
    ((S.codeT_eq_iff _ _ hB).mp (((S.core.S s).codeEq_equiv ℓ').trans
      (B.nat h h' (S.elRes' A hA h y))
      (B.resp_related _ _ (Related.trans (Related.symm (Related.cast _ _))
        (elRes'_res S A hA h h' y _ (Related.cast _ _))))))

/-- The value of the family of the model below at the element of the model below of an element. -/
theorem famT_elRes {p : K.P} {ℓ ℓ' : Nat} {A : (S.core.S p).U ℓ} (hA : ℓ ≤ n) (hB : ℓ' ≤ n)
    (B : KripkeFamily S.core A ℓ') {q : K.P} (h : K.le q p) (x : (S.core.S q).El (S.core.resU h A)) :
    (S.T.C.S q).CodeEq ((famT S hA hB B).fam h (S.elRes A hA h x)) (S.codeT (B.fam h x) hB) :=
  (S.codeT_eq_iff _ _ hB).mp (B.resp h (S.elRes'_elRes A hA h x))

/-- Families that restrict to each other have families of the model below that restrict to each other. -/
theorem famT_along {p q : K.P} (hq : K.le q p) {ℓ ℓ' : Nat} {A : (S.core.S p).U ℓ} {A₁ : (S.core.S q).U ℓ}
    (hA : ℓ ≤ n) (hB : ℓ' ≤ n) {B : KripkeFamily S.core A ℓ'} {B₁ : KripkeFamily S.core A₁ ℓ'}
    (c : FamilyAlong S.core hq B B₁) : FamilyAlong S.T.C hq (famT S hA hB B) (famT S hA hB B₁) :=
  fun {_} h' y y₁ r => (S.codeT_eq_iff _ _ hB).mp
    (c h' _ _ ((S.elRes'_related_iff hA _ _ y y₁).mpr r))

/-! ## Codes and elements along an arrow -/

/-- A code of the step restricts to another exactly when their codes of the model below do. -/
theorem codeAlong_iff {p q : K.P} (hq : K.le q p) {ℓ : Nat} (A : (S.core.S p).U ℓ) (A₁ : (S.core.S q).U ℓ)
    (hA : ℓ ≤ n) : CodeAlong S.core hq A A₁ ↔ CodeAlong S.T.C hq (S.codeT A hA) (S.codeT A₁ hA) :=
  ⟨fun c => ((S.T.C.S q).codeEq_equiv ℓ).trans (((S.T.C.S q).codeEq_equiv ℓ).symm (S.codeT_res hq A hA))
      ((S.codeT_eq_iff _ _ hA).mp c),
    fun c => (S.codeT_eq_iff _ _ hA).mpr (((S.T.C.S q).codeEq_equiv ℓ).trans (S.codeT_res hq A hA) c)⟩

/-- An element of the step restricts to another exactly when their elements of the model below do. -/
theorem elAlong_iff {p q : K.P} (hq : K.le q p) {ℓ : Nat} {A : (S.core.S p).U ℓ} {A₁ : (S.core.S q).U ℓ}
    (hA : ℓ ≤ n) (x : (S.core.S p).El A) (x₁ : (S.core.S q).El A₁) :
    ElAlong S.core hq x x₁ ↔ ElAlong S.T.C hq (S.elT A hA x) (S.elT A₁ hA x₁) :=
  ⟨fun r => Related.trans (Related.symm (S.elT_res hq hA x)) ((S.elT_related_iff hA _ _).mp r),
    fun r => (S.elT_related_iff hA _ _).mpr (Related.trans (S.elT_res hq hA x) r)⟩

/-! ## Functions -/

/-- **The function of the model below of a function of the step.** -/
def funT {p : K.P} {ℓ ℓ' : Nat} {A : (S.core.S p).U ℓ} (hA : ℓ ≤ n) (hB : ℓ' ≤ n)
    {B : KripkeFamily S.core A ℓ'} (f : KripkeFunction S.core A B) :
    KripkeFunction S.T.C (S.codeT A hA) (famT S hA hB B) where
  f := fun {_} h y => S.elT _ hB (f.f h (S.elRes' A hA h y))
  resp := fun {_} h {y y'} r => Related.hEqv ((S.elT_related_iff hB _ _).mp
    (Tower.fun_related f h ((S.elRes'_related_iff hA h h y y').mpr (Related.of_eqv r)))) _
  nat := fun {_ _} h h' y => Related.hEqv
    (Related.trans (Related.symm (S.elT_res h' hB _))
      ((S.elT_related_iff hB _ _).mp (Tower.fun_res_related f h h' _ _
        (elRes'_res S A hA h h' y _ (Related.cast _ _))))) _

/-- **The function of the step of a function of the model below.** -/
def funC {p : K.P} {ℓ ℓ' : Nat} {A : (S.core.S p).U ℓ} (hA : ℓ ≤ n) (hB : ℓ' ≤ n)
    {B : KripkeFamily S.core A ℓ'} (g : KripkeFunction S.T.C (S.codeT A hA) (famT S hA hB B)) :
    KripkeFunction S.core A B where
  f := fun {q} h x => (S.core.S q).cast (B.resp h (S.elRes'_elRes A hA h x))
    (S.elT' _ hB (g.f h (S.elRes A hA h x)))
  resp := fun {_} h {x x'} r => Related.hEqv ((S.elT_related_iff hB _ _).mpr
    (Related.trans (elT_cast_elT' S hB _ _)
      (Related.trans (Tower.fun_related g h ((S.elRes_related_iff hA h h x x').mp (Related.of_eqv r)))
        (Related.symm (elT_cast_elT' S hB _ _))))) _
  nat := fun {_ _} h h' x => Related.hEqv ((S.elT_related_iff hB _ _).mpr
    (Related.trans (S.elT_res h' hB _)
      (Related.trans (S.T.C.resEl_related h' (elT_cast_elT' S hB _ _))
        (Related.trans (Tower.fun_res_related g h h' _ _ (elRes_res S A hA h h' x _ (Related.cast _ _)))
          (Related.symm (elT_cast_elT' S hB _ _)))))) _

/-- The value of the function of the model below at the element of the model below of an element. -/
theorem funT_elRes {p : K.P} {ℓ ℓ' : Nat} {A : (S.core.S p).U ℓ} (hA : ℓ ≤ n) (hB : ℓ' ≤ n)
    {B : KripkeFamily S.core A ℓ'} (f : KripkeFunction S.core A B) {q : K.P} (h : K.le q p)
    (x : (S.core.S q).El (S.core.resU h A)) :
    Related (S.T.C.S q) ((funT S hA hB f).f h (S.elRes A hA h x)) (S.elT _ hB (f.f h x)) :=
  (S.elT_related_iff hB _ _).mp (Tower.fun_related f h (Related.of_eqv (S.elRes'_elRes A hA h x)))

/-- The element of the model below of the value of the function of the step. -/
theorem elT_funC {p : K.P} {ℓ ℓ' : Nat} {A : (S.core.S p).U ℓ} (hA : ℓ ≤ n) (hB : ℓ' ≤ n)
    {B : KripkeFamily S.core A ℓ'} (g : KripkeFunction S.T.C (S.codeT A hA) (famT S hA hB B)) {q : K.P}
    (h : K.le q p) (x : (S.core.S q).El (S.core.resU h A)) :
    Related (S.T.C.S q) (S.elT _ hB ((funC S hA hB g).f h x)) (g.f h (S.elRes A hA h x)) :=
  elT_cast_elT' S hB (B.resp h (S.elRes'_elRes A hA h x)) _

theorem funT_funC {p : K.P} {ℓ ℓ' : Nat} {A : (S.core.S p).U ℓ} (hA : ℓ ≤ n) (hB : ℓ' ≤ n)
    {B : KripkeFamily S.core A ℓ'} (g : KripkeFunction S.T.C (S.codeT A hA) (famT S hA hB B)) {q : K.P}
    (h : K.le q p) (y : (S.T.C.S q).El (S.T.C.resU h (S.codeT A hA))) :
    (S.T.C.S q).Eqv _ ((funT S hA hB (funC S hA hB g)).f h y) (g.f h y) :=
  Related.eqv (Related.trans (elT_funC S hA hB g h _)
    (Tower.fun_related g h (Related.of_eqv (S.elRes_elRes' A hA h y))))

theorem funC_funT {p : K.P} {ℓ ℓ' : Nat} {A : (S.core.S p).U ℓ} (hA : ℓ ≤ n) (hB : ℓ' ≤ n)
    {B : KripkeFamily S.core A ℓ'} (f : KripkeFunction S.core A B) {q : K.P} (h : K.le q p)
    (x : (S.core.S q).El (S.core.resU h A)) :
    (S.core.S q).Eqv _ ((funC S hA hB (funT S hA hB f)).f h x) (f.f h x) :=
  Related.eqv ((S.elT_related_iff hB _ _).mpr
    (Related.trans (elT_funC S hA hB (funT S hA hB f) h x) (funT_elRes S hA hB f h x)))

theorem funT_along {p q : K.P} (hq : K.le q p) {ℓ ℓ' : Nat} {A : (S.core.S p).U ℓ} {A₁ : (S.core.S q).U ℓ}
    (hA : ℓ ≤ n) (hB : ℓ' ≤ n) {B : KripkeFamily S.core A ℓ'} {B₁ : KripkeFamily S.core A₁ ℓ'}
    {f : KripkeFunction S.core A B} {f₁ : KripkeFunction S.core A₁ B₁}
    (c : FunctionAlong S.core hq f f₁) : FunctionAlong S.T.C hq (funT S hA hB f) (funT S hA hB f₁) :=
  fun {_} h' y y₁ r => (S.elT_related_iff hB _ _).mp
    (c h' _ _ ((S.elRes'_related_iff hA _ _ y y₁).mpr r))

theorem funC_along {p q : K.P} (hq : K.le q p) {ℓ ℓ' : Nat} {A : (S.core.S p).U ℓ} {A₁ : (S.core.S q).U ℓ}
    (hA : ℓ ≤ n) (hB : ℓ' ≤ n) {B : KripkeFamily S.core A ℓ'} {B₁ : KripkeFamily S.core A₁ ℓ'}
    {g : KripkeFunction S.T.C (S.codeT A hA) (famT S hA hB B)}
    {g₁ : KripkeFunction S.T.C (S.codeT A₁ hA) (famT S hA hB B₁)}
    (c : FunctionAlong S.T.C hq g g₁) : FunctionAlong S.core hq (funC S hA hB g) (funC S hA hB g₁) :=
  fun {_} h' y y₁ r => (S.elT_related_iff hB _ _).mpr
    (Related.trans (elT_funC S hA hB g (K.trans h' hq) y)
      (Related.trans (c h' _ _ ((S.elRes_related_iff hA _ _ y y₁).mp r))
        (Related.symm (elT_funC S hA hB g₁ h' y₁))))

/-! ## Relations -/

/-- **The relation of the model below of a relation of the step.** -/
def relT {p : K.P} {ℓ : Nat} {A : (S.core.S p).U ℓ} (hA : ℓ ≤ n) (R : KripkeRelation S.core A) :
    KripkeRelation S.T.C (S.codeT A hA) where
  rel := fun {_} h x y => S.codeT (R.rel h (S.elRes' A hA h x) (S.elRes' A hA h y)) (Nat.zero_le n)
  coh := fun {_ s} h h' x y x' y' rx ry => ((S.T.C.S s).codeEq_equiv 0).trans
    (((S.T.C.S s).codeEq_equiv 0).symm (S.codeT_res h' _ (Nat.zero_le n)))
    ((S.codeT_eq_iff _ _ (Nat.zero_le n)).mp (R.coh h h' _ _ _ _
      (elRes'_res S A hA h h' x x' rx) (elRes'_res S A hA h h' y y' ry)))

theorem relT_along {p q : K.P} (hq : K.le q p) {ℓ : Nat} {A : (S.core.S p).U ℓ} {A₁ : (S.core.S q).U ℓ}
    (hA : ℓ ≤ n) {R : KripkeRelation S.core A} {R₁ : KripkeRelation S.core A₁}
    (c : RelationAlong S.core hq R R₁) : RelationAlong S.T.C hq (relT S hA R) (relT S hA R₁) :=
  fun {_} h' x y x₁ y₁ rx ry => (S.codeT_eq_iff _ _ (Nat.zero_le n)).mp
    (c h' _ _ _ _ ((S.elRes'_related_iff hA _ _ x x₁).mpr rx) ((S.elRes'_related_iff hA _ _ y y₁).mpr ry))

/-! ## The direct path: the product of the model above -/

/-- The product at a level formed directly: that of the model above. -/
def piD {p : K.P} {ℓ ℓ' ℓ'' : Nat} (hd : ℓ'' = 0 ∨ n < ℓ'') (e : ℓ'' = TypeTheory.imax ℓ ℓ')
    (A : (S.core.S p).U ℓ) (B : KripkeFamily S.core A ℓ') : (S.core.S p).U ℓ'' :=
  StepBase.hiCode (S.B.pi.pi e A.1 (S.deco.famFst B)) hd

/-- The abstraction at a level formed directly. -/
def lamD {p : K.P} {ℓ ℓ' ℓ'' : Nat} (hd : ℓ'' = 0 ∨ n < ℓ'') (e : ℓ'' = TypeTheory.imax ℓ ℓ')
    {A : (S.core.S p).U ℓ} {B : KripkeFamily S.core A ℓ'} (f : KripkeFunction S.core A B) :
    (S.core.S p).El (piD S hd e A B) :=
  S.B.pi.lam e (S.deco.funFst f)

/-- The application at a level formed directly. -/
def appD {p : K.P} {ℓ ℓ' ℓ'' : Nat} (hd : ℓ'' = 0 ∨ n < ℓ'') (e : ℓ'' = TypeTheory.imax ℓ ℓ')
    {A : (S.core.S p).U ℓ} {B : KripkeFamily S.core A ℓ'} (F : (S.core.S p).El (piD S hd e A B)) :
    KripkeFunction S.core A B :=
  S.deco.funOfFst (S.B.pi.app e F)

theorem piD_along {p q : K.P} (h : K.le q p) {ℓ ℓ' ℓ'' : Nat} (hd : ℓ'' = 0 ∨ n < ℓ'')
    (e : ℓ'' = TypeTheory.imax ℓ ℓ') {A : (S.core.S p).U ℓ} {A₁ : (S.core.S q).U ℓ}
    {B : KripkeFamily S.core A ℓ'} {B₁ : KripkeFamily S.core A₁ ℓ'} (cA : CodeAlong S.core h A A₁)
    (cB : FamilyAlong S.core h B B₁) : CodeAlong S.core h (piD S hd e A B) (piD S hd e A₁ B₁) :=
  S.B.pi.pi_along h e (A := A.1) (A₁ := A₁.1) (B := S.deco.famFst B) (B₁ := S.deco.famFst B₁) cA
    (fun h' y y₁ r => cB h' y y₁ r)

theorem appD_along {p q : K.P} (h : K.le q p) {ℓ ℓ' ℓ'' : Nat} (hd : ℓ'' = 0 ∨ n < ℓ'')
    (e : ℓ'' = TypeTheory.imax ℓ ℓ') {A : (S.core.S p).U ℓ} {A₁ : (S.core.S q).U ℓ}
    {B : KripkeFamily S.core A ℓ'} {B₁ : KripkeFamily S.core A₁ ℓ'} (cA : CodeAlong S.core h A A₁)
    (cB : FamilyAlong S.core h B B₁) (F : (S.core.S p).El (piD S hd e A B))
    (F₁ : (S.core.S q).El (piD S hd e A₁ B₁)) (r : ElAlong S.core h F F₁) :
    FunctionAlong S.core h (appD S hd e F) (appD S hd e F₁) :=
  fun h' y y₁ ry => S.B.pi.app_along h e (A := A.1) (A₁ := A₁.1) (B := S.deco.famFst B)
    (B₁ := S.deco.famFst B₁) cA (fun h' y y₁ r => cB h' y y₁ r) F F₁ r h' y y₁ ry

theorem appD_related {p : K.P} {ℓ ℓ' ℓ'' : Nat} (hd : ℓ'' = 0 ∨ n < ℓ'') (e : ℓ'' = TypeTheory.imax ℓ ℓ')
    {A A₁ : (S.core.S p).U ℓ} {B : KripkeFamily S.core A ℓ'} {B₁ : KripkeFamily S.core A₁ ℓ'}
    (F : (S.core.S p).El (piD S hd e A B)) (F₁ : (S.core.S p).El (piD S hd e A₁ B₁))
    (cA : (S.core.S p).CodeEq A A₁) (r : Related (S.core.S p) F F₁) {q : K.P} (h : K.le q p)
    (y : (S.core.S q).El (S.core.resU h A)) (y₁ : (S.core.S q).El (S.core.resU h A₁))
    (ry : Related (S.core.S q) y y₁) :
    Related (S.core.S q) ((appD S hd e F).f h y) ((appD S hd e F₁).f h y₁) :=
  S.B.pi.app_related e (A := A.1) (A₁ := A₁.1) (B := S.deco.famFst B) (B₁ := S.deco.famFst B₁) F F₁ cA r h y
    y₁ ry

theorem betaD {p : K.P} {ℓ ℓ' ℓ'' : Nat} (hd : ℓ'' = 0 ∨ n < ℓ'') (e : ℓ'' = TypeTheory.imax ℓ ℓ')
    {A : (S.core.S p).U ℓ} {B : KripkeFamily S.core A ℓ'} (f : KripkeFunction S.core A B) {q : K.P}
    (h : K.le q p) (y : (S.core.S q).El (S.core.resU h A)) :
    (S.core.S q).Eqv _ ((appD S hd e (lamD S hd e f)).f h y) (f.f h y) :=
  S.B.pi.beta e (A := A.1) (B := S.deco.famFst B) (S.deco.funFst f) h y

theorem extD {p : K.P} {ℓ ℓ' ℓ'' : Nat} (hd : ℓ'' = 0 ∨ n < ℓ'') (e : ℓ'' = TypeTheory.imax ℓ ℓ')
    {A : (S.core.S p).U ℓ} {B : KripkeFamily S.core A ℓ'} (F G : (S.core.S p).El (piD S hd e A B))
    (H : ∀ {q : K.P} (h : K.le q p) (y : (S.core.S q).El (S.core.resU h A)),
      (S.core.S q).Eqv _ ((appD S hd e F).f h y) ((appD S hd e G).f h y)) :
    (S.core.S p).Eqv _ F G :=
  S.B.pi.ext e (A := A.1) (B := S.deco.famFst B) F G (fun h y => H h y)

/-! ## The low path: the product of the model below -/

/-- The product at a level from `1` to `n`: that of the model below. -/
def piL {p : K.P} {ℓ ℓ' ℓ'' : Nat} (hA : ℓ ≤ n) (hB : ℓ' ≤ n) (h₂ : ℓ'' ≤ n) (e : ℓ'' = TypeTheory.imax ℓ ℓ')
    (A : (S.core.S p).U ℓ) (B : KripkeFamily S.core A ℓ') : (S.core.S p).U ℓ'' :=
  S.ofCodeT (S.T.pi.pi e (S.codeT A hA) (famT S hA hB B)) h₂

/-- The abstraction at a level from `1` to `n`. -/
def lamL {p : K.P} {ℓ ℓ' ℓ'' : Nat} (hA : ℓ ≤ n) (hB : ℓ' ≤ n) (h₂ : ℓ'' ≤ n) (e : ℓ'' = TypeTheory.imax ℓ ℓ')
    {A : (S.core.S p).U ℓ} {B : KripkeFamily S.core A ℓ'} (f : KripkeFunction S.core A B) :
    (S.core.S p).El (piL S hA hB h₂ e A B) :=
  S.ofElT h₂ (S.T.pi.lam e (funT S hA hB f))

/-- The application at a level from `1` to `n`. -/
def appL {p : K.P} {ℓ ℓ' ℓ'' : Nat} (hA : ℓ ≤ n) (hB : ℓ' ≤ n) (h₂ : ℓ'' ≤ n) (e : ℓ'' = TypeTheory.imax ℓ ℓ')
    {A : (S.core.S p).U ℓ} {B : KripkeFamily S.core A ℓ'} (F : (S.core.S p).El (piL S hA hB h₂ e A B)) :
    KripkeFunction S.core A B :=
  funC S hA hB (S.T.pi.app e (S.toElT h₂ F))

theorem piL_along {p q : K.P} (h : K.le q p) {ℓ ℓ' ℓ'' : Nat} (hA : ℓ ≤ n) (hB : ℓ' ≤ n) (h₂ : ℓ'' ≤ n)
    (e : ℓ'' = TypeTheory.imax ℓ ℓ') {A : (S.core.S p).U ℓ} {A₁ : (S.core.S q).U ℓ}
    {B : KripkeFamily S.core A ℓ'} {B₁ : KripkeFamily S.core A₁ ℓ'} (cA : CodeAlong S.core h A A₁)
    (cB : FamilyAlong S.core h B B₁) : CodeAlong S.core h (piL S hA hB h₂ e A B) (piL S hA hB h₂ e A₁ B₁) :=
  ((S.core.S q).codeEq_equiv ℓ'').trans (S.ofCodeT_res h _ h₂)
    (S.ofCodeT_congr h₂ (S.T.pi.pi_along h e ((codeAlong_iff S h A A₁ hA).mp cA) (famT_along S h hA hB cB)))

/-- The elements of the model below of elements that restrict to each other restrict to each other. -/
theorem toElT_along {p q : K.P} (h : K.le q p) {ℓ : Nat} {X : (S.T.C.S p).U ℓ} {X₁ : (S.T.C.S q).U ℓ}
    (h₂ : ℓ ≤ n) (F : (S.core.S p).El (S.ofCodeT X h₂)) (F₁ : (S.core.S q).El (S.ofCodeT X₁ h₂))
    (r : ElAlong S.core h F F₁) : ElAlong S.T.C h (S.toElT h₂ F) (S.toElT h₂ F₁) :=
  Related.trans (S.T.C.resEl_related h (S.toElT_related h₂ F))
    (Related.trans ((elAlong_iff S h h₂ F F₁).mp r) (Related.symm (S.toElT_related h₂ F₁)))

theorem appL_along {p q : K.P} (h : K.le q p) {ℓ ℓ' ℓ'' : Nat} (hA : ℓ ≤ n) (hB : ℓ' ≤ n) (h₂ : ℓ'' ≤ n)
    (e : ℓ'' = TypeTheory.imax ℓ ℓ') {A : (S.core.S p).U ℓ} {A₁ : (S.core.S q).U ℓ}
    {B : KripkeFamily S.core A ℓ'} {B₁ : KripkeFamily S.core A₁ ℓ'} (cA : CodeAlong S.core h A A₁)
    (cB : FamilyAlong S.core h B B₁) (F : (S.core.S p).El (piL S hA hB h₂ e A B))
    (F₁ : (S.core.S q).El (piL S hA hB h₂ e A₁ B₁)) (r : ElAlong S.core h F F₁) :
    FunctionAlong S.core h (appL S hA hB h₂ e F) (appL S hA hB h₂ e F₁) :=
  funC_along S h hA hB (S.T.pi.app_along h e ((codeAlong_iff S h A A₁ hA).mp cA) (famT_along S h hA hB cB)
    (S.toElT h₂ F) (S.toElT h₂ F₁) (toElT_along S h h₂ F F₁ r))

theorem appL_related {p : K.P} {ℓ ℓ' ℓ'' : Nat} (hA : ℓ ≤ n) (hB : ℓ' ≤ n) (h₂ : ℓ'' ≤ n)
    (e : ℓ'' = TypeTheory.imax ℓ ℓ') {A A₁ : (S.core.S p).U ℓ} {B : KripkeFamily S.core A ℓ'}
    {B₁ : KripkeFamily S.core A₁ ℓ'} (F : (S.core.S p).El (piL S hA hB h₂ e A B))
    (F₁ : (S.core.S p).El (piL S hA hB h₂ e A₁ B₁)) (cA : (S.core.S p).CodeEq A A₁)
    (r : Related (S.core.S p) F F₁) {q : K.P} (h : K.le q p) (y : (S.core.S q).El (S.core.resU h A))
    (y₁ : (S.core.S q).El (S.core.resU h A₁)) (ry : Related (S.core.S q) y y₁) :
    Related (S.core.S q) ((appL S hA hB h₂ e F).f h y) ((appL S hA hB h₂ e F₁).f h y₁) :=
  (S.elT_related_iff hB _ _).mpr
    (Related.trans (elT_funC S hA hB (S.T.pi.app e (S.toElT h₂ F)) h y)
      (Related.trans
        (S.T.pi.app_related e (S.toElT h₂ F) (S.toElT h₂ F₁) ((S.codeT_eq_iff A A₁ hA).mp cA)
          (Related.trans (S.toElT_related h₂ F)
            (Related.trans ((S.elT_related_iff h₂ F F₁).mp r) (Related.symm (S.toElT_related h₂ F₁))))
          h (S.elRes A hA h y) (S.elRes A₁ hA h y₁) ((S.elRes_related_iff hA h h y y₁).mp ry))
        (Related.symm (elT_funC S hA hB (S.T.pi.app e (S.toElT h₂ F₁)) h y₁))))

theorem betaL {p : K.P} {ℓ ℓ' ℓ'' : Nat} (hA : ℓ ≤ n) (hB : ℓ' ≤ n) (h₂ : ℓ'' ≤ n)
    (e : ℓ'' = TypeTheory.imax ℓ ℓ') {A : (S.core.S p).U ℓ} {B : KripkeFamily S.core A ℓ'}
    (f : KripkeFunction S.core A B) {q : K.P} (h : K.le q p) (y : (S.core.S q).El (S.core.resU h A)) :
    (S.core.S q).Eqv _ ((appL S hA hB h₂ e (lamL S hA hB h₂ e f)).f h y) (f.f h y) :=
  Related.eqv ((S.elT_related_iff hB _ _).mpr
    (Related.trans (elT_funC S hA hB (S.T.pi.app e (S.toElT h₂ (lamL S hA hB h₂ e f))) h y)
      (Related.trans
        (S.T.pi.app_related e (S.toElT h₂ (lamL S hA hB h₂ e f)) (S.T.pi.lam e (funT S hA hB f))
          ((S.T.C.S p).codeEq_refl _) (Related.of_eqv (S.toElT_ofElT h₂ _)) h (S.elRes A hA h y)
          (S.elRes A hA h y) (Related.refl _))
        (Related.trans (Related.of_eqv (S.T.pi.beta e (funT S hA hB f) h (S.elRes A hA h y)))
          (funT_elRes S hA hB f h y)))))

theorem extL {p : K.P} {ℓ ℓ' ℓ'' : Nat} (hA : ℓ ≤ n) (hB : ℓ' ≤ n) (h₂ : ℓ'' ≤ n)
    (e : ℓ'' = TypeTheory.imax ℓ ℓ') {A : (S.core.S p).U ℓ} {B : KripkeFamily S.core A ℓ'}
    (F G : (S.core.S p).El (piL S hA hB h₂ e A B))
    (H : ∀ {q : K.P} (h : K.le q p) (y : (S.core.S q).El (S.core.resU h A)),
      (S.core.S q).Eqv _ ((appL S hA hB h₂ e F).f h y) ((appL S hA hB h₂ e G).f h y)) :
    (S.core.S p).Eqv _ F G := by
  have key : (S.T.C.S p).Eqv _ (S.toElT h₂ F) (S.toElT h₂ G) := by
    refine S.T.pi.ext e _ _ ?_
    intro q h y
    have r1 : Related (S.T.C.S q) ((funT S hA hB (funC S hA hB (S.T.pi.app e (S.toElT h₂ F)))).f h y)
        ((funT S hA hB (funC S hA hB (S.T.pi.app e (S.toElT h₂ G)))).f h y) :=
      (S.elT_related_iff hB _ _).mp (Related.of_eqv (H h (S.elRes' A hA h y)))
    exact Related.eqv (Related.trans (Related.symm (Related.of_eqv (funT_funC S hA hB _ h y)))
      (Related.trans r1 (Related.of_eqv (funT_funC S hA hB _ h y))))
  exact Related.eqv ((S.elT_related_iff h₂ F G).mpr (Related.trans (Related.symm (S.toElT_related h₂ F))
    (Related.trans (Related.of_eqv key) (S.toElT_related h₂ G))))

/-! ## The two paths together -/

/-- The product, by the kind of its level. -/
def piK {p : K.P} {ℓ ℓ' ℓ'' : Nat} :
    Tower.Lvl n ℓ'' → ℓ'' = TypeTheory.imax ℓ ℓ' → (A : (S.core.S p).U ℓ) → KripkeFamily S.core A ℓ' →
      (S.core.S p).U ℓ''
  | .direct hd, e, A, B => piD S hd e A B
  | .low h₁ h₂, e, A, B => piL S (Tower.Pi.le_of_imax e h₁ h₂).1 (Tower.Pi.le_of_imax e h₁ h₂).2 h₂ e A B

/-- The abstraction, by the kind of the level of the product. -/
def lamK {p : K.P} {ℓ ℓ' ℓ'' : Nat} :
    (d : Tower.Lvl n ℓ'') → (e : ℓ'' = TypeTheory.imax ℓ ℓ') → {A : (S.core.S p).U ℓ} →
      {B : KripkeFamily S.core A ℓ'} → KripkeFunction S.core A B → (S.core.S p).El (piK S d e A B)
  | .direct hd, e, _, _, f => lamD S hd e f
  | .low h₁ h₂, e, _, _, f => lamL S (Tower.Pi.le_of_imax e h₁ h₂).1 (Tower.Pi.le_of_imax e h₁ h₂).2 h₂ e f

/-- The application, by the kind of the level of the product. -/
def appK {p : K.P} {ℓ ℓ' ℓ'' : Nat} :
    (d : Tower.Lvl n ℓ'') → (e : ℓ'' = TypeTheory.imax ℓ ℓ') → {A : (S.core.S p).U ℓ} →
      {B : KripkeFamily S.core A ℓ'} → (S.core.S p).El (piK S d e A B) → KripkeFunction S.core A B
  | .direct hd, e, _, _, F => appD S hd e F
  | .low h₁ h₂, e, _, _, F => appL S (Tower.Pi.le_of_imax e h₁ h₂).1 (Tower.Pi.le_of_imax e h₁ h₂).2 h₂ e F

end StepPi

/-- **Dependent products of the general step**: those of the model above at the level `0` and the levels above `n`,
those of the model below at the levels `1` to `n`. -/
def stepPi {Goal : Prop} {K : BasePreorder.{v}} {n : Nat} (S : StepBase.{v, w} Goal K n) : FullPi S.core where
  pi := fun {_ _ _ ℓ''} e A B => StepPi.piK S (Tower.lvl n ℓ'') e A B
  lam := fun {_ _ _ ℓ''} e {_ _} f => StepPi.lamK S (Tower.lvl n ℓ'') e f
  app := fun {_ _ _ ℓ''} e {_ _} F => StepPi.appK S (Tower.lvl n ℓ'') e F
  pi_along := fun {_ _} h {_ _ ℓ''} e {_ _ _ _} cA cB =>
    match Tower.lvl n ℓ'' with
    | .direct hd => StepPi.piD_along S h hd e cA cB
    | .low _ h₂ => StepPi.piL_along S h _ _ h₂ e cA cB
  app_along := fun {_ _} h {_ _ ℓ''} e {_ _ _ _} cA cB =>
    match Tower.lvl n ℓ'' with
    | .direct hd => fun F F₁ r => StepPi.appD_along S h hd e cA cB F F₁ r
    | .low _ h₂ => fun F F₁ r => StepPi.appL_along S h _ _ h₂ e cA cB F F₁ r
  app_related := fun {_ _ _ ℓ''} e {_ _ _ _} =>
    match Tower.lvl n ℓ'' with
    | .direct hd => fun F F₁ cA r {_} h y y₁ ry => StepPi.appD_related S hd e F F₁ cA r h y y₁ ry
    | .low _ h₂ => fun F F₁ cA r {_} h y y₁ ry => StepPi.appL_related S _ _ h₂ e F F₁ cA r h y y₁ ry
  beta := fun {_ _ _ ℓ''} e {_ _} =>
    match Tower.lvl n ℓ'' with
    | .direct hd => fun f {_} h y => StepPi.betaD S hd e f h y
    | .low _ h₂ => fun f {_} h y => StepPi.betaL S _ _ h₂ e f h y
  ext := fun {_ _ _ ℓ''} e {_ _} =>
    match Tower.lvl n ℓ'' with
    | .direct hd => fun F G H => StepPi.extD S hd e F G H
    | .low _ h₂ => fun F G H => StepPi.extL S _ _ h₂ e F G H

end SheafModel
