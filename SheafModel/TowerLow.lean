/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.TowerCore
import SheafModel.TowerFibre

/-!
# The levels up to `n` of the step are those of the model below

For the core `Tower.core T.C n` of the step over the formers `T` of a full model with `n` universes whose propositions are
the sieves (`P : PropSieve T.C`):

* `codeT P A h : (T.C.S p.down).U ℓ`, the code of `T` of a code `A` of level `ℓ ≤ n`; two codes are equal exactly when
  their codes of `T` are (`codeT_eq_iff`), and the code of a restriction is the restriction (`codeT_res`);
* `elT`, `elT'`: the elements of `A` and of `codeT P A h` correspond, with `elT_related_iff`, `elT_elT'`, `elT'_elT`,
  `elT_res`;
* `ofCodeT P X h`, the code of the step of a code `X` of `T` of level `ℓ ≤ n`, with `codeT_ofCodeT`; `ofElT`, `toElT` on
  elements.

At level `0` the correspondence is `PropSieve`: a sieve has a code of `T`, and a code of `T` of level `0` is the code of
the sieve of the stages at which it has an element (`PropSieve.ofSieve_sieveOf`).
-/

set_option autoImplicit false

universe u v w

namespace SheafModel

open Sheaf Sheaf.Code
open Sheaf.Setoid (CodedSetoid CodedSetoid.carrier CodedSetoid.code SmallSetoid)

/-! ## Propositions and sieves -/

section PropSieve

variable {K : BasePreorder.{v}} {C : KripkeCore.{v, w} K}

/-- Two elements of equal codes of level `0` are related. -/
theorem related_of_prop {p : K.P} {A B : (C.S p).U 0} (c : (C.S p).CodeEq A B) (x : (C.S p).El A)
    (y : (C.S p).El B) : Related (C.S p) x y :=
  ⟨c, C.prop_irrel _ _⟩

variable (P : PropSieve C)

/-- An element of the restriction of the code of a sieve, from a proof that the sieve contains the stage. -/
def PropSieve.prfRes {p q : K.P} (h : K.le q p) (S : Sieve K p) (x : S.1 q h) : (C.S q).El (C.resU h (P.ofSieve S)) :=
  (C.S q).cast (((C.S q).codeEq_equiv 0).symm (P.res h S)) (P.prf (Sieve.res h S) x)

/-- The sieve contains a stage at which the restriction of its code has an element. -/
theorem PropSieve.holdsRes {p q : K.P} (h : K.le q p) (S : Sieve K p) (x : (C.S q).El (C.resU h (P.ofSieve S))) :
    S.1 q h :=
  P.holds (Sieve.res h S) ((C.S q).cast (P.res h S) x)

/-- Sieves with equal codes are equal. -/
theorem PropSieve.ofSieve_inj {p : K.P} {S S' : Sieve K p} (c : (C.S p).CodeEq (P.ofSieve S) (P.ofSieve S'))
    {q : K.P} (h : K.le q p) : S.1 q h ↔ S'.1 q h :=
  ⟨fun x => P.holdsRes h S' ((C.S q).cast (C.resU_congr h c) (P.prfRes h S x)),
    fun x => P.holdsRes h S ((C.S q).cast (C.resU_congr h (((C.S p).codeEq_equiv 0).symm c)) (P.prfRes h S' x))⟩

/-- Equal sieves have equal codes, by extensionality of propositions. -/
theorem PropSieve.ofSieve_congr
    (pe : ∀ {p : K.P} {A B : (C.S p).U 0},
      (∀ {q : K.P} (h : K.le q p), (C.S q).El (C.resU h A) → (C.S q).El (C.resU h B)) →
      (∀ {q : K.P} (h : K.le q p), (C.S q).El (C.resU h B) → (C.S q).El (C.resU h A)) → (C.S p).CodeEq A B)
    {p : K.P} {S S' : Sieve K p} (e : ∀ {q : K.P} (h : K.le q p), S.1 q h ↔ S'.1 q h) :
    (C.S p).CodeEq (P.ofSieve S) (P.ofSieve S') :=
  pe (fun h x => P.prfRes h S' ((e h).mp (P.holdsRes h S x)))
    (fun h x => P.prfRes h S ((e h).mpr (P.holdsRes h S' x)))

/-- The sieve of the stages at which a code of level `0` has an element. -/
def PropSieve.sieveOf {p : K.P} (A : (C.S p).U 0) : Sieve K p :=
  ⟨fun q h => Nonempty ((C.S q).El (C.resU h A)),
    fun _ s h h' x => x.elim fun x => ⟨(C.S s).cast (C.resU_trans h h' A) (C.resEl h' x)⟩⟩

/-- **A code of level `0` is the code of its sieve.** -/
theorem PropSieve.ofSieve_sieveOf
    (pe : ∀ {p : K.P} {A B : (C.S p).U 0},
      (∀ {q : K.P} (h : K.le q p), (C.S q).El (C.resU h A) → (C.S q).El (C.resU h B)) →
      (∀ {q : K.P} (h : K.le q p), (C.S q).El (C.resU h B) → (C.S q).El (C.resU h A)) → (C.S p).CodeEq A B)
    {p : K.P} (A : (C.S p).U 0) : (C.S p).CodeEq (P.ofSieve (PropSieve.sieveOf A)) A :=
  pe (fun h x => P.out _ (P.holdsRes h (PropSieve.sieveOf A) x))
    (fun h x => P.prfRes h (PropSieve.sieveOf A) ⟨x⟩)

end PropSieve

namespace Tower

open PresheafModel Fibre

variable {K₁ : BasePreorder.{u + 1}} {n : Nat} {T : FullFormers.{u + 1, u + 1} False K₁ n} (P : PropSieve T.C)

/-! ## The code of `T` of a code of a level up to `n` -/

/-- The code of `T` of a name. -/
def NameS.codeT {p : (BasePreorder.lift K₁).P} {ℓ : Nat} :
    {F : CodePresheaf (BasePreorder.lift K₁) p} → NameS T.C n p ℓ F → ℓ + 1 ≤ n → (T.C.S p.down).U (ℓ + 1)
  | _, .lo hp X _, _ => T.C.resU hp X
  | _, .hi h _, h' => absurd h' (Nat.not_le_of_lt h)

/-- The element of `T` of an element of a named code. -/
noncomputable def NameS.elT {p : (BasePreorder.lift K₁).P} {ℓ : Nat} :
    {F : CodePresheaf (BasePreorder.lift K₁) p} → (nm : NameS T.C n p ℓ F) → (h : ℓ + 1 ≤ n) →
      El₁ F → (T.C.S p.down).El (nm.codeT h)
  | _, .lo _ _ _, _, x => toT x
  | _, .hi h _, h', _ => absurd h' (Nat.not_le_of_lt h)

/-- The element of a named code of an element of `T`. -/
noncomputable def NameS.elT' {p : (BasePreorder.lift K₁).P} {ℓ : Nat} :
    {F : CodePresheaf (BasePreorder.lift K₁) p} → (nm : NameS T.C n p ℓ F) → (h : ℓ + 1 ≤ n) →
      (T.C.S p.down).El (nm.codeT h) → El₁ F
  | _, .lo _ _ _, _, y => ofT y
  | _, .hi h _, h', _ => absurd h' (Nat.not_le_of_lt h)

/-- **The code of `T` of a code of the step of a level up to `n`**: the code of the sieve at level `0`, the named
code of `T` at the levels above. -/
def codeT {p : (BasePreorder.lift K₁).P} : {ℓ : Nat} → ((core T.C n).S p).U ℓ → ℓ ≤ n → (T.C.S p.down).U ℓ
  | 0, A, _ => P.ofSieve (sieveDown A.1)
  | _ + 1, A, h => NameS.codeT A.2 h

/-- The element of `T` of an element of a code of a level up to `n`. -/
noncomputable def elT {p : (BasePreorder.lift K₁).P} :
    {ℓ : Nat} → (A : ((core T.C n).S p).U ℓ) → (h : ℓ ≤ n) → ((core T.C n).S p).El A →
      (T.C.S p.down).El (codeT P A h)
  | 0, A, _, x => P.prf (sieveDown A.1) ((propCode_rel x.down.1 x.down.1).mp x.down.2)
  | _ + 1, A, h, x => NameS.elT A.2 h x

/-- The element of a code of a level up to `n` of an element of `T`. -/
noncomputable def elT' {p : (BasePreorder.lift K₁).P} :
    {ℓ : Nat} → (A : ((core T.C n).S p).U ℓ) → (h : ℓ ≤ n) → (T.C.S p.down).El (codeT P A h) →
      ((core T.C n).S p).El A
  | 0, A, _, y => ⟨⟨PUnit.unit, (propCode_rel _ _).mpr (P.holds (sieveDown A.1) y)⟩⟩
  | _ + 1, A, h, y => NameS.elT' A.2 h y

/-- **Two codes of a level up to `n` are equal exactly when their codes of `T` are.** -/
theorem codeT_eq_iff {p : (BasePreorder.lift K₁).P} {ℓ : Nat} (A B : ((core T.C n).S p).U ℓ) (h : ℓ ≤ n) :
    ((core T.C n).S p).CodeEq A B ↔ (T.C.S p.down).CodeEq (codeT P A h) (codeT P B h) := by
  cases ℓ with
  | zero =>
    exact ⟨fun c => P.ofSieve_congr T.prop_ext
        (fun {q} hq => (sieveCode_rel ((BasePreorder.lift K₁).refl p) A.1 B.1).mp c ⟨q⟩ hq),
      fun c => (sieveCode_rel ((BasePreorder.lift K₁).refl p) A.1 B.1).mpr (fun _ h' => P.ofSieve_inj c h')⟩
  | succ ℓ =>
    obtain ⟨A, a⟩ := A
    obtain ⟨B, b⟩ := B
    cases a with
    | lo hp X hn =>
      cases b with
      | lo hp' Y hn' => exact fib_rel_iff hp hp' ((BasePreorder.lift K₁).refl p) X Y
      | hi hn' F => exact absurd h (Nat.not_le_of_lt hn')
    | hi hn F => exact absurd h (Nat.not_le_of_lt hn)

/-- **The code of `T` of a restriction is the restriction of the code of `T`.** -/
theorem codeT_res {p q : (BasePreorder.lift K₁).P} (hq : (BasePreorder.lift K₁).le q p) {ℓ : Nat}
    (A : ((core T.C n).S p).U ℓ) (h : ℓ ≤ n) :
    (T.C.S q.down).CodeEq (codeT P ((core T.C n).resU hq A) h) (T.C.resU hq (codeT P A h)) := by
  cases ℓ with
  | zero => exact ((T.C.S q.down).codeEq_equiv 0).symm (P.res hq (sieveDown A.1))
  | succ ℓ =>
    obtain ⟨A, a⟩ := A
    cases a with
    | lo hp X hn => exact ((T.C.S q.down).codeEq_equiv _).symm (T.C.resU_trans hp hq X)
    | hi hn F => exact absurd h (Nat.not_le_of_lt hn)

/-- **Two elements of codes of a level up to `n` are related exactly when their elements of `T` are.** -/
theorem elT_related_iff {p : (BasePreorder.lift K₁).P} {ℓ : Nat} {A B : ((core T.C n).S p).U ℓ} (h : ℓ ≤ n)
    (x : ((core T.C n).S p).El A) (y : ((core T.C n).S p).El B) :
    Related ((core T.C n).S p) x y ↔ Related (T.C.S p.down) (elT P A h x) (elT P B h y) := by
  cases ℓ with
  | zero =>
    exact ⟨fun r => related_of_prop ((codeT_eq_iff P A B h).mp r.codeEq) _ _,
      fun r => related_of_prop (C := core T.C n) ((codeT_eq_iff P A B h).mpr r.codeEq) x y⟩
  | succ ℓ =>
    obtain ⟨A, a⟩ := A
    obtain ⟨B, b⟩ := B
    cases a with
    | lo hp X hn =>
      cases b with
      | lo hp' Y hn' =>
        exact ⟨fun r => (toT_related_iff x y).mpr
            ((related_iff (ℓ := ℓ + 1) (A := fib T.C hp X) (B := fib T.C hp' Y) x y).mp r).2,
          fun r => (related_iff (ℓ := ℓ + 1) (A := fib T.C hp X) (B := fib T.C hp' Y) x y).mpr
            ⟨(fib_rel_iff hp hp' ((BasePreorder.lift K₁).refl p) X Y).mpr r.codeEq, (toT_related_iff x y).mp r⟩⟩
      | hi hn' F => exact absurd h (Nat.not_le_of_lt hn')
    | hi hn F => exact absurd h (Nat.not_le_of_lt hn)

theorem elT_elT' {p : (BasePreorder.lift K₁).P} {ℓ : Nat} (A : ((core T.C n).S p).U ℓ) (h : ℓ ≤ n)
    (y : (T.C.S p.down).El (codeT P A h)) : (T.C.S p.down).Eqv _ (elT P A h (elT' P A h y)) y := by
  cases ℓ with
  | zero => exact T.C.prop_irrel _ _
  | succ ℓ =>
    obtain ⟨A, a⟩ := A
    cases a with
    | lo hp X hn => exact toT_ofT y
    | hi hn F => exact absurd h (Nat.not_le_of_lt hn)

theorem elT'_elT {p : (BasePreorder.lift K₁).P} {ℓ : Nat} (A : ((core T.C n).S p).U ℓ) (h : ℓ ≤ n)
    (x : ((core T.C n).S p).El A) : ((core T.C n).S p).Eqv A (elT' P A h (elT P A h x)) x :=
  Related.eqv ((elT_related_iff P h _ _).mpr (Related.of_eqv (elT_elT' P A h _)))

/-- **The element of `T` of a restriction is the restriction of the element of `T`.** -/
theorem elT_res {p q : (BasePreorder.lift K₁).P} (hq : (BasePreorder.lift K₁).le q p) {ℓ : Nat}
    {A : ((core T.C n).S p).U ℓ} (h : ℓ ≤ n) (x : ((core T.C n).S p).El A) :
    Related (T.C.S q.down) (elT P ((core T.C n).resU hq A) h ((core T.C n).resEl hq x))
      (T.C.resEl hq (elT P A h x)) := by
  cases ℓ with
  | zero => exact related_of_prop (codeT_res P hq A h) _ _
  | succ ℓ =>
    obtain ⟨A, a⟩ := A
    cases a with
    | lo hp X hn => exact toT_res hq x
    | hi hn F => exact absurd h (Nat.not_le_of_lt hn)

/-! ## The code of the step of a code of `T` -/

/-- **The code of the step of a code of `T` of a level up to `n`**: the sieve of the stages at which it has an element
at level `0`, its presheaf of codes at the other levels. -/
noncomputable def ofCodeT {p : (BasePreorder.lift K₁).P} :
    {ℓ : Nat} → (T.C.S p.down).U ℓ → ℓ ≤ n → ((core T.C n).S p).U ℓ
  | 0, X, _ => ⟨sieveUp (PropSieve.sieveOf X), PUnit.unit⟩
  | _ + 1, X, h => ⟨fib T.C ((BasePreorder.lift K₁).refl p) X, .lo ((BasePreorder.lift K₁).refl p) X h⟩

/-- The code of `T` of the code of the step of a code of `T` is that code. -/
theorem codeT_ofCodeT {p : (BasePreorder.lift K₁).P} :
    ∀ {ℓ : Nat} (X : (T.C.S p.down).U ℓ) (h : ℓ ≤ n), (T.C.S p.down).CodeEq (codeT P (ofCodeT X h) h) X
  | 0, X, _ => P.ofSieve_sieveOf T.prop_ext X
  | _ + 1, X, _ => T.C.resU_refl X

/-- The code of the step of the code of `T` of a code is that code. -/
theorem ofCodeT_codeT {p : (BasePreorder.lift K₁).P} {ℓ : Nat} (A : ((core T.C n).S p).U ℓ) (h : ℓ ≤ n) :
    ((core T.C n).S p).CodeEq (ofCodeT (codeT P A h) h) A :=
  (codeT_eq_iff P _ _ h).mpr (codeT_ofCodeT P _ h)

include P in
/-- Equal codes of `T` have equal codes of the step. -/
theorem ofCodeT_congr {p : (BasePreorder.lift K₁).P} {ℓ : Nat} {X Y : (T.C.S p.down).U ℓ} (h : ℓ ≤ n)
    (c : (T.C.S p.down).CodeEq X Y) : ((core T.C n).S p).CodeEq (ofCodeT X h) (ofCodeT Y h) :=
  (codeT_eq_iff P _ _ h).mpr (((T.C.S p.down).codeEq_equiv ℓ).trans (codeT_ofCodeT P X h)
    (((T.C.S p.down).codeEq_equiv ℓ).trans c (((T.C.S p.down).codeEq_equiv ℓ).symm (codeT_ofCodeT P Y h))))

include P in
/-- The code of the step of a restriction is the restriction of the code of the step. -/
theorem ofCodeT_res {p q : (BasePreorder.lift K₁).P} (hq : (BasePreorder.lift K₁).le q p) {ℓ : Nat}
    (X : (T.C.S p.down).U ℓ) (h : ℓ ≤ n) :
    ((core T.C n).S q).CodeEq ((core T.C n).resU hq (ofCodeT X h)) (ofCodeT (T.C.resU hq X) h) :=
  (codeT_eq_iff P _ _ h).mpr (((T.C.S q.down).codeEq_equiv ℓ).trans (codeT_res P hq (ofCodeT X h) h)
    (((T.C.S q.down).codeEq_equiv ℓ).trans (T.C.resU_congr hq (codeT_ofCodeT P X h))
      (((T.C.S q.down).codeEq_equiv ℓ).symm (codeT_ofCodeT P _ h))))

/-- The element of the code of the step of an element of a code of `T`. -/
noncomputable def ofElT {p : (BasePreorder.lift K₁).P} {ℓ : Nat} {X : (T.C.S p.down).U ℓ} (h : ℓ ≤ n)
    (y : (T.C.S p.down).El X) : ((core T.C n).S p).El (ofCodeT X h) :=
  elT' P (ofCodeT X h) h ((T.C.S p.down).cast (((T.C.S p.down).codeEq_equiv ℓ).symm (codeT_ofCodeT P X h)) y)

/-- The element of a code of `T` of an element of its code of the step. -/
noncomputable def toElT {p : (BasePreorder.lift K₁).P} {ℓ : Nat} {X : (T.C.S p.down).U ℓ} (h : ℓ ≤ n)
    (x : ((core T.C n).S p).El (ofCodeT X h)) : (T.C.S p.down).El X :=
  (T.C.S p.down).cast (codeT_ofCodeT P X h) (elT P (ofCodeT X h) h x)

theorem toElT_related {p : (BasePreorder.lift K₁).P} {ℓ : Nat} {X : (T.C.S p.down).U ℓ} (h : ℓ ≤ n)
    (x : ((core T.C n).S p).El (ofCodeT X h)) : Related (T.C.S p.down) (toElT P h x) (elT P (ofCodeT X h) h x) :=
  Related.symm (Related.cast _ _)

theorem elT_ofElT {p : (BasePreorder.lift K₁).P} {ℓ : Nat} {X : (T.C.S p.down).U ℓ} (h : ℓ ≤ n)
    (y : (T.C.S p.down).El X) : Related (T.C.S p.down) (elT P (ofCodeT X h) h (ofElT P h y)) y :=
  Related.trans (Related.of_eqv (elT_elT' P _ h _)) (Related.symm (Related.cast _ _))

theorem toElT_ofElT {p : (BasePreorder.lift K₁).P} {ℓ : Nat} {X : (T.C.S p.down).U ℓ} (h : ℓ ≤ n)
    (y : (T.C.S p.down).El X) : (T.C.S p.down).Eqv X (toElT P h (ofElT P h y)) y :=
  Related.eqv (Related.trans (toElT_related P h _) (elT_ofElT P h y))

/-! ## Elements of restrictions -/

/-- The element of the restriction of a code of the step of an element of the restriction of its code of `T`. -/
noncomputable def elRes' {p : (BasePreorder.lift K₁).P} {ℓ : Nat} (A : ((core T.C n).S p).U ℓ) (hA : ℓ ≤ n)
    {q : (BasePreorder.lift K₁).P} (h : (BasePreorder.lift K₁).le q p)
    (y : (T.C.S q.down).El (T.C.resU h (codeT P A hA))) : ((core T.C n).S q).El ((core T.C n).resU h A) :=
  elT' P ((core T.C n).resU h A) hA
    ((T.C.S q.down).cast (((T.C.S q.down).codeEq_equiv ℓ).symm (codeT_res P h A hA)) y)

/-- The element of the restriction of the code of `T` of an element of the restriction of a code of the step. -/
noncomputable def elRes {p : (BasePreorder.lift K₁).P} {ℓ : Nat} (A : ((core T.C n).S p).U ℓ) (hA : ℓ ≤ n)
    {q : (BasePreorder.lift K₁).P} (h : (BasePreorder.lift K₁).le q p)
    (x : ((core T.C n).S q).El ((core T.C n).resU h A)) : (T.C.S q.down).El (T.C.resU h (codeT P A hA)) :=
  (T.C.S q.down).cast (codeT_res P h A hA) (elT P ((core T.C n).resU h A) hA x)

theorem elRes_related {p : (BasePreorder.lift K₁).P} {ℓ : Nat} (A : ((core T.C n).S p).U ℓ) (hA : ℓ ≤ n)
    {q : (BasePreorder.lift K₁).P} (h : (BasePreorder.lift K₁).le q p)
    (x : ((core T.C n).S q).El ((core T.C n).resU h A)) :
    Related (T.C.S q.down) (elRes P A hA h x) (elT P ((core T.C n).resU h A) hA x) :=
  Related.symm (Related.cast _ _)

theorem elT_elRes' {p : (BasePreorder.lift K₁).P} {ℓ : Nat} (A : ((core T.C n).S p).U ℓ) (hA : ℓ ≤ n)
    {q : (BasePreorder.lift K₁).P} (h : (BasePreorder.lift K₁).le q p)
    (y : (T.C.S q.down).El (T.C.resU h (codeT P A hA))) :
    Related (T.C.S q.down) (elT P ((core T.C n).resU h A) hA (elRes' P A hA h y)) y :=
  Related.trans (Related.of_eqv (elT_elT' P _ hA _)) (Related.symm (Related.cast _ _))

theorem elRes_elRes' {p : (BasePreorder.lift K₁).P} {ℓ : Nat} (A : ((core T.C n).S p).U ℓ) (hA : ℓ ≤ n)
    {q : (BasePreorder.lift K₁).P} (h : (BasePreorder.lift K₁).le q p)
    (y : (T.C.S q.down).El (T.C.resU h (codeT P A hA))) :
    (T.C.S q.down).Eqv _ (elRes P A hA h (elRes' P A hA h y)) y :=
  Related.eqv (Related.trans (elRes_related P A hA h _) (elT_elRes' P A hA h y))

theorem elRes'_elRes {p : (BasePreorder.lift K₁).P} {ℓ : Nat} (A : ((core T.C n).S p).U ℓ) (hA : ℓ ≤ n)
    {q : (BasePreorder.lift K₁).P} (h : (BasePreorder.lift K₁).le q p)
    (x : ((core T.C n).S q).El ((core T.C n).resU h A)) :
    ((core T.C n).S q).Eqv _ (elRes' P A hA h (elRes P A hA h x)) x :=
  Related.eqv ((elT_related_iff P hA _ _).mpr
    (Related.trans (elT_elRes' P A hA h _) (elRes_related P A hA h x)))

/-- Elements of restrictions of codes of the step are related exactly when their elements of `T` are. -/
theorem elRes_related_iff {p p' : (BasePreorder.lift K₁).P} {ℓ : Nat} {A : ((core T.C n).S p).U ℓ}
    {A' : ((core T.C n).S p').U ℓ} (hA : ℓ ≤ n) {q : (BasePreorder.lift K₁).P}
    (h : (BasePreorder.lift K₁).le q p) (h' : (BasePreorder.lift K₁).le q p')
    (x : ((core T.C n).S q).El ((core T.C n).resU h A)) (x' : ((core T.C n).S q).El ((core T.C n).resU h' A')) :
    Related ((core T.C n).S q) x x' ↔ Related (T.C.S q.down) (elRes P A hA h x) (elRes P A' hA h' x') :=
  ⟨fun r => Related.trans (elRes_related P A hA h x)
      (Related.trans ((elT_related_iff P hA x x').mp r) (Related.symm (elRes_related P A' hA h' x'))),
    fun r => (elT_related_iff P hA x x').mpr (Related.trans (Related.symm (elRes_related P A hA h x))
      (Related.trans r (elRes_related P A' hA h' x')))⟩

/-- Elements of restrictions of codes of `T` are related exactly when their elements of the step are. -/
theorem elRes'_related_iff {p p' : (BasePreorder.lift K₁).P} {ℓ : Nat} {A : ((core T.C n).S p).U ℓ}
    {A' : ((core T.C n).S p').U ℓ} (hA : ℓ ≤ n) {q : (BasePreorder.lift K₁).P}
    (h : (BasePreorder.lift K₁).le q p) (h' : (BasePreorder.lift K₁).le q p')
    (y : (T.C.S q.down).El (T.C.resU h (codeT P A hA))) (y' : (T.C.S q.down).El (T.C.resU h' (codeT P A' hA))) :
    Related ((core T.C n).S q) (elRes' P A hA h y) (elRes' P A' hA h' y') ↔ Related (T.C.S q.down) y y' :=
  ⟨fun r => Related.trans (Related.symm (elT_elRes' P A hA h y))
      (Related.trans ((elT_related_iff P hA _ _).mp r) (elT_elRes' P A' hA h' y')),
    fun r => (elT_related_iff P hA _ _).mpr (Related.trans (elT_elRes' P A hA h y)
      (Related.trans r (Related.symm (elT_elRes' P A' hA h' y'))))⟩

end Tower

end SheafModel
