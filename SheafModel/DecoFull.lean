/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.TowerCore
import SheafModel.FullModel

/-!
# The formers of a core on its core of named codes, when every code has a name

Let `D` be names for the codes of a Kripke core `C` and let `nm` give a name to every code of `C`. The elements, the
relations, the casts and the restrictions of the core `D.core` of named codes are those of `C` on the first
components. So every former of `C` is a former of `D.core`: the code of the former is the code of `C` on the first
components with the name `nm _`, and every law is the law of `C`.

* `Deco.mk'`: the named code of a code;
* `Deco.famOfFst`: a family of codes over the first component of a named code, as a family of named codes;
* `Deco.fullUniv`, `Deco.fullPi`, `Deco.fullSig`, `Deco.fullUnit`, `Deco.fullEq`: the universes, `Π`, `Σ`, the unit
  types and the equality of `D.core` from those of `C`;
* `Deco.full_prop_ext`: the extensionality of the propositions of `D.core` from that of `C`;
* the lemmas `…_fst`: the first component of each code former is the former of `C` on the first components.
-/

set_option autoImplicit false

universe v w

namespace SheafModel

open Sheaf

variable {K : BasePreorder.{v}} {C : KripkeCore.{v, w} K} (D : Deco C)
  (nm : ∀ {p : K.P} {ℓ : Nat} (A : (C.S p).U ℓ), D.Nm p ℓ A)

/-! ## Named codes and families of named codes -/

/-- The named code of a code, when every code has a name. -/
def Deco.mk' {p : K.P} {ℓ : Nat} (A : (C.S p).U ℓ) : (D.core.S p).U ℓ :=
  ⟨A, nm A⟩

/-- The first component of the named code of a code is the code. -/
theorem Deco.mk'_fst {p : K.P} {ℓ : Nat} (A : (C.S p).U ℓ) : (D.mk' nm A).1 = A :=
  rfl

/-- A family of codes over the first component of a named code is a family of named codes: every value has the
name `nm _`. -/
def Deco.famOfFst {p : K.P} {ℓ ℓ' : Nat} {A : (D.core.S p).U ℓ} (B : KripkeFamily C A.1 ℓ') :
    KripkeFamily D.core A ℓ' where
  fam := fun h x => ⟨B.fam h x, nm _⟩
  resp := fun {_} h {_ _} r => B.resp h r
  nat := fun h h' x => B.nat h h' x

/-- The family of codes of the family of named codes of a family of codes is that family. -/
theorem Deco.famFst_famOfFst {p : K.P} {ℓ ℓ' : Nat} {A : (D.core.S p).U ℓ} (B : KripkeFamily C A.1 ℓ') :
    D.famFst (D.famOfFst nm (A := A) B) = B :=
  rfl

/-- Families of named codes that restrict to each other are families of codes that restrict to each other. -/
theorem Deco.famFst_along {p q : K.P} (h : K.le q p) {ℓ ℓ' : Nat} {A : (D.core.S p).U ℓ}
    {A₁ : (D.core.S q).U ℓ} {B : KripkeFamily D.core A ℓ'} {B₁ : KripkeFamily D.core A₁ ℓ'}
    (cB : FamilyAlong D.core h B B₁) : FamilyAlong C h (D.famFst B) (D.famFst B₁) :=
  fun {_} h' y y₁ r => cB h' y y₁ r

/-- Families of codes that restrict to each other are families of named codes that restrict to each other. -/
theorem Deco.famOfFst_along {p q : K.P} (h : K.le q p) {ℓ ℓ' : Nat} {A : (D.core.S p).U ℓ}
    {A₁ : (D.core.S q).U ℓ} {B : KripkeFamily C A.1 ℓ'} {B₁ : KripkeFamily C A₁.1 ℓ'}
    (cB : FamilyAlong C h B B₁) : FamilyAlong D.core h (D.famOfFst nm B) (D.famOfFst nm B₁) :=
  fun {_} h' y y₁ r => cB h' y y₁ r

/-- Functions of named codes that restrict to each other are functions of codes that restrict to each other. -/
theorem Deco.funFst_along {p q : K.P} (h : K.le q p) {ℓ ℓ' : Nat} {A : (D.core.S p).U ℓ}
    {A₁ : (D.core.S q).U ℓ} {B : KripkeFamily D.core A ℓ'} {B₁ : KripkeFamily D.core A₁ ℓ'}
    {f : KripkeFunction D.core A B} {f₁ : KripkeFunction D.core A₁ B₁} (cf : FunctionAlong D.core h f f₁) :
    FunctionAlong C h (D.funFst f) (D.funFst f₁) :=
  fun {_} h' y y₁ r => cf h' y y₁ r

/-- Functions of codes that restrict to each other are functions of named codes that restrict to each other. -/
theorem Deco.funOfFst_along {p q : K.P} (h : K.le q p) {ℓ ℓ' : Nat} {A : (D.core.S p).U ℓ}
    {A₁ : (D.core.S q).U ℓ} {B : KripkeFamily D.core A ℓ'} {B₁ : KripkeFamily D.core A₁ ℓ'}
    {f : KripkeFunction C A.1 (D.famFst B)} {f₁ : KripkeFunction C A₁.1 (D.famFst B₁)}
    (cf : FunctionAlong C h f f₁) : FunctionAlong D.core h (D.funOfFst f) (D.funOfFst f₁) :=
  fun {_} h' y y₁ r => cf h' y y₁ r

/-! ## Universes -/

/-- **The universes of the named codes**: the universe of `C` with its name; the code of an element of the universe
is the code of `C` with its name. -/
def Deco.fullUniv {n : Nat} (U : FullUniv C n) : FullUniv D.core n where
  univ := fun p ℓ h => ⟨U.univ p ℓ h, nm _⟩
  univIn := fun h A => U.univIn h A.1
  univOut := fun h x => ⟨U.univOut h x, nm _⟩
  univOut_in := fun h A => U.univOut_in h A.1
  univ_eqv := fun h x y => U.univ_eqv h x y
  univ_along := fun {_ _} hq {_} h => U.univ_along hq h
  univOut_along := fun {_ _} hq {_} h a a₁ r => U.univOut_along hq h a a₁ r

/-- The first component of the universe of the named codes is the universe of the core. -/
theorem Deco.fullUniv_univ_fst {n : Nat} (U : FullUniv C n) (p : K.P) (ℓ : Nat) (h : ℓ < n) :
    ((D.fullUniv nm U).univ p ℓ h).1 = U.univ p ℓ h :=
  rfl

/-- The first component of the code of an element of the universe is its code in the core. -/
theorem Deco.fullUniv_univOut_fst {n : Nat} (U : FullUniv C n) {p : K.P} {ℓ : Nat} (h : ℓ < n)
    (x : (D.core.S p).El ((D.fullUniv nm U).univ p ℓ h)) :
    ((D.fullUniv nm U).univOut h x).1 = U.univOut h x :=
  rfl

/-- The element of the universe of a named code is that of its first component. -/
theorem Deco.fullUniv_univIn {n : Nat} (U : FullUniv C n) {p : K.P} {ℓ : Nat} (h : ℓ < n)
    (A : (D.core.S p).U ℓ) : (D.fullUniv nm U).univIn h A = U.univIn h A.1 :=
  rfl

/-! ## Extensionality of propositions -/

/-- **Extensionality of the propositions of the named codes**, from that of the core. This statement does not use
that every code has a name. -/
theorem Deco.full_prop_ext
    (pe : ∀ {p : K.P} {A B : (C.S p).U 0},
      (∀ {q : K.P} (h : K.le q p), (C.S q).El (C.resU h A) → (C.S q).El (C.resU h B)) →
      (∀ {q : K.P} (h : K.le q p), (C.S q).El (C.resU h B) → (C.S q).El (C.resU h A)) → (C.S p).CodeEq A B)
    {p : K.P} {A B : (D.core.S p).U 0}
    (f : ∀ {q : K.P} (h : K.le q p), (D.core.S q).El (D.core.resU h A) → (D.core.S q).El (D.core.resU h B))
    (g : ∀ {q : K.P} (h : K.le q p), (D.core.S q).El (D.core.resU h B) → (D.core.S q).El (D.core.resU h A)) :
    (D.core.S p).CodeEq A B :=
  pe (A := A.1) (B := B.1) (fun {_} h x => f h x) (fun {_} h x => g h x)

/-! ## Dependent products -/

/-- **`Π` of the named codes**: the `Π` of `C` on the first components with its name. -/
def Deco.fullPi (P : FullPi C) : FullPi D.core where
  pi := fun e A B => ⟨P.pi e A.1 (D.famFst B), nm _⟩
  lam := fun {_ _ _ _} e {_ _} f => P.lam e (D.funFst f)
  app := fun {_ _ _ _} e {_ _} F => D.funOfFst (P.app e F)
  pi_along := fun {_ _} h {_ _ _} e {_ _ _ _} cA cB => P.pi_along h e cA (D.famFst_along h cB)
  app_along := fun {_ _} h {_ _ _} e {_ _ _ _} cA cB F F₁ r {_} h' y y₁ ry =>
    P.app_along h e cA (D.famFst_along h cB) F F₁ r h' y y₁ ry
  app_related := fun {_ _ _ _} e {_ _ _ _} F F₁ cA r {_} h y y₁ ry => P.app_related e F F₁ cA r h y y₁ ry
  beta := fun {_ _ _ _} e {_ _} f {_} h y => P.beta e (D.funFst f) h y
  ext := fun {_ _ _ _} e {_ _} F G hFG => P.ext e F G (fun {_} h y => hFG h y)

/-- The first component of a `Π` of named codes is the `Π` of the core on the first components. -/
theorem Deco.fullPi_pi_fst (P : FullPi C) {p : K.P} {ℓ ℓ' ℓ'' : Nat} (e : ℓ'' = TypeTheory.imax ℓ ℓ')
    (A : (D.core.S p).U ℓ) (B : KripkeFamily D.core A ℓ') :
    ((D.fullPi nm P).pi e A B).1 = P.pi e A.1 (D.famFst B) :=
  rfl

/-- The abstraction of the named codes is that of the core. -/
theorem Deco.fullPi_lam (P : FullPi C) {p : K.P} {ℓ ℓ' ℓ'' : Nat} (e : ℓ'' = TypeTheory.imax ℓ ℓ')
    {A : (D.core.S p).U ℓ} {B : KripkeFamily D.core A ℓ'} (f : KripkeFunction D.core A B) :
    (D.fullPi nm P).lam e f = P.lam e (D.funFst f) :=
  rfl

/-- The application of the named codes is that of the core. -/
theorem Deco.fullPi_app (P : FullPi C) {p : K.P} {ℓ ℓ' ℓ'' : Nat} (e : ℓ'' = TypeTheory.imax ℓ ℓ')
    {A : (D.core.S p).U ℓ} {B : KripkeFamily D.core A ℓ'} (F : (D.core.S p).El ((D.fullPi nm P).pi e A B)) :
    (D.fullPi nm P).app e F = D.funOfFst (P.app e F) :=
  rfl

/-! ## Dependent sums -/

/-- **`Σ` of the named codes**: the `Σ` of `C` on the first components with its name. -/
def Deco.fullSig (P : FullSig C) : FullSig D.core where
  sig := fun e A B => ⟨P.sig e A.1 (D.famFst B), nm _⟩
  pair := fun {_ _ _ _} e {_ B} a b => P.pair e (B := D.famFst B) a b
  fst := fun {_ _ _ _} e {_ B} x => P.fst e (B := D.famFst B) x
  snd := fun {_ _ _ _} e {_ B} x => P.snd e (B := D.famFst B) x
  sig_along := fun {_ _} h {_ _ _} e {_ _ _ _} cA cB => P.sig_along h e cA (D.famFst_along h cB)
  pair_along := fun {_ _} h {_ _ _} e {_ _ _ _} cA cB a b a₁ b₁ ra rb =>
    P.pair_along h e cA (D.famFst_along h cB) a b a₁ b₁ ra rb
  fst_along := fun {_ _} h {_ _ _} e {_ _ _ _} cA cB x x₁ r => P.fst_along h e cA (D.famFst_along h cB) x x₁ r
  snd_along := fun {_ _} h {_ _ _} e {_ _ _ _} cA cB x x₁ r => P.snd_along h e cA (D.famFst_along h cB) x x₁ r
  fst_pair := fun {_ _ _ _} e {_ B} a b => P.fst_pair e (B := D.famFst B) a b
  snd_pair := fun {_ _ _ _} e {_ B} a b => P.snd_pair e (B := D.famFst B) a b
  pair_eta := fun {_ _ _ _} e {_ B} x => P.pair_eta e (B := D.famFst B) x

/-- The first component of a `Σ` of named codes is the `Σ` of the core on the first components. -/
theorem Deco.fullSig_sig_fst (P : FullSig C) {p : K.P} {ℓ ℓ' ℓ'' : Nat} (e : ℓ'' = max 1 (max ℓ ℓ'))
    (A : (D.core.S p).U ℓ) (B : KripkeFamily D.core A ℓ') :
    ((D.fullSig nm P).sig e A B).1 = P.sig e A.1 (D.famFst B) :=
  rfl

/-- The pairing of the named codes is that of the core. -/
theorem Deco.fullSig_pair (P : FullSig C) {p : K.P} {ℓ ℓ' ℓ'' : Nat} (e : ℓ'' = max 1 (max ℓ ℓ'))
    {A : (D.core.S p).U ℓ} {B : KripkeFamily D.core A ℓ'} (a : (D.core.S p).El A)
    (b : (D.core.S p).El (B.at a)) :
    (D.fullSig nm P).pair e a b = P.pair e (B := D.famFst B) a b :=
  rfl

/-- The first projection of the named codes is that of the core. -/
theorem Deco.fullSig_fst (P : FullSig C) {p : K.P} {ℓ ℓ' ℓ'' : Nat} (e : ℓ'' = max 1 (max ℓ ℓ'))
    {A : (D.core.S p).U ℓ} {B : KripkeFamily D.core A ℓ'} (x : (D.core.S p).El ((D.fullSig nm P).sig e A B)) :
    (D.fullSig nm P).fst e x = P.fst e (B := D.famFst B) x :=
  rfl

/-- The second projection of the named codes is that of the core. -/
theorem Deco.fullSig_snd (P : FullSig C) {p : K.P} {ℓ ℓ' ℓ'' : Nat} (e : ℓ'' = max 1 (max ℓ ℓ'))
    {A : (D.core.S p).U ℓ} {B : KripkeFamily D.core A ℓ'} (x : (D.core.S p).El ((D.fullSig nm P).sig e A B)) :
    (D.fullSig nm P).snd e x = P.snd e (B := D.famFst B) x :=
  rfl

/-! ## Unit types -/

/-- **The unit types of the named codes**: the unit types of `C` with their names. -/
def Deco.fullUnit (P : FullUnit C) : FullUnit D.core where
  unit := fun p {_} hℓ => ⟨P.unit p hℓ, nm _⟩
  star := fun p {_} hℓ => P.star p hℓ
  unit_eqv := fun {_ _} hℓ x y => P.unit_eqv hℓ x y
  unit_along := fun {_ _} h {_} hℓ => P.unit_along h hℓ

/-- The first component of the unit type of the named codes is the unit type of the core. -/
theorem Deco.fullUnit_unit_fst (P : FullUnit C) (p : K.P) {ℓ : Nat} (hℓ : 1 ≤ ℓ) :
    ((D.fullUnit nm P).unit p hℓ).1 = P.unit p hℓ :=
  rfl

/-- The element of the unit type of the named codes is that of the core. -/
theorem Deco.fullUnit_star (P : FullUnit C) (p : K.P) {ℓ : Nat} (hℓ : 1 ≤ ℓ) :
    (D.fullUnit nm P).star p hℓ = P.star p hℓ :=
  rfl

/-! ## Equality -/

/-- **The equality of the named codes**: the equality of `C` on the first component with its name. -/
def Deco.fullEq (P : FullEq C) : FullEq D.core where
  eq := fun A x y => ⟨P.eq A.1 x y, nm _⟩
  eq_intro := fun {_ _ _ _ _} r => P.eq_intro r
  eq_elim := fun {_ _ _ _ _} t => P.eq_elim t
  eq_along := fun {_ _} h {_ _ _ _ _ _ _} rx ry => P.eq_along h rx ry

/-- The first component of an equality of named codes is the equality of the core on the first component. -/
theorem Deco.fullEq_eq_fst (P : FullEq C) {p : K.P} {ℓ : Nat} (A : (D.core.S p).U ℓ) (x y : (D.core.S p).El A) :
    ((D.fullEq nm P).eq A x y).1 = P.eq A.1 x y :=
  rfl

end SheafModel
