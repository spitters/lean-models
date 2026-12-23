/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.Levels

/-!
# Type formers over the stages from those of a natural model

The universes, the products into `Prop`, equality and the extensionality of propositions of a sequence of levels, in terms of
codes and elements at a stage. A family over a code is a point of the polynomial functor (`Levels.familyPoint`).
-/

set_option autoImplicit false

namespace SheafModel

universe v w

open Sheaf

variable {K : BasePreorder.{v}} (L : Levels.{v, w} K)

namespace Levels

/-- Elements of level `0` over related types are related (proof irrelevance along an edge). -/
theorem tm0_R {p q : K.P} (h : K.le q p) {a : (L.Tm 0).V p} {b : (L.Tm 0).V q}
    {A : (L.Ty 0).V p} {B : (L.Ty 0).V q} (ha : (L.Ty 0).R (K.refl p) ((L.tp 0).map p a) A)
    (hb : (L.Ty 0).R (K.refl q) ((L.tp 0).map q b) B) (hAB : (L.Ty 0).R h A B) :
    (L.Tm 0).R h a b :=
  (L.Tm 0).R_trans ((L.Tm 0).res_R h a) (L.irrel _ b ((L.Ty 0).R_trans
    ((L.Ty 0).R_func ((L.tp 0).rel ((L.Tm 0).res_R h a)) ((L.Ty 0).R_trans ha hAB))
    ((L.Ty 0).R_symm hb)))

/-! ## Universes -/

section Univ

variable {n : Nat} (U : ∀ ℓ, ℓ < n → UniverseStructure (L.tp ℓ) (L.tp (ℓ + 1)))

/-- The universe of level `ℓ`. -/
def univ (p : K.P) (ℓ : Nat) (h : ℓ < n) : (L.kripkeCore.S p).U (ℓ + 1) := (U ℓ h).U p

/-- The code of a type as an element of the universe. -/
def univIn {p : K.P} {ℓ : Nat} (h : ℓ < n) (A : (L.kripkeCore.S p).U ℓ) :
    (L.kripkeCore.S p).El (L.univ U p ℓ h) :=
  ⟨(U ℓ h).code.map p A, (U ℓ h).tp_code A⟩

/-- The type of an element of the universe. -/
def univOut {p : K.P} {ℓ : Nat} (h : ℓ < n) (x : (L.kripkeCore.S p).El (L.univ U p ℓ h)) :
    (L.kripkeCore.S p).U ℓ :=
  (U ℓ h).el x.1 x.2

theorem univOut_in {p : K.P} {ℓ : Nat} (h : ℓ < n) (A : (L.kripkeCore.S p).U ℓ) :
    (L.kripkeCore.S p).CodeEq (L.univOut U h (L.univIn U h A)) A :=
  (U ℓ h).el_code A

theorem univ_eqv {p : K.P} {ℓ : Nat} (h : ℓ < n) (x y : (L.kripkeCore.S p).El (L.univ U p ℓ h)) :
    (L.kripkeCore.S p).Eqv (L.univ U p ℓ h) x y ↔
      (L.kripkeCore.S p).CodeEq (L.univOut U h x) (L.univOut U h y) :=
  ⟨fun e => (U ℓ h).el_R (K.refl p) x.1 y.1 x.2 y.2 e,
    fun c => (L.Tm _).R_trans ((L.Tm _).R_symm ((U ℓ h).code_el x.1 x.2))
      ((L.Tm _).R_trans ((U ℓ h).code.rel c) ((U ℓ h).code_el y.1 y.2))⟩

theorem res_univ {p q : K.P} (hq : K.le q p) {ℓ : Nat} (h : ℓ < n) :
    (L.kripkeCore.S q).CodeEq (L.kripkeCore.resU hq (L.univ U p ℓ h)) (L.univ U q ℓ h) :=
  (L.Ty _).R_func ((L.Ty _).res_R hq _) ((U ℓ h).U_R hq)

theorem res_univOut {p q : K.P} (hq : K.le q p) {ℓ : Nat} (h : ℓ < n)
    (a : (L.kripkeCore.S p).El (L.univ U p ℓ h)) :
    (L.kripkeCore.S q).CodeEq (L.univOut U h ((L.kripkeCore.S q).cast (L.res_univ U hq h)
      (L.kripkeCore.resEl hq a))) (L.kripkeCore.resU hq (L.univOut U h a)) :=
  (L.Ty ℓ).R_func ((U ℓ h).el_R hq a.1 ((L.Tm _).res hq a.1) a.2 _ ((L.Tm _).res_R hq a.1))
    ((L.Ty ℓ).res_R hq _)

end Univ

/-! ## The impredicative `Π` -/

section Pi

/-- The restriction relation of the type of an element over a restricted type. -/
theorem over_res {p q : K.P} {ℓ : Nat} (h : K.le q p) {A : (L.Ty ℓ).V p} {e : (L.Tm ℓ).V q}
    (r : (L.Ty ℓ).R h A ((L.tp ℓ).map q e)) :
    (L.Ty ℓ).R (K.refl q) ((L.tp ℓ).map q e) ((L.Ty ℓ).res h A) :=
  (L.Ty ℓ).R_symm ((L.Ty ℓ).R_func ((L.Ty ℓ).res_R h A) r)

/-- **A Kripke family into level `0` as a point of the polynomial functor.** -/
def familyPoint {p : K.P} {ℓ : Nat} (A : (L.kripkeCore.S p).U ℓ) (B : KripkeFamily L.kripkeCore A 0) :
    (SetoidPresheaf.Polynomial (L.tp ℓ) (L.Ty 0)).V p :=
  ⟨A, { f := fun _ h e r => B.fam h ⟨e, L.over_res h r⟩
        nat := fun _ _ h h' e _ r _ ee =>
          (L.Ty 0).R_trans ((L.Ty 0).res_R h' (B.fam h ⟨e, L.over_res h r⟩))
            ((L.Ty 0).R_trans (B.nat h h' ⟨e, L.over_res h r⟩)
              (B.resp (K.trans h' h) ((L.Tm ℓ).R_func ((L.Tm ℓ).res_R h' e) ee))) }⟩

variable (P : ∀ ℓ, PiStructure (L.tp ℓ) (L.tp 0) (L.tp 0))

/-- The impredicative `Π`. -/
def pi {p : K.P} {ℓ : Nat} (A : (L.kripkeCore.S p).U ℓ) (B : KripkeFamily L.kripkeCore A 0) :
    (L.kripkeCore.S p).U 0 :=
  (P ℓ).Pi.map p (L.familyPoint A B)

/-- A Kripke function into a family of level `0` as a point of the polynomial functor of the
elements. -/
def bodyPoint {p : K.P} {ℓ : Nat} {A : (L.kripkeCore.S p).U ℓ} {B : KripkeFamily L.kripkeCore A 0}
    (f : ∀ {q : K.P} (h : K.le q p) (y : (L.kripkeCore.S q).El (L.kripkeCore.resU h A)),
      (L.kripkeCore.S q).El (B.fam h y)) :
    (SetoidPresheaf.Polynomial (L.tp ℓ) (L.Tm 0)).V p :=
  ⟨A, { f := fun _ h e r => (f h ⟨e, L.over_res h r⟩).1
        nat := fun _ _ h h' e e' r r' ee => L.tm0_R h' (f h ⟨e, L.over_res h r⟩).2
          (f (K.trans h' h) ⟨e', L.over_res (K.trans h' h) r'⟩).2
          ((L.familyPoint A B).2.nat _ _ h h' e e' r r' ee) }⟩

/-- Kripke abstraction. -/
def lam {p : K.P} {ℓ : Nat} {A : (L.kripkeCore.S p).U ℓ} {B : KripkeFamily L.kripkeCore A 0}
    (f : ∀ {q : K.P} (h : K.le q p) (y : (L.kripkeCore.S q).El (L.kripkeCore.resU h A)),
      (L.kripkeCore.S q).El (B.fam h y)) :
    (L.kripkeCore.S p).El (L.pi P A B) :=
  ⟨(P ℓ).lam.map p (L.bodyPoint f),
    (L.Ty 0).R_trans ((P ℓ).comm p _) ((P ℓ).Pi.rel ⟨(L.Ty ℓ).R_refl p A,
      fun _ h' e _ _ => (f h' ⟨e, _⟩).2⟩)⟩

/-- Application at every later stage. -/
def app {p : K.P} {ℓ : Nat} {A : (L.kripkeCore.S p).U ℓ} {B : KripkeFamily L.kripkeCore A 0}
    (f : (L.kripkeCore.S p).El (L.pi P A B)) {q : K.P} (h : K.le q p)
    (y : (L.kripkeCore.S q).El (L.kripkeCore.resU h A)) : (L.kripkeCore.S q).El (B.fam h y) :=
  ⟨((P ℓ).app (L.familyPoint A B) f.1 f.2).2.f q h y.1
      ((L.Ty ℓ).R_trans ((P ℓ).app_over (L.familyPoint A B) f.1 f.2).1
        ((L.Ty ℓ).R_trans ((L.Ty ℓ).res_R h A) ((L.Ty ℓ).R_symm y.2))),
    ((P ℓ).app_over (L.familyPoint A B) f.1 f.2).2 q h y.1
      ((L.Ty ℓ).R_trans ((P ℓ).app_over (L.familyPoint A B) f.1 f.2).1
        ((L.Ty ℓ).R_trans ((L.Ty ℓ).res_R h A) ((L.Ty ℓ).R_symm y.2)))
      ((L.Ty ℓ).R_trans ((L.Ty ℓ).res_R h A) ((L.Ty ℓ).R_symm y.2))⟩

theorem pi_congr {p : K.P} {ℓ : Nat} {A A' : (L.kripkeCore.S p).U ℓ} {B : KripkeFamily L.kripkeCore A 0}
    {B' : KripkeFamily L.kripkeCore A' 0} (c : (L.kripkeCore.S p).CodeEq A A')
    (H : ∀ {q : K.P} (h : K.le q p) (y : (L.kripkeCore.S q).El (L.kripkeCore.resU h A))
      (y' : (L.kripkeCore.S q).El (L.kripkeCore.resU h A')),
      Related (L.kripkeCore.S q) y y' → (L.kripkeCore.S q).CodeEq (B.fam h y) (B'.fam h y')) :
    (L.kripkeCore.S p).CodeEq (L.pi P A B) (L.pi P A' B') :=
  (P ℓ).Pi.rel ⟨c, fun _ h' e _ _ => H h' _ _ ⟨L.kripkeCore.resU_congr h' c, (L.Tm ℓ).R_refl _ e⟩⟩

theorem res_pi {p q : K.P} (h : K.le q p) {ℓ : Nat} {A : (L.kripkeCore.S p).U ℓ}
    {B : KripkeFamily L.kripkeCore A 0} :
    (L.kripkeCore.S q).CodeEq (L.kripkeCore.resU h (L.pi P A B)) (L.pi P (L.kripkeCore.resU h A) (B.res h)) :=
  (L.Ty 0).R_func ((L.Ty 0).res_R h _) ((P ℓ).Pi.rel ⟨(L.Ty ℓ).res_R h A,
    fun _ h' e _ _ => B.resp (K.trans h' h) ((L.Tm ℓ).R_refl _ e)⟩)

end Pi

/-! ## Equality -/

section Eq

variable (E : ∀ ℓ, EqStructure (L.tp ℓ) (L.tp 0))

/-- The equality proposition of two elements of a code. -/
def eqC {p : K.P} {ℓ : Nat} (A : (L.kripkeCore.S p).U ℓ) (x y : (L.kripkeCore.S p).El A) :
    (L.kripkeCore.S p).U 0 :=
  (E ℓ).Id A x.1 y.1 ((L.Ty ℓ).R_symm x.2) ((L.Ty ℓ).R_symm y.2)

def eq_intro {p : K.P} {ℓ : Nat} {A : (L.kripkeCore.S p).U ℓ} {x y : (L.kripkeCore.S p).El A}
    (e : (L.kripkeCore.S p).Eqv A x y) : (L.kripkeCore.S p).El (L.eqC E A x y) :=
  ⟨(E ℓ).rfl A x.1 ((L.Ty ℓ).R_symm x.2), (L.Ty 0).R_trans ((E ℓ).tp_rfl _ _ _)
    ((E ℓ).Id_congr A x.1 y.1 _ _ e)⟩

theorem eq_elim {p : K.P} {ℓ : Nat} {A : (L.kripkeCore.S p).U ℓ} {x y : (L.kripkeCore.S p).El A}
    (z : (L.kripkeCore.S p).El (L.eqC E A x y)) : (L.kripkeCore.S p).Eqv A x y :=
  (E ℓ).reflect A x.1 y.1 _ _ z.1 z.2

theorem eq_congr {p : K.P} {ℓ : Nat} {A A' : (L.kripkeCore.S p).U ℓ} {x y : (L.kripkeCore.S p).El A}
    {x' y' : (L.kripkeCore.S p).El A'} (hx : Related (L.kripkeCore.S p) x x') (hy : Related (L.kripkeCore.S p) y y') :
    (L.kripkeCore.S p).CodeEq (L.eqC E A x y) (L.eqC E A' x' y') :=
  hx.elim fun c ex => hy.elim fun _ ey => (E ℓ).Id_R (K.refl p) A A' x.1 y.1 x'.1 y'.1 _ _ _ _ c ex
      ey

theorem res_eq {p q : K.P} (h : K.le q p) {ℓ : Nat} {A : (L.kripkeCore.S p).U ℓ}
    {x y : (L.kripkeCore.S p).El A} :
    (L.kripkeCore.S q).CodeEq (L.kripkeCore.resU h (L.eqC E A x y))
      (L.eqC E (L.kripkeCore.resU h A) (L.kripkeCore.resEl h x) (L.kripkeCore.resEl h y)) :=
  (L.Ty 0).R_func ((L.Ty 0).res_R h _) ((E ℓ).Id_R h A _ x.1 y.1 _ _ _ _ _ _
    ((L.Ty ℓ).res_R h A) ((L.Tm ℓ).res_R h x.1) ((L.Tm ℓ).res_R h y.1))

end Eq

/-! ## Propositions as `Ω_J` -/

section PropSec

variable [Topology K] (S : PropStructure (L.tp 0))

/-- An element of a proposition at a stage gives its sieve at that stage. -/
theorem holds_of {p : K.P} {A : (L.kripkeCore.S p).U 0} (x : (L.kripkeCore.S p).El A) :
    (S.toΩ.map p A).1.1 p (K.refl p) :=
  S.holds A x.1 x.2

/-- The sieve of a proposition at a later stage is that of its restriction. -/
theorem holds_res {p q : K.P} (h : K.le q p) (A : (L.Ty 0).V p) :
    (S.toΩ.map p A).1.1 q h ↔ (S.toΩ.map q ((L.Ty 0).res h A)).1.1 q (K.refl q) :=
  S.toΩ.rel ((L.Ty 0).res_R h A) q (K.refl q)

/-- **Locality of the propositions.** -/
def prf_local {p : K.P} (A : (L.kripkeCore.S p).U 0) (T : Sieve K p)
    (hT : (Topology.j T).1 p (K.refl p))
    (H : ∀ (q : K.P) (h : K.le q p), T.1 q h → (L.kripkeCore.S q).El (L.kripkeCore.resU h A)) :
    (L.kripkeCore.S p).El A :=
  S.inhab A ((S.toΩ.map p A).2 p (K.refl p) (Topology.mono T _ (fun q h m =>
    (L.holds_res S h A).2 (L.holds_of S (H q h m))) p (K.refl p) hT))

include S in
/-- **Extensionality of propositions.** -/
theorem prop_ext {p : K.P} {A B : (L.kripkeCore.S p).U 0}
    (hAB : ∀ {q : K.P} (h : K.le q p), (L.kripkeCore.S q).El (L.kripkeCore.resU h A) →
      (L.kripkeCore.S q).El (L.kripkeCore.resU h B))
    (hBA : ∀ {q : K.P} (h : K.le q p), (L.kripkeCore.S q).El (L.kripkeCore.resU h B) →
      (L.kripkeCore.S q).El (L.kripkeCore.resU h A)) :
    (L.kripkeCore.S p).CodeEq A B := by
  have e : (SetoidPresheaf.omegaClosed K).R (K.refl p) (S.toΩ.map p A) (S.toΩ.map p B) := fun s h' =>
    ⟨fun hA => (L.holds_res S h' B).2 (L.holds_of S (hAB h'
        (S.inhab _ ((L.holds_res S h' A).1 hA)))),
      fun hB => (L.holds_res S h' A).2 (L.holds_of S (hBA h'
        (S.inhab _ ((L.holds_res S h' B).1 hB))))⟩
  exact (L.Ty 0).R_trans ((L.Ty 0).R_symm (S.of_to p A))
    ((L.Ty 0).R_trans (S.ofΩ.rel e) (S.of_to p B))

end PropSec

end Levels

end SheafModel
