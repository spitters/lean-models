/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Sheaf.Universe
import SheafModel.SetoidCore
import SheafModel.LocalUnit
import Sheaf.Classical
import SheafModel.KripkeFunction

/-!
# Covers with data, separation and gluing

An element of a sheaf is given by a compatible family over a cover. To compute with it, the covers and the membership in
them are data.

* `CoverSystem`: the covers of every stage, their members, closed under restriction and dense for the topology.
* `LocallySeparated`: elements of a code that are related at the stages of a dense sieve are related.
* `CoverGluing`: a compatible family over a cover has an amalgamation.
-/

set_option autoImplicit false

namespace SheafModel

universe v w

open Sheaf

variable {K : BasePreorder.{v}}

/-! ## Covers with data, separation and gluing -/

/-- **A covering system with data** on a preorder with a topology: for every stage a type of
covers, for every cover and every later stage a type of membership witnesses (data), closed under
restriction, and the sieve of the stages with a witness dense. -/
structure CoverSystem (K : BasePreorder.{v}) (top : Topology K) : Type (v + 1) where
  /-- The covers of a stage. -/
  Cov : K.P → Type v
  /-- The membership witnesses of a stage below the covered one. -/
  mem : ∀ {p : K.P}, Cov p → ∀ (q : K.P), K.le q p → Type v
  /-- Membership is closed under restriction. -/
  memRes : ∀ {p : K.P} (c : Cov p) {q s : K.P} (h : K.le q p) (h' : K.le s q),
    mem c q h → mem c s (K.trans h' h)
  /-- The sieve of the members is dense. -/
  dense : ∀ {p : K.P} (c : Cov p),
    (top.j ⟨fun q h => Nonempty (mem c q h),
      fun _ _ h h' x => x.elim fun m => ⟨memRes c h h' m⟩⟩).1 p (K.refl p)

variable {C : KripkeCore.{v, w} K} {top : Topology K}

/-- A family of elements of the restrictions of a code over the members of a cover is
compatible when the restriction of each value is related to the value at every later member. -/
def CoverCompatible (C : KripkeCore.{v, w} K) {top : Topology K} (Z : CoverSystem K top) {p : K.P} {ℓ : Nat}
    {A : (C.S p).U ℓ} (c : Z.Cov p)
    (f : ∀ (q : K.P) (h : K.le q p), Z.mem c q h → (C.S q).El (C.resU h A)) : Prop :=
  ∀ (q s : K.P) (h : K.le q p) (h' : K.le s q) (m : Z.mem c q h)
    (m' : Z.mem c s (K.trans h' h)),
    Related (C.S s) (C.resEl h' (f q h m)) (f s (K.trans h' h) m')

/-- **Separation at every level**: elements related at the stages of a dense sieve are
related. -/
def LocallySeparated (C : KripkeCore.{v, w} K) (top : Topology K) : Prop :=
  ∀ {p : K.P} {ℓ : Nat} {A : (C.S p).U ℓ} (T : Sieve K p), (top.j T).1 p (K.refl p) →
    ∀ (x y : (C.S p).El A),
      (∀ (q : K.P) (h : K.le q p), T.1 q h → (C.S q).Eqv _ (C.resEl h x) (C.resEl h y)) →
      (C.S p).Eqv A x y

/-- **Gluing at every level** along the covers of a covering system: a compatible family over a
cover has an amalgamation. -/
structure CoverGluing (C : KripkeCore.{v, w} K) {top : Topology K} (Z : CoverSystem K top) : Type (max v w) where
  /-- The glued element. -/
  glue : ∀ {p : K.P} {ℓ : Nat} {A : (C.S p).U ℓ} (c : Z.Cov p)
    (f : ∀ (q : K.P) (h : K.le q p), Z.mem c q h → (C.S q).El (C.resU h A)),
    CoverCompatible C Z c f → (C.S p).El A
  /-- It restricts to the value at every member. -/
  glue_amalg : ∀ {p : K.P} {ℓ : Nat} {A : (C.S p).U ℓ} (c : Z.Cov p)
    (f : ∀ (q : K.P) (h : K.le q p), Z.mem c q h → (C.S q).El (C.resU h A))
    (hc : CoverCompatible C Z c f) (q : K.P) (h : K.le q p) (m : Z.mem c q h),
    (C.S q).Eqv _ (C.resEl h (glue c f hc)) (f q h m)

end SheafModel
