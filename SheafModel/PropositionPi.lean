/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.Proposition

/-!
# `Π` into the propositions

For a type `A` of any level and a family `B` of closed sieves over it, `Π (a : A), B a` is the sieve of the stages at which `B`
holds at every element of `A` at every later stage. It is closed because every value of `B` is (`piS_closed`), so the level of
propositions has products over all levels (`omegaPiOver`): it is impredicative.
-/

set_option autoImplicit false

namespace SheafModel

universe v w

open Sheaf

variable {K : BasePreorder.{v}} [Topology K] {TyA TmA : SetoidPresheaf.{v, w} K} (tpA : SetoidPresheaf.Hom TmA TyA)

/-- The points of `P_{tpA}(Ω_J)`. -/
abbrev PolynomialClassifier : SetoidPresheaf.{v, max v w} K := SetoidPresheaf.Polynomial tpA (SetoidPresheaf.omegaClosed K)

variable {tpA}

/-- **The sieve of `Π(A, B)`**: `B` holds at every later stage at every element of `A` there. -/
def piS {p : K.P} (x : (PolynomialClassifier tpA).V p) : Sieve K p :=
  ⟨fun q h => ∀ (s : K.P) (k : K.le s q) (e : TmA.V s)
      (r : TyA.R (K.trans k h) x.1 (tpA.map s e)),
      (x.2.f s (K.trans k h) e r).1.1 s (K.refl s),
    fun _ _ _ h' H s k e r => H s (K.trans k h') e r⟩

/-- `Π(A, B)` is closed. -/
theorem piS_closed {p : K.P} (x : (PolynomialClassifier tpA).V p) (q : K.P) (h : K.le q p)
    (H : (Topology.j (piS x)).1 q h) : (piS x).1 q h := by
  intro s k e r
  have Hs : (Topology.j (piS x)).1 s (K.trans k h) := (Topology.j (piS x)).2 q s h k H
  have Hd : (Topology.j (Sieve.res (K.trans k h) (piS x))).1 s (K.refl s) :=
    (Topology.j_res (K.trans k h) (K.refl s) (piS x)).2 Hs
  have sub : ∀ (t : K.P) (k' : K.le t s), (Sieve.res (K.trans k h) (piS x)).1 t k' →
      (x.2.f s (K.trans k h) e r).1.1 t k' := by
    intro t k' Ht
    have r' : TyA.R (K.trans k' (K.trans k h)) x.1 (tpA.map t (TmA.res k' e)) :=
      TyA.R_trans (h' := k') r (tpA.rel (TmA.res_R k' e))
    have hv := Ht t (K.refl t) (TmA.res k' e) r'
    have hn := x.2.nat s t (K.trans k h) k' e (TmA.res k' e) r r' (TmA.res_R k' e)
    exact (hn t (K.refl t)).2 hv
  exact (x.2.f s (K.trans k h) e r).2 s (K.refl s)
    (Topology.mono _ _ sub s (K.refl s) Hd)

/-- `Π(A, B)` as a closed sieve. -/
def piΩ {p : K.P} (x : (PolynomialClassifier tpA).V p) : (SetoidPresheaf.omegaClosed K).V p := ⟨piS x, piS_closed x⟩

theorem piΩ_rel {p q : K.P} {h : K.le q p} {x : (PolynomialClassifier tpA).V p} {y : (PolynomialClassifier tpA).V q}
    (E : (PolynomialClassifier tpA).R h x y) : (SetoidPresheaf.omegaClosed K).R h (piΩ x) (piΩ y) := by
  intro s h'
  constructor
  · intro H u k e ry
    have rx : TyA.R (K.trans (K.trans k h') h) x.1 (tpA.map u e) := TyA.R_trans E.1 ry
    exact ((E.2 u (K.trans k h') e rx ry) u (K.refl u)).1 (H u k e rx)
  · intro H u k e rx
    have ry : TyA.R (K.trans k h') y.1 (tpA.map u e) := SetoidPresheaf.R_desc _ E.1 rx
    exact ((E.2 u (K.trans k h') e rx ry) u (K.refl u)).2 (H u k e ry)

variable (tpA)

/-- **The impredicative `Π` from the level `tpA` into `Ω_J` satisfies `PiStructure`.** -/
def omegaPiOver : PiStructure tpA (omegaTp K) (omegaTp K) where
  Pi :=
    { map := fun _ x => piΩ x
      rel := fun E => piΩ_rel E }
  lam :=
    { map := fun _ x => ⟨piΩ ((SetoidPresheaf.Polynomial.map (omegaTp K)).map _ x),
        fun s k e r => (x.2.f s (K.trans k (K.refl _)) e r).2⟩
      rel := fun E => piΩ_rel ((SetoidPresheaf.Polynomial.map (omegaTp K)).rel E) }
  comm p _ := (SetoidPresheaf.omegaClosed K).R_refl p _
  app {p} x f hf := ⟨x.1,
    { f := fun q k e r => ⟨x.2.f q k e r, ((hf p (K.refl p)).1 f.2) q k e r⟩
      nat := fun q s h h' e e' r r' ee => x.2.nat q s h h' e e' r r' ee }⟩
  app_over {p} x _ _ := (PolynomialClassifier tpA).R_refl p x
  lam_app _ _ hf s h' := (hf s h').symm
  app_lam {p} y _ := (SetoidPresheaf.Polynomial tpA (omegaTm K)).R_refl p y

end SheafModel
