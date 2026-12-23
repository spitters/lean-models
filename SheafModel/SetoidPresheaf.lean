/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Sheaf.Basic

/-!
# Presheaves of setoids in any universe, and polynomial functors

The types of level `ℓ` form a presheaf that lies one universe above the types it classifies, over stages in a fixed universe.
`SetoidPresheaf.{v, w} K` is a presheaf of setoids of `Type w` over a preorder `K` in `Type v`, given by its restriction
relation with a chosen restriction.

* `SetoidPresheaf.Hom`: maps, with their pointwise relation.
* `SetoidPresheaf.IsSheaf`: separation along dense sieves, and amalgamation of the compatible families over a cover.
* `SetoidPresheaf.Polynomial t X`: the polynomial functor of a map `t : E → B` at `X`. A point at a stage is a point `b` of `B`
  with a map from the fibre of `t` over `b` to `X`.
-/

set_option autoImplicit false

namespace SheafModel

universe v w w₁ w₂ w₃

open Sheaf

/-! ## Setoid presheaves -/

/-- **A setoid presheaf** on the stages of `K` with values in `Type w`, given by its restriction
relation and a chosen restriction. -/
structure SetoidPresheaf (K : BasePreorder.{v}) : Type (max v (w + 1)) where
  /-- The elements at a stage. -/
  V : K.P → Type w
  /-- `R h x y`: `y` is a restriction of `x` along `h : q ≤ p`. -/
  R : ∀ {p q : K.P}, K.le q p → V p → V q → Prop
  /-- Reflexivity along the identity. -/
  R_refl : ∀ (p : K.P) (x : V p), R (K.refl p) x x
  /-- Symmetry along the identity. -/
  R_symm : ∀ {p : K.P} {x y : V p}, R (K.refl p) x y → R (K.refl p) y x
  /-- Transitivity along composites. -/
  R_trans : ∀ {p q s : K.P} {h : K.le q p} {h' : K.le s q} {x : V p} {y : V q} {z : V s},
    R h x y → R h' y z → R (K.trans h' h) x z
  /-- The chosen restriction. -/
  res : ∀ {p q : K.P}, K.le q p → V p → V q
  /-- The chosen restriction is a restriction. -/
  res_R : ∀ {p q : K.P} (h : K.le q p) (x : V p), R h x (res h x)
  /-- Restrictions are unique up to the relation. -/
  R_func : ∀ {p q : K.P} {h : K.le q p} {x : V p} {y y' : V q}, R h x y → R h x y' →
    R (K.refl q) y y'

variable {K : BasePreorder.{v}}

namespace SetoidPresheaf

variable (X : SetoidPresheaf.{v, w} K)

/-- **Descent of a restriction relation along the first edge**: if `y` restricts `x` along `h`
and `z` restricts `x` along the composite `h' ∘ h`, then `z` restricts `y` along `h'`. -/
theorem R_desc {p q s : K.P} {h : K.le q p} {h' : K.le s q} {x : X.V p} {y : X.V q} {z : X.V s}
    (e : X.R h x y) (e' : X.R (K.trans h' h) x z) : X.R h' y z := by
  have e₁ : X.R (K.trans h' h) x (X.res h' y) := X.R_trans e (X.res_R h' y)
  have e₂ : X.R (K.refl s) (X.res h' y) z := X.R_func e₁ e'
  exact X.R_trans (X.res_R h' y) e₂

/-- Two elements related to a common element along the same edge are related at the target
(`R_func` with the relation at the source). -/
theorem R_func' {p q : K.P} {h : K.le q p} {x x' : X.V p} {y y' : X.V q}
    (ex : X.R (K.refl p) x x') (e : X.R h x y) (e' : X.R h x' y') : X.R (K.refl q) y y' :=
  X.R_func e (X.R_trans ex e')

end SetoidPresheaf

/-! ## Maps of setoid presheaves -/

/-- **A map of setoid presheaves**: a family of maps that preserves the restriction relations. -/
structure SetoidPresheaf.Hom (X : SetoidPresheaf.{v, w₁} K) (Y : SetoidPresheaf.{v, w₂} K) : Type (max v w₁ w₂) where
  /-- The map at a stage. -/
  map : ∀ p, X.V p → Y.V p
  /-- Restrictions go to restrictions. -/
  rel : ∀ {p q : K.P} {h : K.le q p} {x : X.V p} {y : X.V q}, X.R h x y →
    Y.R h (map p x) (map q y)

namespace SetoidPresheaf.Hom

variable {X : SetoidPresheaf.{v, w₁} K} {Y : SetoidPresheaf.{v, w₂} K} {Z : SetoidPresheaf.{v, w₃} K}

/-- The identity map. -/
def id (X : SetoidPresheaf.{v, w₁} K) : SetoidPresheaf.Hom X X where
  map _ x := x
  rel e := e

/-- Composition, `f` after `g`. -/
def comp (f : SetoidPresheaf.Hom Y Z) (g : SetoidPresheaf.Hom X Y) : SetoidPresheaf.Hom X Z where
  map p x := f.map p (g.map p x)
  rel e := f.rel (g.rel e)

/-- **Equality of maps**: pointwise, up to the relation of the target. -/
def Eqv (f g : SetoidPresheaf.Hom X Y) : Prop := ∀ (p : K.P) (x : X.V p), Y.R (K.refl p) (f.map p x) (g.map p x)

end SetoidPresheaf.Hom

/-! ## The sheaf condition -/

section Sheaf

variable [Topology K]

/-- A family of elements of `X` over the members of a cover of `p`. -/
abbrev SetoidPresheaf.CoverFamily (X : SetoidPresheaf.{v, w} K) {p : K.P} (C : Cover K p) : Type (max v w) :=
  ∀ (q : K.P) (h : K.le q p), C.C q h → X.V q

/-- Compatibility of a family over a cover. -/
abbrev SetoidPresheaf.CoverFamily.Compat {X : SetoidPresheaf.{v, w} K} {p : K.P} {C : Cover K p} (x : X.CoverFamily C) : Prop :=
  ∀ (q s : K.P) (h : K.le q p) (h' : K.le s q) (m : C.C q h) (m' : C.C s (K.trans h' h)),
    X.R h' (x q h m) (x s (K.trans h' h) m')

/-- **A sheaf** for the topology of `K`: separated along dense sieves, with a chosen
amalgamation of every compatible family over a cover (`Sheaf.Ty.IsSheaf` for `SetoidPresheaf`). -/
structure SetoidPresheaf.IsSheaf (X : SetoidPresheaf.{v, w} K) : Type (max v w) where
  /-- Separation. -/
  separated : ∀ (p : K.P) (S : Sieve K p), S.Dense → ∀ a b : X.V p,
    (∀ (q : K.P) (h : K.le q p), S.1 q h → X.R (K.refl q) (X.res h a) (X.res h b)) →
    X.R (K.refl p) a b
  /-- The amalgamation. -/
  glue : ∀ (p : K.P) (C : Cover K p) (x : X.CoverFamily C), SetoidPresheaf.CoverFamily.Compat x → X.V p
  /-- It amalgamates. -/
  glue_amalg : ∀ (p : K.P) (C : Cover K p) (x : X.CoverFamily C) (c : SetoidPresheaf.CoverFamily.Compat x)
    (q : K.P) (h : K.le q p) (m : C.C q h), X.R h (glue p C x c) (x q h m)

end Sheaf

/-! ## The polynomial functor of a map -/

section Polynomial

variable {E : SetoidPresheaf.{v, w} K} {B : SetoidPresheaf.{v, w} K} (t : SetoidPresheaf.Hom E B) (X : SetoidPresheaf.{v, w₁} K)

/-- The points of `P_t X` at `p` over `b : B.V p`: a Kripke family of points of `X` over the
points of `E` above the restrictions of `b`, respecting the restriction relations. -/
structure PolynomialFiber {p : K.P} (b : B.V p) : Type (max v w w₁) where
  /-- The value at a point of the fibre. -/
  f : ∀ (q : K.P) (h : K.le q p) (e : E.V q), B.R h b (t.map q e) → X.V q
  /-- Restrictions in the fibre go to restrictions. -/
  nat : ∀ (q s : K.P) (h : K.le q p) (h' : K.le s q) (e : E.V q) (e' : E.V s)
    (r : B.R h b (t.map q e)) (r' : B.R (K.trans h' h) b (t.map s e')),
    E.R h' e e' → X.R h' (f q h e r) (f s (K.trans h' h) e' r')

/-- **The polynomial functor** `P_t X` of `t : E ⟶ B` at `X`: a point `b` of `B` and a Kripke
family of points of `X` over the fibre of `t` above `b`. -/
def SetoidPresheaf.Polynomial : SetoidPresheaf.{v, max v w w₁} K where
  V p := (b : B.V p) × PolynomialFiber t X b
  R {_ q} h x y := B.R h x.1 y.1 ∧
    ∀ (s : K.P) (h' : K.le s q) (e : E.V s) (r : B.R (K.trans h' h) x.1 (t.map s e))
      (r' : B.R h' y.1 (t.map s e)), X.R (K.refl s) (x.2.f s (K.trans h' h) e r) (y.2.f s h' e r')
  R_refl p x := ⟨B.R_refl p x.1, fun s h' e r r' =>
    x.2.nat s s h' (K.refl s) e e r r' (E.R_refl s e)⟩
  R_symm {_ _ _} e := ⟨B.R_symm e.1, fun s h' a r r' =>
    X.R_symm (e.2 s h' a r' r)⟩
  R_trans {_ _ _ _ h' _ _ _} e e' := ⟨B.R_trans e.1 e'.1, fun u k a r r' =>
    X.R_trans (e.2 u (K.trans k h') a r (B.R_desc e.1 r))
      (e'.2 u k a (B.R_desc e.1 r) r')⟩
  res h x := ⟨B.res h x.1,
    { f := fun s h' a r => x.2.f s (K.trans h' h) a (B.R_trans (B.res_R h x.1) r)
      nat := fun _ _ _ _ a a' _ _ ea => x.2.nat _ _ _ _ a a' _ _ ea }⟩
  res_R h x := ⟨B.res_R h x.1, fun s _ a r _ =>
    x.2.nat s s _ (K.refl s) a a r _ (E.R_refl s a)⟩
  R_func {_ _ _ _ _ _} e e' := ⟨B.R_func e.1 e'.1, fun s h' a r r' =>
    X.R_trans (X.R_symm (e.2 s h' a (B.R_trans e.1 r) r)) (e'.2 s h' a (B.R_trans e.1 r) r')⟩

variable {t X}

/-- **The action of the polynomial functor on maps**: post-composition of the family. -/
def SetoidPresheaf.Polynomial.map {Y : SetoidPresheaf.{v, w₂} K} (g : SetoidPresheaf.Hom X Y) : SetoidPresheaf.Hom (SetoidPresheaf.Polynomial t X) (SetoidPresheaf.Polynomial t Y) where
  map _ x := ⟨x.1,
    { f := fun q h e r => g.map q (x.2.f q h e r)
      nat := fun q s h h' e e' r r' ee => g.rel (x.2.nat q s h h' e e' r r' ee) }⟩
  rel e := ⟨e.1, fun s h' a r r' => g.rel (e.2 s h' a r r')⟩

end Polynomial

end SheafModel
