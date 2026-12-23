/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.GluedOperation

/-!
# The dependent sheafification along a map of bases

A map `f : A → A'` and a map of families `B → B'` over it give a map of the sheafified families over the sheafification of `f`
(`sheafDepMap`). If the map of families is invertible, so is this one (`sheafDepUnmap`).
-/

set_option autoImplicit false

namespace SheafModel

universe u

open Sheaf

variable {K : BasePreorder.{u}} [Topology K] {Γ : Ctx K}

section Map

variable {A A' : Ty Γ} (f : ∀ p γ, A.V p γ → A'.V p γ)
  (f_R : ∀ {p q} {h : K.le q p} {γ γ'} (r : Γ.R h γ γ') {x y}, A.R r x y →
    A'.R r (f p γ x) (f q γ' y))
  {B : Ty (ext Γ A)} {B' : Ty (ext Γ A')}
  (φ : ∀ p γ a, B.V p ⟨γ, a⟩ → B'.V p ⟨γ, f p γ a⟩)
  (φ_R : ∀ {p q} {h : K.le q p} {γ γ'} (r : Γ.R h γ γ') {a a'} (s : A.R r a a') {x y},
    B.R (edge r s) x y → B'.R (edge r (f_R r s)) (φ p γ a x) (φ q γ' a' y))

/-- **An element of the dependent plus construction over `F`, mapped over `plusMap f F`.** -/
def plusDepMap {p : K.P} {γ : Γ.V p} {F : PlusEl A p γ} (Y : PlusDepEl B F) :
    PlusDepEl B' (plusMap f f_R F) where
  D := Y.D
  π := Y.π
  y t k m γt rt := φ t γt _ (Y.y t k m γt rt)
  c t s k k' m m' γt γs rt rs := φ_R rs (F.c t s k k' (Y.π t k m) (Y.π s _ m') γt γs rt rs)
    (Y.c t s k k' m m' γt γs rt rs)

/-- `plusDepMap` respects the relations. -/
theorem plusDepMap_R {p q : K.P} {h : K.le q p} {γ : Γ.V p} {γ' : Γ.V q} (r : Γ.R h γ γ')
    {F : PlusEl A p γ} {G : PlusEl A q γ'} (s : (Ty.plus A).R r F G) {Y : PlusDepEl B F}
    {Z : PlusDepEl B G} (e : (Ty.plusDep B).R (edge r s) Y Z) :
    (Ty.plusDep B').R (edge r (plusMap_R f f_R r s)) (plusDepMap f f_R φ φ_R Y)
      (plusDepMap f f_R φ φ_R Z) := by
  obtain ⟨T, hT, H⟩ := e
  obtain ⟨S, hS, HS⟩ := s
  refine ⟨Sieve.and T S, hT.and hS, fun t k mt mY mZ γt rt _ => ?_⟩
  obtain ⟨m₁, m₂⟩ := mt
  change Y.D.C t _ at mY
  change Z.D.C t k at mZ
  have a := HS t k m₂ (Y.π t _ mY) (Z.π t k mZ) γt rt
  exact φ_R (Γ.R_refl t γt) a (H t k m₁ mY mZ γt rt a)

/-- **An element of the dependent associated sheaf over `T`, mapped over `sheafMap f T`.** -/
def sheafDepMap {p : K.P} {γ : Γ.V p} {T : (Ty.sheafify A).V p γ}
    (Y : (Ty.sheafDep B).V p ⟨γ, T⟩) : (Ty.sheafDep B').V p ⟨γ, sheafMap f f_R T⟩ :=
  plusDepMap (A := Ty.plus A) (A' := Ty.plus A') (fun _ _ F => plusMap f f_R F)
    (fun r _ _ e => plusMap_R f f_R r e) (B := Ty.plusDep B) (B' := Ty.plusDep B')
    (fun _ _ _ Y => plusDepMap f f_R φ φ_R Y) (fun r _ _ s _ _ e => plusDepMap_R f f_R φ φ_R r s e)
    Y

/-- `sheafDepMap` respects the relations. -/
theorem sheafDepMap_R {p q : K.P} {h : K.le q p} {γ : Γ.V p} {γ' : Γ.V q} (r : Γ.R h γ γ')
    {T : (Ty.sheafify A).V p γ} {T' : (Ty.sheafify A).V q γ'} (s : (Ty.sheafify A).R r T T')
    {Y : (Ty.sheafDep B).V p ⟨γ, T⟩} {Z : (Ty.sheafDep B).V q ⟨γ', T'⟩}
    (e : (Ty.sheafDep B).R (edge r s) Y Z) :
    (Ty.sheafDep B').R (edge r (sheafMap_R f f_R r s)) (sheafDepMap f f_R φ φ_R Y)
      (sheafDepMap f f_R φ φ_R Z) :=
  plusDepMap_R (A := Ty.plus A) (A' := Ty.plus A') (fun _ _ F => plusMap f f_R F)
    (fun r _ _ e => plusMap_R f f_R r e) (B := Ty.plusDep B) (B' := Ty.plusDep B')
    (fun _ _ _ Y => plusDepMap f f_R φ φ_R Y) (fun r _ _ s _ _ e => plusDepMap_R f f_R φ φ_R r s e)
    r s e

variable (ψ : ∀ p γ a, B'.V p ⟨γ, f p γ a⟩ → B.V p ⟨γ, a⟩)
  (ψ_R : ∀ {p q} {h : K.le q p} {γ γ'} (r : Γ.R h γ γ') {a a'} (s : A.R r a a') {x y},
    B'.R (edge r (f_R r s)) x y → B.R (edge r s) (ψ p γ a x) (ψ q γ' a' y))

/-- **An element of the dependent plus construction over `plusMap f F`, mapped back over `F`.** -/
def plusDepUnmap {p : K.P} {γ : Γ.V p} {F : PlusEl A p γ} (Y : PlusDepEl B' (plusMap f f_R F)) :
    PlusDepEl B F where
  D := Y.D
  π := Y.π
  y t k m γt rt := ψ t γt _ (Y.y t k m γt rt)
  c t s k k' m m' γt γs rt rs := ψ_R rs (F.c t s k k' (Y.π t k m) (Y.π s _ m') γt γs rt rs)
    (Y.c t s k k' m m' γt γs rt rs)

/-- `plusDepUnmap` respects the relations. -/
theorem plusDepUnmap_R {p q : K.P} {h : K.le q p} {γ : Γ.V p} {γ' : Γ.V q} (r : Γ.R h γ γ')
    {F : PlusEl A p γ} {G : PlusEl A q γ'} (s : (Ty.plus A).R r F G)
    {Y : PlusDepEl B' (plusMap f f_R F)} {Z : PlusDepEl B' (plusMap f f_R G)}
    (e : (Ty.plusDep B').R (edge r (plusMap_R f f_R r s)) Y Z) :
    (Ty.plusDep B).R (edge r s) (plusDepUnmap f f_R ψ ψ_R Y) (plusDepUnmap f f_R ψ ψ_R Z) := by
  obtain ⟨T, hT, H⟩ := e
  obtain ⟨S, hS, HS⟩ := s
  refine ⟨Sieve.and T S, hT.and hS, fun t k mt mY mZ γt rt _ => ?_⟩
  obtain ⟨m₁, m₂⟩ := mt
  change Y.D.C t _ at mY
  change Z.D.C t k at mZ
  have a := HS t k m₂ (Y.π t _ mY) (Z.π t k mZ) γt rt
  exact ψ_R (Γ.R_refl t γt) a (H t k m₁ mY mZ γt rt (f_R (Γ.R_refl t γt) a))

variable (ψφ : ∀ p γ a x, B.R (edge (Γ.R_refl p γ) (A.R_refl p γ a)) (ψ p γ a (φ p γ a x)) x)
  (φψ : ∀ p γ a y, B'.R (edge (Γ.R_refl p γ) (A'.R_refl p γ (f p γ a))) (φ p γ a (ψ p γ a y)) y)

include ψφ in
/-- Mapping back after mapping is the identity, up to the relation. -/
theorem plusDepUnmap_map {p : K.P} {γ : Γ.V p} {F : PlusEl A p γ} (Y : PlusDepEl B F) :
    (Ty.plusDep B).R (edge (Γ.R_refl p γ) ((Ty.plus A).R_refl p γ F))
      (plusDepUnmap f f_R ψ ψ_R (plusDepMap f f_R φ φ_R Y)) Y :=
  ⟨Sieve.top _, Sieve.top_dense _, fun t k _ mY mZ γt rt _ =>
    B.R_trans (ψφ t γt _ _) (Y.c t t k (K.refl t) mY mZ γt γt rt (Γ.R_refl t γt))⟩

include φψ in
/-- Mapping after mapping back is the identity, up to the relation. -/
theorem plusDepMap_unmap {p : K.P} {γ : Γ.V p} {F : PlusEl A p γ}
    (Y : PlusDepEl B' (plusMap f f_R F)) :
    (Ty.plusDep B').R (edge (Γ.R_refl p γ) ((Ty.plus A').R_refl p γ (plusMap f f_R F)))
      (plusDepMap f f_R φ φ_R (plusDepUnmap f f_R ψ ψ_R Y)) Y :=
  ⟨Sieve.top _, Sieve.top_dense _, fun t k _ mY mZ γt rt _ =>
    B'.R_trans (φψ t γt _ _) (Y.c t t k (K.refl t) mY mZ γt γt rt (Γ.R_refl t γt))⟩

/-- **An element of the dependent associated sheaf over `sheafMap f T`, mapped back over `T`.** -/
def sheafDepUnmap {p : K.P} {γ : Γ.V p} {T : (Ty.sheafify A).V p γ}
    (Y : (Ty.sheafDep B').V p ⟨γ, sheafMap f f_R T⟩) : (Ty.sheafDep B).V p ⟨γ, T⟩ :=
  plusDepUnmap (A := Ty.plus A) (A' := Ty.plus A') (fun _ _ F => plusMap f f_R F)
    (fun r _ _ e => plusMap_R f f_R r e) (B := Ty.plusDep B) (B' := Ty.plusDep B')
    (fun _ _ _ Y => plusDepUnmap f f_R ψ ψ_R Y)
    (fun r _ _ s _ _ e => plusDepUnmap_R f f_R ψ ψ_R r s e) Y

/-- `sheafDepUnmap` respects the relations. -/
theorem sheafDepUnmap_R {p q : K.P} {h : K.le q p} {γ : Γ.V p} {γ' : Γ.V q} (r : Γ.R h γ γ')
    {T : (Ty.sheafify A).V p γ} {T' : (Ty.sheafify A).V q γ'} (s : (Ty.sheafify A).R r T T')
    {Y : (Ty.sheafDep B').V p ⟨γ, sheafMap f f_R T⟩}
    {Z : (Ty.sheafDep B').V q ⟨γ', sheafMap f f_R T'⟩}
    (e : (Ty.sheafDep B').R (edge r (sheafMap_R f f_R r s)) Y Z) :
    (Ty.sheafDep B).R (edge r s) (sheafDepUnmap f f_R ψ ψ_R Y) (sheafDepUnmap f f_R ψ ψ_R Z) :=
  plusDepUnmap_R (A := Ty.plus A) (A' := Ty.plus A') (fun _ _ F => plusMap f f_R F)
    (fun r _ _ e => plusMap_R f f_R r e) (B := Ty.plusDep B) (B' := Ty.plusDep B')
    (fun _ _ _ Y => plusDepUnmap f f_R ψ ψ_R Y)
    (fun r _ _ s _ _ e => plusDepUnmap_R f f_R ψ ψ_R r s e) r s e

include ψφ in
/-- An inverse law, up to the relation. -/
theorem sheafDepUnmap_map {p : K.P} {γ : Γ.V p} {T : (Ty.sheafify A).V p γ}
    (Y : (Ty.sheafDep B).V p ⟨γ, T⟩) :
    (Ty.sheafDep B).R (edge (Γ.R_refl p γ) ((Ty.sheafify A).R_refl p γ T))
      (sheafDepUnmap f f_R ψ ψ_R (sheafDepMap f f_R φ φ_R Y)) Y :=
  plusDepUnmap_map (A := Ty.plus A) (A' := Ty.plus A') (fun _ _ F => plusMap f f_R F)
    (fun r _ _ e => plusMap_R f f_R r e) (B := Ty.plusDep B) (B' := Ty.plusDep B')
    (fun _ _ _ Y => plusDepMap f f_R φ φ_R Y) (fun r _ _ s _ _ e => plusDepMap_R f f_R φ φ_R r s e)
    (fun _ _ _ Y => plusDepUnmap f f_R ψ ψ_R Y)
    (fun r _ _ s _ _ e => plusDepUnmap_R f f_R ψ ψ_R r s e)
    (fun _ _ _ Y => plusDepUnmap_map f f_R φ φ_R ψ ψ_R ψφ Y) Y

include φψ in
/-- An inverse law, up to the relation. -/
theorem sheafDepMap_unmap {p : K.P} {γ : Γ.V p} {T : (Ty.sheafify A).V p γ}
    (Y : (Ty.sheafDep B').V p ⟨γ, sheafMap f f_R T⟩) :
    (Ty.sheafDep B').R (edge (Γ.R_refl p γ) ((Ty.sheafify A').R_refl p γ (sheafMap f f_R T)))
      (sheafDepMap f f_R φ φ_R (sheafDepUnmap f f_R ψ ψ_R Y)) Y :=
  plusDepMap_unmap (A := Ty.plus A) (A' := Ty.plus A') (fun _ _ F => plusMap f f_R F)
    (fun r _ _ e => plusMap_R f f_R r e) (B := Ty.plusDep B) (B' := Ty.plusDep B')
    (fun _ _ _ Y => plusDepMap f f_R φ φ_R Y) (fun r _ _ s _ _ e => plusDepMap_R f f_R φ φ_R r s e)
    (fun _ _ _ Y => plusDepUnmap f f_R ψ ψ_R Y)
    (fun r _ _ s _ _ e => plusDepUnmap_R f f_R ψ ψ_R r s e)
    (fun _ _ _ Y => plusDepMap_unmap f f_R φ φ_R ψ ψ_R φψ Y) Y

end Map

end SheafModel
