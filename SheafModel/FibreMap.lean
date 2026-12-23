/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.BooleanCode
import SheafModel.ProductFamily

/-!
# Carrying an element to a family over a product

A map from a family `B₁` over `A₁` to a family `E` over `A₁ × A₂` carries an element of the sheafification of `B₁` over `F₁` to one of
the sheafification of `E` over the pair `(F₁, F₂)` (`sheafInjLeft`; `sheafInjRight` for the second factor). It respects the
relations, and it is injective if the map of families is.
-/

set_option autoImplicit false

namespace SheafModel

universe u

open Sheaf

section Inj

variable {K : BasePreorder.{u}} [Topology K] {Γ : Ctx K} {A₁ A₂ : Ty Γ} {B₁ : Ty (ext Γ A₁)}
  {B₂ : Ty (ext Γ A₂)} {E : Ty (ext Γ (Ty.prod A₁ A₂))}

section Left

variable (φ : ∀ p γ (a : (Ty.prod A₁ A₂).V p γ), B₁.V p ⟨γ, a.1⟩ → E.V p ⟨γ, a⟩)
  (φ_R : ∀ {p q} {h : K.le q p} {γ γ'} (r : Γ.R h γ γ') {a a'}
    (s : (Ty.prod A₁ A₂).R r a a') {x y}, B₁.R (edge r s.fst) x y →
      E.R (edge r s) (φ p γ a x) (φ q γ' a' y))

/-- **An element over `F₁`, carried over the pair `(F₁, F₂)` by a fibre map.** -/
def depInjLeft {p : K.P} {γ : Γ.V p} {F₁ : PlusEl A₁ p γ} (Y₁ : PlusDepEl B₁ F₁)
    (F₂ : PlusEl A₂ p γ) : PlusDepEl E (pP F₁ F₂) where
  D := Cover.prod Y₁.D F₂.C
  π t k m := mpair (Y₁.π t k (mfst m)) (msnd m)
  y t k m γt rt := φ t γt _ (Y₁.y t k (mfst m) γt rt)
  c t s k k' m m' γt γs rt rs :=
    φ_R rs ((pP F₁ F₂).c t s k k' (mpair (Y₁.π t k (mfst m)) (msnd m))
        (mpair (Y₁.π s _ (mfst m')) (msnd m')) γt γs rt rs)
      (Y₁.c t s k k' (mfst m) (mfst m') γt γs rt rs)

/-- `depInjLeft` respects the relations. -/
theorem depInjLeft_R {p q : K.P} {h : K.le q p} {γ : Γ.V p} {γ' : Γ.V q} (r : Γ.R h γ γ')
    {F₁ : PlusEl A₁ p γ} {F₂ : PlusEl A₂ p γ} {G₁ : PlusEl A₁ q γ'} {G₂ : PlusEl A₂ q γ'}
    (s : (Ty.prod (Ty.plus A₁) (Ty.plus A₂)).R r ⟨F₁, F₂⟩ ⟨G₁, G₂⟩)
    {Y₁ : PlusDepEl B₁ F₁} {Z₁ : PlusDepEl B₁ G₁}
    (e : (Ty.plusDep B₁).R (edge r s.fst) Y₁ Z₁) :
    (Ty.plusDep E).R (edge r (Ty.plusProdIso.inv_R r s)) (depInjLeft φ φ_R Y₁ F₂)
      (depInjLeft φ φ_R Z₁ G₂) := by
  obtain ⟨T, hT, H⟩ := e
  exact ⟨T, hT, fun t k mt mY mZ γt rt aP =>
    φ_R (Γ.R_refl t γt) aP (H t k mt (mfst mY) (mfst mZ) γt rt aP.fst)⟩

/-- The inverse of `Ty.plusProdIso` as a substitution of extended contexts. -/
def pinvHom (A₁ A₂ : Ty Γ) :
    Hom (ext Γ (Ty.prod (Ty.plus A₁) (Ty.plus A₂))) (ext Γ (Ty.plus (Ty.prod A₁ A₂))) where
  map p x := ⟨x.1, Ty.plusProdIso.inv p x.1 x.2⟩
  rel e := ⟨e.fst, Ty.plusProdIso.inv_R e.fst e.snd⟩

/-- **An element of the dependent associated sheaf over `T₁`, carried over `(T₁, T₂)`.** -/
def sheafInjLeft {p : K.P} {γ : Γ.V p} {T₁ : (Ty.sheafify A₁).V p γ}
    (Y₁ : (Ty.sheafDep B₁).V p ⟨γ, T₁⟩) (T₂ : (Ty.sheafify A₂).V p γ) :
    (Ty.sheafDep E).V p ⟨γ, Ty.sheafifyProdIso.inv p γ ⟨T₁, T₂⟩⟩ :=
  let Z := depInjLeft (A₁ := Ty.plus A₁) (A₂ := Ty.plus A₂) (B₁ := Ty.plusDep B₁)
    (E := (Ty.plusDep E).sub (pinvHom A₁ A₂)) (fun _ _ a Y => depInjLeft φ φ_R (F₁ := a.1) Y a.2)
    (fun r _ _ s _ _ e => depInjLeft_R φ φ_R r s e) Y₁ T₂
  ⟨Z.D, Z.π, Z.y, Z.c⟩

/-- `sheafInjLeft` respects the relations. -/
theorem sheafInjLeft_R {p q : K.P} {h : K.le q p} {γ : Γ.V p} {γ' : Γ.V q} (r : Γ.R h γ γ')
    {T₁ : (Ty.sheafify A₁).V p γ} {T₂ : (Ty.sheafify A₂).V p γ}
    {T₁' : (Ty.sheafify A₁).V q γ'} {T₂' : (Ty.sheafify A₂).V q γ'}
    (s : (Ty.prod (Ty.sheafify A₁) (Ty.sheafify A₂)).R r ⟨T₁, T₂⟩ ⟨T₁', T₂'⟩)
    {Y₁ : (Ty.sheafDep B₁).V p ⟨γ, T₁⟩} {Z₁ : (Ty.sheafDep B₁).V q ⟨γ', T₁'⟩}
    (e : (Ty.sheafDep B₁).R (edge r s.fst) Y₁ Z₁) :
    (Ty.sheafDep E).R (edge r (Ty.sheafifyProdIso.inv_R r s)) (sheafInjLeft φ φ_R Y₁ T₂)
      (sheafInjLeft φ φ_R Z₁ T₂') := by
  obtain ⟨T, hT, H⟩ := depInjLeft_R (A₁ := Ty.plus A₁) (A₂ := Ty.plus A₂) (B₁ := Ty.plusDep B₁)
    (E := (Ty.plusDep E).sub (pinvHom A₁ A₂)) (fun _ _ a Y => depInjLeft φ φ_R (F₁ := a.1) Y a.2)
    (fun r _ _ s _ _ e => depInjLeft_R φ φ_R r s e) r s e
  obtain ⟨S₁, hS₁, HS₁⟩ := s.fst
  obtain ⟨S₂, hS₂, HS₂⟩ := s.snd
  refine ⟨Sieve.and T (Sieve.and S₁ S₂), hT.and (hS₁.and hS₂), fun t k mt mY mZ γt rt _ => ?_⟩
  obtain ⟨m₀, m₁, m₂⟩ := mt
  exact H t k m₀ mY mZ γt rt ⟨HS₁ t k m₁ _ _ γt rt, HS₂ t k m₂ _ _ γt rt⟩

end Left

section Right

variable (ψ : ∀ p γ (a : (Ty.prod A₁ A₂).V p γ), B₂.V p ⟨γ, a.2⟩ → E.V p ⟨γ, a⟩)
  (ψ_R : ∀ {p q} {h : K.le q p} {γ γ'} (r : Γ.R h γ γ') {a a'}
    (s : (Ty.prod A₁ A₂).R r a a') {x y}, B₂.R (edge r s.snd) x y →
      E.R (edge r s) (ψ p γ a x) (ψ q γ' a' y))

/-- **An element over `F₂`, carried over the pair `(F₁, F₂)` by a fibre map.** -/
def depInjRight {p : K.P} {γ : Γ.V p} (F₁ : PlusEl A₁ p γ) {F₂ : PlusEl A₂ p γ}
    (Y₂ : PlusDepEl B₂ F₂) : PlusDepEl E (pP F₁ F₂) where
  D := Cover.prod F₁.C Y₂.D
  π t k m := mpair (mfst m) (Y₂.π t k (msnd m))
  y t k m γt rt := ψ t γt _ (Y₂.y t k (msnd m) γt rt)
  c t s k k' m m' γt γs rt rs :=
    ψ_R rs ((pP F₁ F₂).c t s k k' (mpair (mfst m) (Y₂.π t k (msnd m)))
        (mpair (mfst m') (Y₂.π s _ (msnd m'))) γt γs rt rs)
      (Y₂.c t s k k' (msnd m) (msnd m') γt γs rt rs)

/-- `depInjRight` respects the relations. -/
theorem depInjRight_R {p q : K.P} {h : K.le q p} {γ : Γ.V p} {γ' : Γ.V q} (r : Γ.R h γ γ')
    {F₁ : PlusEl A₁ p γ} {F₂ : PlusEl A₂ p γ} {G₁ : PlusEl A₁ q γ'} {G₂ : PlusEl A₂ q γ'}
    (s : (Ty.prod (Ty.plus A₁) (Ty.plus A₂)).R r ⟨F₁, F₂⟩ ⟨G₁, G₂⟩)
    {Y₂ : PlusDepEl B₂ F₂} {Z₂ : PlusDepEl B₂ G₂}
    (e : (Ty.plusDep B₂).R (edge r s.snd) Y₂ Z₂) :
    (Ty.plusDep E).R (edge r (Ty.plusProdIso.inv_R r s)) (depInjRight ψ ψ_R F₁ Y₂)
      (depInjRight ψ ψ_R G₁ Z₂) := by
  obtain ⟨T, hT, H⟩ := e
  exact ⟨T, hT, fun t k mt mY mZ γt rt aP =>
    ψ_R (Γ.R_refl t γt) aP (H t k mt (msnd mY) (msnd mZ) γt rt aP.snd)⟩

/-- **An element of the dependent associated sheaf over `T₂`, carried over `(T₁, T₂)`.** -/
def sheafInjRight {p : K.P} {γ : Γ.V p} (T₁ : (Ty.sheafify A₁).V p γ)
    {T₂ : (Ty.sheafify A₂).V p γ} (Y₂ : (Ty.sheafDep B₂).V p ⟨γ, T₂⟩) :
    (Ty.sheafDep E).V p ⟨γ, Ty.sheafifyProdIso.inv p γ ⟨T₁, T₂⟩⟩ :=
  let Z := depInjRight (A₁ := Ty.plus A₁) (A₂ := Ty.plus A₂) (B₂ := Ty.plusDep B₂)
    (E := (Ty.plusDep E).sub (pinvHom A₁ A₂)) (fun _ _ a Y => depInjRight ψ ψ_R a.1 (F₂ := a.2) Y)
    (fun r _ _ s _ _ e => depInjRight_R ψ ψ_R r s e) T₁ Y₂
  ⟨Z.D, Z.π, Z.y, Z.c⟩

/-- `sheafInjRight` respects the relations. -/
theorem sheafInjRight_R {p q : K.P} {h : K.le q p} {γ : Γ.V p} {γ' : Γ.V q} (r : Γ.R h γ γ')
    {T₁ : (Ty.sheafify A₁).V p γ} {T₂ : (Ty.sheafify A₂).V p γ}
    {T₁' : (Ty.sheafify A₁).V q γ'} {T₂' : (Ty.sheafify A₂).V q γ'}
    (s : (Ty.prod (Ty.sheafify A₁) (Ty.sheafify A₂)).R r ⟨T₁, T₂⟩ ⟨T₁', T₂'⟩)
    {Y₂ : (Ty.sheafDep B₂).V p ⟨γ, T₂⟩} {Z₂ : (Ty.sheafDep B₂).V q ⟨γ', T₂'⟩}
    (e : (Ty.sheafDep B₂).R (edge r s.snd) Y₂ Z₂) :
    (Ty.sheafDep E).R (edge r (Ty.sheafifyProdIso.inv_R r s)) (sheafInjRight ψ ψ_R T₁ Y₂)
      (sheafInjRight ψ ψ_R T₁' Z₂) := by
  obtain ⟨T, hT, H⟩ := depInjRight_R (A₁ := Ty.plus A₁) (A₂ := Ty.plus A₂) (B₂ := Ty.plusDep B₂)
    (E := (Ty.plusDep E).sub (pinvHom A₁ A₂)) (fun _ _ a Y => depInjRight ψ ψ_R a.1 (F₂ := a.2) Y)
    (fun r _ _ s _ _ e => depInjRight_R ψ ψ_R r s e) r s e
  obtain ⟨S₁, hS₁, HS₁⟩ := s.fst
  obtain ⟨S₂, hS₂, HS₂⟩ := s.snd
  refine ⟨Sieve.and T (Sieve.and S₁ S₂), hT.and (hS₁.and hS₂), fun t k mt mY mZ γt rt _ => ?_⟩
  obtain ⟨m₀, m₁, m₂⟩ := mt
  exact H t k m₀ mY mZ γt rt ⟨HS₁ t k m₁ _ _ γt rt, HS₂ t k m₂ _ _ γt rt⟩

end Right

section InjL

variable (φ : ∀ p γ (a : (Ty.prod A₁ A₂).V p γ), B₁.V p ⟨γ, a.1⟩ → E.V p ⟨γ, a⟩)
  (φ_R : ∀ {p q} {h : K.le q p} {γ γ'} (r : Γ.R h γ γ') {a a'}
    (s : (Ty.prod A₁ A₂).R r a a') {x y}, B₁.R (edge r s.fst) x y →
      E.R (edge r s) (φ p γ a x) (φ q γ' a' y))
  (φ_inj : ∀ p γ (a a' : (Ty.prod A₁ A₂).V p γ) (s : (Ty.prod A₁ A₂).R (Γ.R_refl p γ) a a') x y,
    E.R (edge (Γ.R_refl p γ) s) (φ p γ a x) (φ p γ a' y) → B₁.R (edge (Γ.R_refl p γ) s.fst) x y)

include φ_inj in
/-- **Carrying over the pair is injective**, over related pairs. -/
theorem depInjLeft_inj {p : K.P} {γ : Γ.V p} {F₁ G₁ : PlusEl A₁ p γ} {F₂ G₂ : PlusEl A₂ p γ}
    (s : (Ty.prod (Ty.plus A₁) (Ty.plus A₂)).R (Γ.R_refl p γ) ⟨F₁, F₂⟩ ⟨G₁, G₂⟩)
    {Y₁ : PlusDepEl B₁ F₁} {Z₁ : PlusDepEl B₁ G₁}
    (e : (Ty.plusDep E).R (edge (Γ.R_refl p γ) (Ty.plusProdIso.inv_R (Γ.R_refl p γ) s))
      (depInjLeft φ φ_R Y₁ F₂) (depInjLeft φ φ_R Z₁ G₂)) :
    (Ty.plusDep B₁).R (edge (Γ.R_refl p γ) s.fst) Y₁ Z₁ := by
  obtain ⟨T, hT, H⟩ := e
  obtain ⟨S, hS, HS⟩ := s.snd
  refine ⟨Sieve.and (Sieve.and T S) (Sieve.and F₂.C.sieve G₂.C.sieve),
    (hT.and hS).and (F₂.C.sieve_dense.and G₂.C.sieve_dense), fun t k mt mY mZ γt rt a => ?_⟩
  obtain ⟨⟨m₀, mS⟩, ⟨m₂⟩, ⟨n₂⟩⟩ := mt
  have aP : (Ty.prod A₁ A₂).R (Γ.R_refl t γt)
      ((pP F₁ F₂).x t _ (mpair (Y₁.π t _ mY) m₂) γt (Γ.R_trans (Γ.R_refl p γ) rt))
      ((pP G₁ G₂).x t k (mpair (Z₁.π t k mZ) n₂) γt rt) :=
    ⟨a, HS t k mS m₂ n₂ γt rt⟩
  exact φ_inj t γt _ _ aP _ _ (H t k m₀ (mpair mY m₂) (mpair mZ n₂) γt rt aP)

include φ_inj in
/-- **Carrying over the pair is injective**, in the dependent associated sheaf. -/
theorem sheafInjLeft_inj {p : K.P} {γ : Γ.V p} {T₁ : (Ty.sheafify A₁).V p γ}
    {T₂ : (Ty.sheafify A₂).V p γ} {Y₁ Z₁ : (Ty.sheafDep B₁).V p ⟨γ, T₁⟩}
    (e : (Ty.sheafDep E).R (edge (Γ.R_refl p γ)
        ((Ty.sheafify (Ty.prod A₁ A₂)).R_refl p γ (Ty.sheafifyProdIso.inv p γ ⟨T₁, T₂⟩)))
      (sheafInjLeft φ φ_R Y₁ T₂) (sheafInjLeft φ φ_R Z₁ T₂)) :
    (Ty.sheafDep B₁).R (edge (Γ.R_refl p γ) ((Ty.sheafify A₁).R_refl p γ T₁)) Y₁ Z₁ := by
  obtain ⟨T, hT, H⟩ := e
  exact depInjLeft_inj (A₁ := Ty.plus A₁) (A₂ := Ty.plus A₂) (B₁ := Ty.plusDep B₁)
    (E := (Ty.plusDep E).sub (pinvHom A₁ A₂))
    (fun _ _ a Y => depInjLeft φ φ_R (F₁ := a.1) Y a.2) (fun r _ _ s _ _ e => depInjLeft_R φ φ_R r s e)
    (fun _ _ _ _ s x y e => depInjLeft_inj φ φ_R φ_inj (Y₁ := x) (Z₁ := y) s e)
    ((Ty.prod (Ty.sheafify A₁) (Ty.sheafify A₂)).R_refl p γ ⟨T₁, T₂⟩)
    ⟨T, hT, fun t k mt mY mZ γt rt a => H t k mt mY mZ γt rt
      (Ty.plusProdIso.inv_R (Γ.R_refl t γt) a)⟩

section InjR

variable (ψ : ∀ p γ (a : (Ty.prod A₁ A₂).V p γ), B₂.V p ⟨γ, a.2⟩ → E.V p ⟨γ, a⟩)
  (ψ_R : ∀ {p q} {h : K.le q p} {γ γ'} (r : Γ.R h γ γ') {a a'}
    (s : (Ty.prod A₁ A₂).R r a a') {x y}, B₂.R (edge r s.snd) x y →
      E.R (edge r s) (ψ p γ a x) (ψ q γ' a' y))
  (ψ_inj : ∀ p γ (a a' : (Ty.prod A₁ A₂).V p γ) (s : (Ty.prod A₁ A₂).R (Γ.R_refl p γ) a a') x y,
    E.R (edge (Γ.R_refl p γ) s) (ψ p γ a x) (ψ p γ a' y) → B₂.R (edge (Γ.R_refl p γ) s.snd) x y)

include ψ_inj in
/-- **Carrying over the pair is injective**, over related pairs (second factor). -/
theorem depInjRight_inj {p : K.P} {γ : Γ.V p} {F₁ G₁ : PlusEl A₁ p γ} {F₂ G₂ : PlusEl A₂ p γ}
    (s : (Ty.prod (Ty.plus A₁) (Ty.plus A₂)).R (Γ.R_refl p γ) ⟨F₁, F₂⟩ ⟨G₁, G₂⟩)
    {Y₂ : PlusDepEl B₂ F₂} {Z₂ : PlusDepEl B₂ G₂}
    (e : (Ty.plusDep E).R (edge (Γ.R_refl p γ) (Ty.plusProdIso.inv_R (Γ.R_refl p γ) s))
      (depInjRight ψ ψ_R F₁ Y₂) (depInjRight ψ ψ_R G₁ Z₂)) :
    (Ty.plusDep B₂).R (edge (Γ.R_refl p γ) s.snd) Y₂ Z₂ := by
  obtain ⟨T, hT, H⟩ := e
  obtain ⟨S, hS, HS⟩ := s.fst
  refine ⟨Sieve.and (Sieve.and T S) (Sieve.and F₁.C.sieve G₁.C.sieve),
    (hT.and hS).and (F₁.C.sieve_dense.and G₁.C.sieve_dense), fun t k mt mY mZ γt rt a => ?_⟩
  obtain ⟨⟨m₀, mS⟩, ⟨m₁⟩, ⟨n₁⟩⟩ := mt
  have aP : (Ty.prod A₁ A₂).R (Γ.R_refl t γt)
      ((pP F₁ F₂).x t _ (mpair m₁ (Y₂.π t _ mY)) γt (Γ.R_trans (Γ.R_refl p γ) rt))
      ((pP G₁ G₂).x t k (mpair n₁ (Z₂.π t k mZ)) γt rt) :=
    ⟨HS t k mS m₁ n₁ γt rt, a⟩
  exact ψ_inj t γt _ _ aP _ _ (H t k m₀ (mpair m₁ mY) (mpair n₁ mZ) γt rt aP)

include ψ_inj in
/-- **Carrying over the pair is injective**, in the dependent associated sheaf (second
factor). -/
theorem sheafInjRight_inj {p : K.P} {γ : Γ.V p} {T₁ : (Ty.sheafify A₁).V p γ}
    {T₂ : (Ty.sheafify A₂).V p γ} {Y₂ Z₂ : (Ty.sheafDep B₂).V p ⟨γ, T₂⟩}
    (e : (Ty.sheafDep E).R (edge (Γ.R_refl p γ)
        ((Ty.sheafify (Ty.prod A₁ A₂)).R_refl p γ (Ty.sheafifyProdIso.inv p γ ⟨T₁, T₂⟩)))
      (sheafInjRight ψ ψ_R T₁ Y₂) (sheafInjRight ψ ψ_R T₁ Z₂)) :
    (Ty.sheafDep B₂).R (edge (Γ.R_refl p γ) ((Ty.sheafify A₂).R_refl p γ T₂)) Y₂ Z₂ := by
  obtain ⟨T, hT, H⟩ := e
  exact depInjRight_inj (A₁ := Ty.plus A₁) (A₂ := Ty.plus A₂) (B₂ := Ty.plusDep B₂)
    (E := (Ty.plusDep E).sub (pinvHom A₁ A₂))
    (fun _ _ a Y => depInjRight ψ ψ_R a.1 (F₂ := a.2) Y) (fun r _ _ s _ _ e => depInjRight_R ψ ψ_R r s e)
    (fun _ _ _ _ s x y e => depInjRight_inj ψ ψ_R ψ_inj (Y₂ := x) (Z₂ := y) s e)
    ((Ty.prod (Ty.sheafify A₁) (Ty.sheafify A₂)).R_refl p γ ⟨T₁, T₂⟩)
    ⟨T, hT, fun t k mt mY mZ γt rt a => H t k mt mY mZ γt rt
      (Ty.plusProdIso.inv_R (Γ.R_refl t γt) a)⟩

end InjR

end InjL

end Inj

end SheafModel
