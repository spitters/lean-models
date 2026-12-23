/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Cwf.Formers2

/-!
# Quotients at `max 1 ℓ`

The quotient former over a natural model `M : CwF C`. The quotient of a type of level `ℓ` has level
`max 1 ℓ`, so the quotient of a proposition has level `1` (in Lean, `Quot` of a type in `Sort u` is
in `Sort u`). A relation on a type `A : Ty ℓ Γ` is a proposition `R` in the context
of two variables of type `A` (`ext2 Γ A`). The quotient `Quot A R : Ty (max 1 ℓ) Γ` comes with

* the quotient map `mkHom A R : ext Γ A → ext Γ (Quot A R)` over `Γ` (`Quot.mk`);
* `sound`: the quotient map coequalises the two projections `proj1`, `proj2` restricted to `R`
  (`Quot.sound`);
* `lift`: a term over `ext Γ A` of a type `X` over `Γ` that takes equal values at related
  arguments factors through the quotient map (`Quot.lift`), with `ι` (`lift_mk`);
* `ind`: induction into propositions (`Quot.ind`);

natural in the context (`subTy_Quot`, `mkHom_wk`, `subTm_lift`). This is the existence part of the
universal property of the coequaliser in the slice over `Γ`, for maps into types. Uniqueness is not
a field; it follows from `ind` when the model has an identity type with reflection. These are the
quotient types of M. Hofmann, *Extensional concepts in intensional type theory* (1995), written over
a natural model.

Helpers on two-variable contexts: `wkSelf A` (the type `A` in the context `ext Γ A`), `ext2`,
`proj1`, `proj2`, `sec2` (the section of a pair of terms) and the double weakening `wk2`.
-/

namespace Cwf

universe u v w

namespace CwF

variable {C : Cat.{u, v}} (M : CwF.{u, v, w} C)

/-! ## Two-variable contexts -/

/-- The type `A` in the context `ext Γ A`: the type of the second of two variables. -/
def wkSelf {ℓ : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ) : M.Ty ℓ (M.ext Γ A) := M.subTy (M.p A) A

/-- The context of two variables of type `A`. -/
abbrev ext2 {ℓ : Nat} (Γ : C.Obj) (A : M.Ty ℓ Γ) : C.Obj := M.ext (M.ext Γ A) (M.wkSelf A)

/-- The first variable: `(x, y) ↦ x`. -/
def proj1 {ℓ : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ) : C.Hom (M.ext2 Γ A) (M.ext Γ A) := M.p (M.wkSelf A)

theorem tp_q_wkSelf {ℓ : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ) :
    M.tp (M.q (M.wkSelf A)) = M.subTy (C.comp (M.p (M.wkSelf A)) (M.p A)) A := by
  rw [M.tp_q, wkSelf, ← M.subTy_comp]

/-- The second variable: `(x, y) ↦ y`. -/
def proj2 {ℓ : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ) : C.Hom (M.ext2 Γ A) (M.ext Γ A) :=
  M.pair (C.comp (M.p (M.wkSelf A)) (M.p A)) (M.q (M.wkSelf A)) (M.tp_q_wkSelf A)

theorem tp_sec2 {ℓ : Nat} {Γ : C.Obj} {A : M.Ty ℓ Γ} (a : M.Tm ℓ Γ) (ha : M.tp a = A)
    (b : M.Tm ℓ Γ) (hb : M.tp b = A) : M.tp b = M.subTy (M.sec a ha) (M.wkSelf A) := by
  rw [wkSelf, ← M.subTy_comp, M.sec_p, M.subTy_id, hb]

/-- The section of a pair of terms: `⟨id, a, b⟩ : Γ → ext2 Γ A`. -/
def sec2 {ℓ : Nat} {Γ : C.Obj} {A : M.Ty ℓ Γ} (a : M.Tm ℓ Γ) (ha : M.tp a = A) (b : M.Tm ℓ Γ)
    (hb : M.tp b = A) : C.Hom Γ (M.ext2 Γ A) :=
  M.pair (M.sec a ha) b (M.tp_sec2 a ha b hb)

theorem tp_q_wk2 {ℓ : Nat} {Δ Γ : C.Obj} (σ : C.Hom Δ Γ) (A : M.Ty ℓ Γ) :
    M.tp (M.q (M.wkSelf (M.subTy σ A))) =
      M.subTy (C.comp (M.p (M.wkSelf (M.subTy σ A))) (M.wk σ A)) (M.wkSelf A) := by
  rw [M.tp_q, wkSelf, wkSelf, M.subTy_comp (M.p _) (M.wk σ A), ← M.subTy_comp (M.wk σ A) (M.p A),
    M.wk_p, M.subTy_comp (M.p _) σ]

/-- **Double weakening**: `ext2 Δ A[σ] → ext2 Γ A` over `σ`. -/
def wk2 {ℓ : Nat} {Δ Γ : C.Obj} (σ : C.Hom Δ Γ) (A : M.Ty ℓ Γ) :
    C.Hom (M.ext2 Δ (M.subTy σ A)) (M.ext2 Γ A) :=
  M.pair (C.comp (M.p (M.wkSelf (M.subTy σ A))) (M.wk σ A)) (M.q (M.wkSelf (M.subTy σ A)))
    (M.tp_q_wk2 σ A)

/-! ## Quotients -/

/-- **Quotients at `max 1 ℓ`** (`Quot`, `Quot.mk`, `Quot.sound`, `Quot.lift`, `Quot.ind`),
natural in the context. -/
structure QuotF where
  /-- The quotient of `A` by the relation `R`. -/
  Quot : {ℓ : Nat} → {Γ : C.Obj} → (A : M.Ty ℓ Γ) → M.Ty 0 (M.ext2 Γ A) → M.Ty (max 1 ℓ) Γ
  subTy_Quot : ∀ {ℓ : Nat} {Δ Γ : C.Obj} (σ : C.Hom Δ Γ) (A : M.Ty ℓ Γ)
    (R : M.Ty 0 (M.ext2 Γ A)),
    M.subTy σ (Quot A R) = Quot (M.subTy σ A) (M.subTy (M.wk2 σ A) R)
  /-- The quotient map (`Quot.mk`), a morphism over `Γ`. -/
  mkHom : {ℓ : Nat} → {Γ : C.Obj} → (A : M.Ty ℓ Γ) → (R : M.Ty 0 (M.ext2 Γ A)) →
    C.Hom (M.ext Γ A) (M.ext Γ (Quot A R))
  mkHom_p : ∀ {ℓ : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ) (R : M.Ty 0 (M.ext2 Γ A)),
    C.comp (mkHom A R) (M.p (Quot A R)) = M.p A
  /-- `Quot.sound`: the quotient map identifies related elements. -/
  sound : ∀ {ℓ : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ) (R : M.Ty 0 (M.ext2 Γ A)),
    C.comp (M.p R) (C.comp (M.proj1 A) (mkHom A R)) =
      C.comp (M.p R) (C.comp (M.proj2 A) (mkHom A R))
  /-- `Quot.lift`: a term respecting the relation factors through the quotient. -/
  lift : {ℓ k : Nat} → {Γ : C.Obj} → (A : M.Ty ℓ Γ) → (R : M.Ty 0 (M.ext2 Γ A)) →
    (X : M.Ty k Γ) → (f : M.Tm k (M.ext Γ A)) → M.tp f = M.subTy (M.p A) X →
    M.subTm (C.comp (M.p R) (M.proj1 A)) f = M.subTm (C.comp (M.p R) (M.proj2 A)) f →
    M.Tm k (M.ext Γ (Quot A R))
  tp_lift : ∀ {ℓ k : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ) (R : M.Ty 0 (M.ext2 Γ A)) (X : M.Ty k Γ)
    (f : M.Tm k (M.ext Γ A)) (hf : M.tp f = M.subTy (M.p A) X)
    (hr : M.subTm (C.comp (M.p R) (M.proj1 A)) f = M.subTm (C.comp (M.p R) (M.proj2 A)) f),
    M.tp (lift A R X f hf hr) = M.subTy (M.p (Quot A R)) X
  /-- `ι`: `Quot.lift f h (Quot.mk a) = f a`. -/
  lift_mk : ∀ {ℓ k : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ) (R : M.Ty 0 (M.ext2 Γ A)) (X : M.Ty k Γ)
    (f : M.Tm k (M.ext Γ A)) (hf : M.tp f = M.subTy (M.p A) X)
    (hr : M.subTm (C.comp (M.p R) (M.proj1 A)) f = M.subTm (C.comp (M.p R) (M.proj2 A)) f),
    M.subTm (mkHom A R) (lift A R X f hf hr) = f
  /-- `Quot.ind`: induction into propositions. -/
  ind : {ℓ : Nat} → {Γ : C.Obj} → (A : M.Ty ℓ Γ) → (R : M.Ty 0 (M.ext2 Γ A)) →
    (P : M.Ty 0 (M.ext Γ (Quot A R))) → (h : M.Tm 0 (M.ext Γ A)) →
    M.tp h = M.subTy (mkHom A R) P → M.Tm 0 (M.ext Γ (Quot A R))
  tp_ind : ∀ {ℓ : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ) (R : M.Ty 0 (M.ext2 Γ A))
    (P : M.Ty 0 (M.ext Γ (Quot A R))) (h : M.Tm 0 (M.ext Γ A))
    (hh : M.tp h = M.subTy (mkHom A R) P), M.tp (ind A R P h hh) = P
  /-- The quotient map is natural. -/
  mkHom_wk : ∀ {ℓ : Nat} {Δ Γ : C.Obj} (σ : C.Hom Δ Γ) (A : M.Ty ℓ Γ) (R : M.Ty 0 (M.ext2 Γ A)),
    C.comp (mkHom (M.subTy σ A) (M.subTy (M.wk2 σ A) R))
      (C.comp (M.reext (subTy_Quot σ A R).symm) (M.wk σ (Quot A R))) =
      C.comp (M.wk σ A) (mkHom A R)
  /-- `Quot.lift` is natural. -/
  subTm_lift : ∀ {ℓ k : Nat} {Δ Γ : C.Obj} (σ : C.Hom Δ Γ) (A : M.Ty ℓ Γ)
    (R : M.Ty 0 (M.ext2 Γ A)) (X : M.Ty k Γ) (f : M.Tm k (M.ext Γ A))
    (hf : M.tp f = M.subTy (M.p A) X)
    (hr : M.subTm (C.comp (M.p R) (M.proj1 A)) f = M.subTm (C.comp (M.p R) (M.proj2 A)) f)
    (hf' : M.tp (M.subTm (M.wk σ A) f) = M.subTy (M.p (M.subTy σ A)) (M.subTy σ X))
    (hr' : M.subTm (C.comp (M.p (M.subTy (M.wk2 σ A) R)) (M.proj1 (M.subTy σ A)))
        (M.subTm (M.wk σ A) f) =
      M.subTm (C.comp (M.p (M.subTy (M.wk2 σ A) R)) (M.proj2 (M.subTy σ A)))
        (M.subTm (M.wk σ A) f)),
    M.subTm (C.comp (M.reext (subTy_Quot σ A R).symm) (M.wk σ (Quot A R)))
        (lift A R X f hf hr) =
      lift (M.subTy σ A) (M.subTy (M.wk2 σ A) R) (M.subTy σ X) (M.subTm (M.wk σ A) f) hf' hr'

end CwF

end Cwf
