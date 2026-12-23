/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Cwf.Cat

/-!
# Categories with families, as natural models

An element of `Cwf.CwF C` is a natural model on the category `C` (S. Awodey, *Natural models of
homotopy type theory*, MSCS 2018), with one representable map `tp : Tm ℓ → Ty ℓ` for each natural
number `ℓ`. Level `0` stands for the sort `Prop` and level `ℓ + 1` for the sort `Type ℓ`; `CwF`
assumes nothing special of level `0` and no relation between the levels (`CwF.OmegaF` and `CwF.Univ`
in `Cwf/Formers.lean` do). The presheaves `Ty ℓ` and `Tm ℓ` on `C` are
given by their sets of sections over each object (`Ty ℓ Γ`, `Tm ℓ Γ`) and the action of morphisms
(`subTy`, `subTm`); `tp` is natural (`tp_subTm`). Representability of `tp` is context
extension: for `A : Ty ℓ Γ` an object `ext Γ A` with the display map `p A` and the generic term
`q A`, universal among pairs of a morphism `σ` and a term of type `A[σ]` (`pair`, `p_pair`,
`q_pair`, `hom_ext`). This is the comprehension of a category with families (P. Dybjer,
*Internal type theory*, TYPES 1995) written in Awodey's form: terms are not indexed by their type,
so the equations of the structure are equations in `Ty` and `Tm` without transport.

A terminal object (`one`, the empty context) is part of the data.

Derived here: `pair_eta` (every morphism into `ext Γ A` is a pairing), `comp_pair`, the weakening
`wk σ A : ext Δ A[σ] → ext Γ A` and the section `sec a : Γ → ext Γ A` of a term `a : A`, with
their equations. The formers of type theory over this core are in `Cwf/Formers.lean`,
`Cwf/Formers2.lean`, `Cwf/Quot.lean`, `Cwf/Bool.lean` and `Cwf/IdJ.lean`.
-/

namespace Cwf

universe u v w

/-- **A natural model on `C`**: a terminal object, the presheaves of types and terms of each level
with the natural map `tp`, and context extension (representability of `tp`). -/
structure CwF (C : Cat.{u, v}) : Type (max u v (w + 1)) where
  /-- The terminal object (the empty context). -/
  one : C.Obj
  /-- The unique morphism into the terminal object. -/
  bang : (X : C.Obj) → C.Hom X one
  bang_unique : ∀ {X : C.Obj} (f : C.Hom X one), f = bang X
  /-- The types of level `ℓ` over `Γ`. -/
  Ty : Nat → C.Obj → Type w
  /-- Substitution in types. -/
  subTy : {ℓ : Nat} → {Δ Γ : C.Obj} → C.Hom Δ Γ → Ty ℓ Γ → Ty ℓ Δ
  subTy_id : ∀ {ℓ : Nat} {Γ : C.Obj} (A : Ty ℓ Γ), subTy (C.id Γ) A = A
  subTy_comp : ∀ {ℓ : Nat} {Θ Δ Γ : C.Obj} (σ : C.Hom Θ Δ) (τ : C.Hom Δ Γ) (A : Ty ℓ Γ),
    subTy (C.comp σ τ) A = subTy σ (subTy τ A)
  /-- The terms of level `ℓ` over `Γ`. -/
  Tm : Nat → C.Obj → Type w
  /-- Substitution in terms. -/
  subTm : {ℓ : Nat} → {Δ Γ : C.Obj} → C.Hom Δ Γ → Tm ℓ Γ → Tm ℓ Δ
  subTm_id : ∀ {ℓ : Nat} {Γ : C.Obj} (t : Tm ℓ Γ), subTm (C.id Γ) t = t
  subTm_comp : ∀ {ℓ : Nat} {Θ Δ Γ : C.Obj} (σ : C.Hom Θ Δ) (τ : C.Hom Δ Γ) (t : Tm ℓ Γ),
    subTm (C.comp σ τ) t = subTm σ (subTm τ t)
  /-- The type of a term: the natural map `Tm ℓ → Ty ℓ`. -/
  tp : {ℓ : Nat} → {Γ : C.Obj} → Tm ℓ Γ → Ty ℓ Γ
  tp_subTm : ∀ {ℓ : Nat} {Δ Γ : C.Obj} (σ : C.Hom Δ Γ) (t : Tm ℓ Γ),
    tp (subTm σ t) = subTy σ (tp t)
  /-- Context extension. -/
  ext : {ℓ : Nat} → (Γ : C.Obj) → Ty ℓ Γ → C.Obj
  /-- The display map. -/
  p : {ℓ : Nat} → {Γ : C.Obj} → (A : Ty ℓ Γ) → C.Hom (ext Γ A) Γ
  /-- The generic term. -/
  q : {ℓ : Nat} → {Γ : C.Obj} → (A : Ty ℓ Γ) → Tm ℓ (ext Γ A)
  tp_q : ∀ {ℓ : Nat} {Γ : C.Obj} (A : Ty ℓ Γ), tp (q A) = subTy (p A) A
  /-- The pairing of a morphism and a term of the substituted type. -/
  pair : {ℓ : Nat} → {Δ Γ : C.Obj} → {A : Ty ℓ Γ} → (σ : C.Hom Δ Γ) → (a : Tm ℓ Δ) →
    tp a = subTy σ A → C.Hom Δ (ext Γ A)
  p_pair : ∀ {ℓ : Nat} {Δ Γ : C.Obj} {A : Ty ℓ Γ} (σ : C.Hom Δ Γ) (a : Tm ℓ Δ)
    (h : tp a = subTy σ A), C.comp (pair σ a h) (p A) = σ
  q_pair : ∀ {ℓ : Nat} {Δ Γ : C.Obj} {A : Ty ℓ Γ} (σ : C.Hom Δ Γ) (a : Tm ℓ Δ)
    (h : tp a = subTy σ A), subTm (pair σ a h) (q A) = a
  /-- A morphism into `ext Γ A` is determined by its two components. -/
  hom_ext : ∀ {ℓ : Nat} {Δ Γ : C.Obj} {A : Ty ℓ Γ} (τ τ' : C.Hom Δ (ext Γ A)),
    C.comp τ (p A) = C.comp τ' (p A) → subTm τ (q A) = subTm τ' (q A) → τ = τ'

namespace CwF

variable {C : Cat.{u, v}} (M : CwF.{u, v, w} C)

/-! ## Pairing -/

theorem tp_subTm_q {ℓ : Nat} {Δ Γ : C.Obj} {A : M.Ty ℓ Γ} (τ : C.Hom Δ (M.ext Γ A)) :
    M.tp (M.subTm τ (M.q A)) = M.subTy (C.comp τ (M.p A)) A := by
  rw [M.tp_subTm, M.tp_q, M.subTy_comp]

/-- **`η` for context extension**: every morphism into `ext Γ A` is the pairing of its
components. -/
theorem pair_eta {ℓ : Nat} {Δ Γ : C.Obj} {A : M.Ty ℓ Γ} (τ : C.Hom Δ (M.ext Γ A)) :
    M.pair (C.comp τ (M.p A)) (M.subTm τ (M.q A)) (M.tp_subTm_q τ) = τ :=
  M.hom_ext _ _ (M.p_pair _ _ _) (M.q_pair _ _ _)

/-- The pairing does not depend on the proof of the typing equation (proof irrelevance), and
respects equal components. -/
theorem pair_congr {ℓ : Nat} {Δ Γ : C.Obj} {A : M.Ty ℓ Γ} {σ σ' : C.Hom Δ Γ} {a a' : M.Tm ℓ Δ}
    (hσ : σ = σ') (ha : a = a') (h : M.tp a = M.subTy σ A) (h' : M.tp a' = M.subTy σ' A) :
    M.pair σ a h = M.pair σ' a' h' := by
  subst hσ ha
  rfl

/-- Precomposition with a pairing. -/
theorem comp_pair {ℓ : Nat} {Θ Δ Γ : C.Obj} {A : M.Ty ℓ Γ} (ρ : C.Hom Θ Δ) (σ : C.Hom Δ Γ)
    (a : M.Tm ℓ Δ) (h : M.tp a = M.subTy σ A) :
    C.comp ρ (M.pair σ a h) =
      M.pair (C.comp ρ σ) (M.subTm ρ a) (by rw [M.tp_subTm, h, M.subTy_comp]) := by
  apply M.hom_ext
  · rw [C.assoc, M.p_pair, M.p_pair]
  · rw [M.subTm_comp, M.q_pair, M.q_pair]

/-! ## Weakening and sections -/

theorem tp_q_sub {ℓ : Nat} {Δ Γ : C.Obj} (σ : C.Hom Δ Γ) (A : M.Ty ℓ Γ) :
    M.tp (M.q (M.subTy σ A)) = M.subTy (C.comp (M.p (M.subTy σ A)) σ) A := by
  rw [M.tp_q, M.subTy_comp]

/-- **Weakening**: the morphism `ext Δ A[σ] → ext Γ A` over `σ` (often written `σ.A`). -/
def wk {ℓ : Nat} {Δ Γ : C.Obj} (σ : C.Hom Δ Γ) (A : M.Ty ℓ Γ) :
    C.Hom (M.ext Δ (M.subTy σ A)) (M.ext Γ A) :=
  M.pair (C.comp (M.p (M.subTy σ A)) σ) (M.q (M.subTy σ A)) (M.tp_q_sub σ A)

theorem wk_p {ℓ : Nat} {Δ Γ : C.Obj} (σ : C.Hom Δ Γ) (A : M.Ty ℓ Γ) :
    C.comp (M.wk σ A) (M.p A) = C.comp (M.p (M.subTy σ A)) σ :=
  M.p_pair _ _ _

theorem wk_q {ℓ : Nat} {Δ Γ : C.Obj} (σ : C.Hom Δ Γ) (A : M.Ty ℓ Γ) :
    M.subTm (M.wk σ A) (M.q A) = M.q (M.subTy σ A) :=
  M.q_pair _ _ _

theorem sec_tp {ℓ : Nat} {Γ : C.Obj} {A : M.Ty ℓ Γ} (a : M.Tm ℓ Γ) (ha : M.tp a = A) :
    M.tp a = M.subTy (C.id Γ) A := by
  rw [M.subTy_id, ha]

/-- **The section of a term**: `⟨id, a⟩ : Γ → ext Γ A` (substitution of `a` for the last
variable). -/
def sec {ℓ : Nat} {Γ : C.Obj} {A : M.Ty ℓ Γ} (a : M.Tm ℓ Γ) (ha : M.tp a = A) :
    C.Hom Γ (M.ext Γ A) :=
  M.pair (C.id Γ) a (M.sec_tp a ha)

theorem sec_p {ℓ : Nat} {Γ : C.Obj} {A : M.Ty ℓ Γ} (a : M.Tm ℓ Γ) (ha : M.tp a = A) :
    C.comp (M.sec a ha) (M.p A) = C.id Γ :=
  M.p_pair _ _ _

theorem sec_q {ℓ : Nat} {Γ : C.Obj} {A : M.Ty ℓ Γ} (a : M.Tm ℓ Γ) (ha : M.tp a = A) :
    M.subTm (M.sec a ha) (M.q A) = a :=
  M.q_pair _ _ _

/-- Substituting into a section: `sec a[σ] ; wk σ = σ ; sec a`. -/
theorem sec_wk {ℓ : Nat} {Δ Γ : C.Obj} {A : M.Ty ℓ Γ} (σ : C.Hom Δ Γ) (a : M.Tm ℓ Γ)
    (ha : M.tp a = A) (ha' : M.tp (M.subTm σ a) = M.subTy σ A) :
    C.comp (M.sec (M.subTm σ a) ha') (M.wk σ A) = C.comp σ (M.sec a ha) := by
  apply M.hom_ext
  · rw [C.assoc, M.wk_p, ← C.assoc, M.sec_p, C.id_comp, C.assoc, M.sec_p, C.comp_id]
  · rw [M.subTm_comp, M.wk_q, M.sec_q, M.subTm_comp, M.sec_q]

/-- The pairing of the display map and the generic term is the identity: `⟨p A, q A⟩ = id`. -/
theorem pair_p_q {ℓ : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ) :
    M.pair (M.p A) (M.q A) (M.tp_q A) = C.id (M.ext Γ A) := by
  apply M.hom_ext
  · rw [M.p_pair, C.id_comp]
  · rw [M.q_pair, M.subTm_id]

/-! ## Equal types, equal extensions -/

/-- The morphism between the extensions by two equal types. -/
def reext {ℓ : Nat} {Γ : C.Obj} {A B : M.Ty ℓ Γ} (h : A = B) : C.Hom (M.ext Γ A) (M.ext Γ B) :=
  M.pair (M.p A) (M.q A) (by rw [M.tp_q, h])

theorem reext_rfl {ℓ : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ) :
    M.reext (rfl : A = A) = C.id (M.ext Γ A) :=
  M.pair_p_q A

theorem reext_p {ℓ : Nat} {Γ : C.Obj} {A B : M.Ty ℓ Γ} (h : A = B) :
    C.comp (M.reext h) (M.p B) = M.p A :=
  M.p_pair _ _ _

theorem reext_q {ℓ : Nat} {Γ : C.Obj} {A B : M.Ty ℓ Γ} (h : A = B) :
    M.subTm (M.reext h) (M.q B) = M.q A :=
  M.q_pair _ _ _

/-! ## Terminal object -/

theorem bang_comp {X Y : C.Obj} (f : C.Hom X Y) : C.comp f (M.bang Y) = M.bang X :=
  M.bang_unique _

end CwF

end Cwf
