/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Cwf.Formers

/-!
# `Σ`-types, identity types and the empty proposition

Further formers over a natural model `M : CwF C`, in the style of `Cwf/Formers.lean`.

* `SigF`: `Σ`-types landing in `max 1 (max ℓ ℓ')` (Lean's `PSigma`), with pairing `pr`, the
  projections `fst` and `snd`, natural in the context, `β` (`fst_pr`, `snd_pr`) and `η`
  (`pr_fst_snd`) (Awodey §2.3, `Σ`-types in natural models).
* `ExtIdAll`: the identity type `Id A a b` of level `0` (Lean's `Eq`), with `refl` and equality
  reflection (`eq_of_id`): a model in which `Id` is the equaliser, as in the set model and in
  every topos. Its large elimination (`Eq.rec` into every level) is transport along an equation
  of terms (`ExtIdAll.transport`), which is the identity.
* `ExtId`: the same with `Id A a b` for terms `a`, `b` of type `A` only. Every `ExtIdAll` gives an `ExtId`
  (`ExtIdAll.toExtId`).
* `EmptyF`: the empty proposition (`False`) with its large elimination `absurd` into types of
  every level and its `η` law (`absurd_unique`: in a context with a proof of `False` any two
  terms of a type are equal), natural in the context.

Large elimination for syntactic subsingletons in general (an inductive proposition whose
non-propositional fields are determined by its indices, such as `Acc`) is, in this interface,
the composite of `OmegaF.classifyOut` (from a proof of the proposition classifying a subsingleton
type to a term of that type) with the eliminator of that type (`OmegaF.largeElim`).
-/

namespace Cwf

universe u v w

namespace CwF

variable {C : Cat.{u, v}} (M : CwF.{u, v, w} C)

/-! ## `Σ`-types -/

/-- **`Σ`-types** (`PSigma`): pairing and the projections, natural in the context, with `β` and
`η`. -/
structure SigF where
  /-- The dependent sum. -/
  Sig : {ℓ ℓ' : Nat} → {Γ : C.Obj} → (A : M.Ty ℓ Γ) → M.Ty ℓ' (M.ext Γ A) →
    M.Ty (max 1 (max ℓ ℓ')) Γ
  subTy_Sig : ∀ {ℓ ℓ' : Nat} {Δ Γ : C.Obj} (σ : C.Hom Δ Γ) (A : M.Ty ℓ Γ)
    (B : M.Ty ℓ' (M.ext Γ A)), M.subTy σ (Sig A B) = Sig (M.subTy σ A) (M.subTy (M.wk σ A) B)
  /-- Pairing. -/
  pr : {ℓ ℓ' : Nat} → {Γ : C.Obj} → (A : M.Ty ℓ Γ) → (B : M.Ty ℓ' (M.ext Γ A)) →
    (a : M.Tm ℓ Γ) → (ha : M.tp a = A) → (b : M.Tm ℓ' Γ) → M.tp b = M.subTy (M.sec a ha) B →
    M.Tm (max 1 (max ℓ ℓ')) Γ
  tp_pr : ∀ {ℓ ℓ' : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ) (B : M.Ty ℓ' (M.ext Γ A)) (a : M.Tm ℓ Γ)
    (ha : M.tp a = A) (b : M.Tm ℓ' Γ) (hb : M.tp b = M.subTy (M.sec a ha) B),
    M.tp (pr A B a ha b hb) = Sig A B
  /-- The first projection. -/
  fst : {ℓ ℓ' : Nat} → {Γ : C.Obj} → (A : M.Ty ℓ Γ) → (B : M.Ty ℓ' (M.ext Γ A)) →
    (s : M.Tm (max 1 (max ℓ ℓ')) Γ) → M.tp s = Sig A B → M.Tm ℓ Γ
  tp_fst : ∀ {ℓ ℓ' : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ) (B : M.Ty ℓ' (M.ext Γ A))
    (s : M.Tm (max 1 (max ℓ ℓ')) Γ) (hs : M.tp s = Sig A B), M.tp (fst A B s hs) = A
  /-- The second projection. -/
  snd : {ℓ ℓ' : Nat} → {Γ : C.Obj} → (A : M.Ty ℓ Γ) → (B : M.Ty ℓ' (M.ext Γ A)) →
    (s : M.Tm (max 1 (max ℓ ℓ')) Γ) → M.tp s = Sig A B → M.Tm ℓ' Γ
  tp_snd : ∀ {ℓ ℓ' : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ) (B : M.Ty ℓ' (M.ext Γ A))
    (s : M.Tm (max 1 (max ℓ ℓ')) Γ) (hs : M.tp s = Sig A B),
    M.tp (snd A B s hs) = M.subTy (M.sec (fst A B s hs) (tp_fst A B s hs)) B
  /-- `β` for the first projection. -/
  fst_pr : ∀ {ℓ ℓ' : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ) (B : M.Ty ℓ' (M.ext Γ A)) (a : M.Tm ℓ Γ)
    (ha : M.tp a = A) (b : M.Tm ℓ' Γ) (hb : M.tp b = M.subTy (M.sec a ha) B)
    (h : M.tp (pr A B a ha b hb) = Sig A B), fst A B (pr A B a ha b hb) h = a
  /-- `β` for the second projection. -/
  snd_pr : ∀ {ℓ ℓ' : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ) (B : M.Ty ℓ' (M.ext Γ A)) (a : M.Tm ℓ Γ)
    (ha : M.tp a = A) (b : M.Tm ℓ' Γ) (hb : M.tp b = M.subTy (M.sec a ha) B)
    (h : M.tp (pr A B a ha b hb) = Sig A B), snd A B (pr A B a ha b hb) h = b
  /-- `η`. -/
  pr_fst_snd : ∀ {ℓ ℓ' : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ) (B : M.Ty ℓ' (M.ext Γ A))
    (s : M.Tm (max 1 (max ℓ ℓ')) Γ) (hs : M.tp s = Sig A B),
    pr A B (fst A B s hs) (tp_fst A B s hs) (snd A B s hs) (tp_snd A B s hs) = s
  /-- The first projection is natural. -/
  subTm_fst : ∀ {ℓ ℓ' : Nat} {Δ Γ : C.Obj} (σ : C.Hom Δ Γ) (A : M.Ty ℓ Γ)
    (B : M.Ty ℓ' (M.ext Γ A)) (s : M.Tm (max 1 (max ℓ ℓ')) Γ) (hs : M.tp s = Sig A B)
    (hs' : M.tp (M.subTm σ s) = Sig (M.subTy σ A) (M.subTy (M.wk σ A) B)),
    M.subTm σ (fst A B s hs) = fst (M.subTy σ A) (M.subTy (M.wk σ A) B) (M.subTm σ s) hs'
  /-- The second projection is natural. -/
  subTm_snd : ∀ {ℓ ℓ' : Nat} {Δ Γ : C.Obj} (σ : C.Hom Δ Γ) (A : M.Ty ℓ Γ)
    (B : M.Ty ℓ' (M.ext Γ A)) (s : M.Tm (max 1 (max ℓ ℓ')) Γ) (hs : M.tp s = Sig A B)
    (hs' : M.tp (M.subTm σ s) = Sig (M.subTy σ A) (M.subTy (M.wk σ A) B)),
    M.subTm σ (snd A B s hs) = snd (M.subTy σ A) (M.subTy (M.wk σ A) B) (M.subTm σ s) hs'

/-! ## Identity types -/

/-- **Identity types** (`Eq`), of level `0`, with reflexivity and equality reflection. `Id A a b`
is meant for terms `a b` of type `A`; on other arguments only stability under substitution is
asked. -/
structure ExtIdAll where
  /-- The identity type. -/
  Id : {ℓ : Nat} → {Γ : C.Obj} → M.Ty ℓ Γ → M.Tm ℓ Γ → M.Tm ℓ Γ → M.Ty 0 Γ
  subTy_Id : ∀ {ℓ : Nat} {Δ Γ : C.Obj} (σ : C.Hom Δ Γ) (A : M.Ty ℓ Γ) (a b : M.Tm ℓ Γ),
    M.subTy σ (Id A a b) = Id (M.subTy σ A) (M.subTm σ a) (M.subTm σ b)
  /-- Reflexivity. -/
  refl : {ℓ : Nat} → {Γ : C.Obj} → M.Ty ℓ Γ → M.Tm ℓ Γ → M.Tm 0 Γ
  tp_refl : ∀ {ℓ : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ) (a : M.Tm ℓ Γ), M.tp a = A →
    M.tp (refl A a) = Id A a a
  /-- **Equality reflection**: a proof of `Id A a b` makes `a` and `b` equal. -/
  eq_of_id : ∀ {ℓ : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ) (a b : M.Tm ℓ Γ) (e : M.Tm 0 Γ),
    M.tp a = A → M.tp b = A → M.tp e = Id A a b → a = b

namespace ExtIdAll

variable {M} (I : M.ExtIdAll)

include I in
/-- **Large elimination of `Eq`** (`Eq.rec` into a type of any level): along a proof of
`Id A a b`, a term over `a` is a term over `b`, by equality reflection. -/
theorem transport {ℓ k : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ) (a b : M.Tm ℓ Γ) (e : M.Tm 0 Γ)
    (ha : M.tp a = A) (hb : M.tp b = A) (he : M.tp e = I.Id A a b)
    (Cm : M.Ty k (M.ext Γ A)) (t : M.Tm k Γ) (ht : M.tp t = M.subTy (M.sec a ha) Cm) :
    M.tp t = M.subTy (M.sec b hb) Cm := by
  obtain rfl := I.eq_of_id A a b e ha hb he
  exact ht

/-- `refl` is the only proof of `Id A a a` (proof irrelevance). -/
theorem eq_refl (O : M.OmegaF) {ℓ : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ) (a : M.Tm ℓ Γ)
    (ha : M.tp a = A) (e : M.Tm 0 Γ) (he : M.tp e = I.Id A a a) : e = I.refl A a :=
  O.prop_irrel _ _ (he.trans (I.tp_refl A a ha).symm)

end ExtIdAll

/-- **Identity types, for typed terms only**: `Id A a b` takes the proofs that `a` and `b` have
type `A`. `ExtIdAll` asks for an identity type of all pairs of terms, stable under substitution, also
where the terms do not have the type `A`; the model of families over groupoids has no such
operation (`GpdCwF.no_extIdAll`) and has this one (`GpdCwF.extId`). Every `ExtIdAll` gives an `ExtId`
(`ExtIdAll.toExtId`). -/
structure ExtId where
  /-- The identity type. -/
  Id : {ℓ : Nat} → {Γ : C.Obj} → (A : M.Ty ℓ Γ) → (a b : M.Tm ℓ Γ) → M.tp a = A → M.tp b = A →
    M.Ty 0 Γ
  subTy_Id : ∀ {ℓ : Nat} {Δ Γ : C.Obj} (σ : C.Hom Δ Γ) (A : M.Ty ℓ Γ) (a b : M.Tm ℓ Γ)
    (ha : M.tp a = A) (hb : M.tp b = A) (ha' : M.tp (M.subTm σ a) = M.subTy σ A)
    (hb' : M.tp (M.subTm σ b) = M.subTy σ A),
    M.subTy σ (Id A a b ha hb) = Id (M.subTy σ A) (M.subTm σ a) (M.subTm σ b) ha' hb'
  /-- Reflexivity. -/
  refl : {ℓ : Nat} → {Γ : C.Obj} → (A : M.Ty ℓ Γ) → (a : M.Tm ℓ Γ) → M.tp a = A → M.Tm 0 Γ
  tp_refl : ∀ {ℓ : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ) (a : M.Tm ℓ Γ) (ha : M.tp a = A),
    M.tp (refl A a ha) = Id A a a ha ha
  /-- **Equality reflection.** -/
  eq_of_id : ∀ {ℓ : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ) (a b : M.Tm ℓ Γ) (e : M.Tm 0 Γ)
    (ha : M.tp a = A) (hb : M.tp b = A), M.tp e = Id A a b ha hb → a = b

/-- Identity types of all pairs of terms, restricted to the typed ones. -/
def ExtIdAll.toExtId {M : CwF.{u, v, w} C} (I : M.ExtIdAll) : M.ExtId where
  Id A a b _ _ := I.Id A a b
  subTy_Id σ A a b _ _ _ _ := I.subTy_Id σ A a b
  refl A a _ := I.refl A a
  tp_refl := I.tp_refl
  eq_of_id A a b e ha hb he := I.eq_of_id A a b e ha hb he

/-! ## The empty proposition -/

/-- **The empty proposition** (`False`) with its large elimination into types of every level,
natural in the context, and its `η` law. -/
structure EmptyF where
  /-- `False`. -/
  Empty : (Γ : C.Obj) → M.Ty 0 Γ
  subTy_Empty : ∀ {Δ Γ : C.Obj} (σ : C.Hom Δ Γ), M.subTy σ (Empty Γ) = Empty Δ
  /-- `False.rec` into a type of any level. -/
  absurd : {ℓ : Nat} → {Γ : C.Obj} → (A : M.Ty ℓ Γ) → (e : M.Tm 0 Γ) → M.tp e = Empty Γ →
    M.Tm ℓ Γ
  tp_absurd : ∀ {ℓ : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ) (e : M.Tm 0 Γ) (he : M.tp e = Empty Γ),
    M.tp (absurd A e he) = A
  /-- `η`: over a proof of `False` every term is `absurd`. -/
  absurd_unique : ∀ {ℓ : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ) (e : M.Tm 0 Γ) (he : M.tp e = Empty Γ)
    (t : M.Tm ℓ Γ), M.tp t = A → t = absurd A e he

namespace EmptyF

variable {M} (E : M.EmptyF)

/-- `absurd` is natural (from its `η` law). -/
theorem subTm_absurd {ℓ : Nat} {Δ Γ : C.Obj} (σ : C.Hom Δ Γ) (A : M.Ty ℓ Γ) (e : M.Tm 0 Γ)
    (he : M.tp e = E.Empty Γ) (he' : M.tp (M.subTm σ e) = E.Empty Δ) :
    M.subTm σ (E.absurd A e he) = E.absurd (M.subTy σ A) (M.subTm σ e) he' :=
  E.absurd_unique _ _ he' _ (by rw [M.tp_subTm, E.tp_absurd])

end EmptyF

/-! ## Large elimination through the classifier -/

namespace OmegaF

variable {M} (O : M.OmegaF)

/-- **Large elimination for a syntactic subsingleton**: the proposition classifying a subsingleton
type `A` eliminates into `A` (hence, through `A`'s own eliminator, into every type): from a proof
of `classify A` in context `Γ`, the term of `A`. -/
def largeElim {ℓ : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ) (h : M.IsSubsingleton A) (hI : O.NoContent A)
    (e : M.Tm 0 Γ) (he : M.tp e = O.classify A h hI) : M.Tm ℓ Γ :=
  M.subTm (M.sec e he) (O.classifyOut A h hI)

theorem tp_largeElim {ℓ : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ) (h : M.IsSubsingleton A) (hI : O.NoContent A)
    (e : M.Tm 0 Γ) (he : M.tp e = O.classify A h hI) : M.tp (O.largeElim A h hI e he) = A := by
  show M.tp (M.subTm (M.sec e he) (O.classifyOut A h hI)) = A
  rw [M.tp_subTm, O.tp_classifyOut, ← M.subTy_comp, M.sec_p, M.subTy_id]

end OmegaF

end CwF

end Cwf
