/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Realizability.Assembly
import Cwf.Basic

/-!
# The natural model of families of assemblies

`assemblyCwF P` is a natural model in the category of assemblies over `P`:

* a type of level `ℓ` over `Γ` is a family of assemblies over the elements of `Γ`. At level `0` each
  assembly of the family is `nabla P p` for a proposition `p`, so propositions have no computational
  content;
* a term is a section of the family that is tracked by one value;
* the extension of `Γ` by `T` is the dependent sum; a realizer of a pair is a pair of realizers.

The projections are tracked by the projections of `P`, and the pairing by `PCA.fork`. Families of
assemblies as types go back to Streicher, *Semantics of type theory* (1991); for the locally cartesian
closed structure see van Oosten, *Realizability*, §1.5 and §3.2.
-/

namespace Realizability

open Cwf ApplicativeStructure

universe u w

variable {A : ApplicativeStructure.{u}} {P : A.PCA}

/-- A ∇ assembly of a proposition. -/
def IsNabla (Y : Assembly.{u, w} P) : Prop := ∃ p : Prop, Y = nabla P p

/-- **The types of level `ℓ`** over `Γ`: families of assemblies, ∇ propositions at level `0`. -/
def Ty (ℓ : Nat) (Γ : Assembly.{u, w} P) : Type (max u (w + 1)) :=
  {F : Γ.X → Assembly.{u, w} P // ℓ = 0 → ∀ γ, IsNabla (F γ)}

/-- **The terms of level `ℓ`** over `Γ`: a type and a tracked section of it. -/
structure Tm (ℓ : Nat) (Γ : Assembly.{u, w} P) : Type (max u (w + 1)) where
  /-- The type of the term. -/
  ty : Ty ℓ Γ
  /-- The section. -/
  sec : (γ : Γ.X) → (ty.1 γ).X
  /-- It is tracked. -/
  tracked : Tracked Γ ty.1 sec

/-- Terms with equal types and heterogeneously equal sections are equal. -/
theorem Tm.ext' {ℓ : Nat} {Γ : Assembly.{u, w} P} {t t' : Tm ℓ Γ} (h : t.ty = t'.ty)
    (h' : ∀ γ, HEq (t.sec γ) (t'.sec γ)) : t = t' := by
  obtain ⟨T, s, hs⟩ := t
  obtain ⟨T', s', hs'⟩ := t'
  cases h
  have : s = s' := funext fun γ => eq_of_heq (h' γ)
  subst this
  rfl

theorem Tm.sec_heq {ℓ : Nat} {Γ : Assembly.{u, w} P} {t t' : Tm ℓ Γ} (h : t = t') (γ : Γ.X) :
    HEq (t.sec γ) (t'.sec γ) := by
  subst h
  rfl

/-- The cast of an element along an equation of types. -/
abbrev castCarrier {ℓ : Nat} {Γ : Assembly.{u, w} P} {T T' : Ty ℓ Γ} (h : T = T') (γ : Γ.X)
    (x : (T.1 γ).X) : (T'.1 γ).X :=
  cast (congrArg (fun S : Ty ℓ Γ => (S.1 γ).X) h) x

theorem castCarrier_R {ℓ : Nat} {Γ : Assembly.{u, w} P} {T T' : Ty ℓ Γ} (h : T = T') (γ : Γ.X)
    (x : (T.1 γ).X) (a : A.V) : (T'.1 γ).R (castCarrier h γ x) a ↔ (T.1 γ).R x a := by
  subst h
  rfl

theorem castCarrier_heq {ℓ : Nat} {Γ : Assembly.{u, w} P} {T T' : Ty ℓ Γ} (h : T = T') (γ : Γ.X)
    (x : (T.1 γ).X) : HEq (castCarrier h γ x) x :=
  cast_heq _ _

/-! ## Context extension -/

/-- **The `Σ` of a family of assemblies**: the dependent sum of the carriers, realised by the
pairs of realizers. -/
def sigAssembly (X : Assembly.{u, w} P) (Y : X.X → Assembly.{u, w} P) : Assembly.{u, w} P where
  X := Σ x : X.X, (Y x).X
  R z p := ∃ d e, X.R z.1 d ∧ (Y z.1).R z.2 e ∧ P.PairOf d e p
  total z := by
    obtain ⟨d, hd⟩ := X.total z.1
    obtain ⟨e, he⟩ := (Y z.1).total z.2
    obtain ⟨p, hp, -⟩ := P.pairOf_exists (X.val _ _ hd) ((Y z.1).val _ _ he)
    exact ⟨p, d, e, hd, he, hp⟩
  val z p := by
    rintro ⟨d, e, hd, he, hp⟩
    exact P.pairOf_D (X.val _ _ hd) ((Y z.1).val _ _ he) hp

/-- **Context extension**: the `Σ` of the context and the family. -/
abbrev extAssembly {ℓ : Nat} (Γ : Assembly.{u, w} P) (T : Ty ℓ Γ) : Assembly.{u, w} P := sigAssembly Γ T.1

/-- The first projection of a `Σ` is tracked (by `fst`). -/
theorem tracked_sigFst (X : Assembly.{u, w} P) (Y : X.X → Assembly.{u, w} P) :
    Tracked (sigAssembly X Y) (fun _ => X) Sigma.fst := by
  refine ⟨P.fst, P.fst_D, fun z p hp => ?_⟩
  obtain ⟨d, e, hd, he, hde⟩ := hp
  exact ⟨d, P.fst_pair (X.val _ _ hd) ((Y z.1).val _ _ he) hde, hd⟩

/-- The second projection of a `Σ` is tracked (by `snd`). -/
theorem tracked_sigSnd (X : Assembly.{u, w} P) (Y : X.X → Assembly.{u, w} P) :
    Tracked (sigAssembly X Y) (fun z => Y z.1) Sigma.snd := by
  refine ⟨P.snd, P.snd_D, fun z p hp => ?_⟩
  obtain ⟨d, e, hd, he, hde⟩ := hp
  exact ⟨e, P.snd_pair (X.val _ _ hd) ((Y z.1).val _ _ he) hde, he⟩

theorem tracked_fst {ℓ : Nat} (Γ : Assembly.{u, w} P) (T : Ty ℓ Γ) :
    Tracked (extAssembly Γ T) (fun _ => Γ) Sigma.fst :=
  tracked_sigFst Γ T.1

theorem tracked_snd {ℓ : Nat} (Γ : Assembly.{u, w} P) (T : Ty ℓ Γ) :
    Tracked (extAssembly Γ T) (fun z => T.1 z.1) Sigma.snd :=
  tracked_sigSnd Γ T.1

/-- **Pairs of tracked sections are tracked** (by `fork`). -/
theorem tracked_sig {Γ : Assembly.{u, w} P} {X : Γ.X → Assembly.{u, w} P}
    {Y : (γ : Γ.X) → (X γ).X → Assembly.{u, w} P} (s₁ : (γ : Γ.X) → (X γ).X)
    (s₂ : (γ : Γ.X) → (Y γ (s₁ γ)).X) (h₁ : Tracked Γ X s₁) (h₂ : Tracked Γ (fun γ => Y γ (s₁ γ)) s₂) :
    Tracked Γ (fun γ => sigAssembly (X γ) (Y γ)) (fun γ => ⟨s₁ γ, s₂ γ⟩) := by
  obtain ⟨r₁, hr₁D, hr₁⟩ := h₁
  obtain ⟨r₂, hr₂D, hr₂⟩ := h₂
  obtain ⟨f, hfD, hf⟩ := P.fork hr₁D hr₂D
  refine ⟨f, hfD, fun γ a ha => ?_⟩
  obtain ⟨b, hb, hb'⟩ := hr₁ γ a ha
  obtain ⟨c, hc, hc'⟩ := hr₂ γ a ha
  obtain ⟨p, hp, -⟩ := P.pairOf_exists ((X γ).val _ _ hb') ((Y γ (s₁ γ)).val _ _ hc')
  exact ⟨p, (hf (Γ.val γ a ha)).mpr ⟨b, c, hb, hc, hp⟩, b, c, hb', hc', hp⟩

/-- The pairing of a tracked map and a tracked section is tracked. -/
theorem tracked_pair {ℓ : Nat} {Δ Γ : Assembly.{u, w} P} {T : Ty ℓ Γ} (σ : TrackedMap Δ Γ)
    (s : (δ : Δ.X) → (T.1 (σ.f δ)).X) (hs : Tracked Δ (fun δ => T.1 (σ.f δ)) s) :
    Tracked Δ (fun _ => extAssembly Γ T) (fun δ => ⟨σ.f δ, s δ⟩) :=
  tracked_sig (X := fun _ => Γ) (Y := fun _ γ => T.1 γ) σ.f s σ.tracked hs

/-- A tracked section stays tracked along an equation of types. -/
theorem tracked_castCarrier {ℓ : Nat} {Γ : Assembly.{u, w} P} {T T' : Ty ℓ Γ} (h : T = T')
    {s : (γ : Γ.X) → (T.1 γ).X} (hs : Tracked Γ T.1 s) : Tracked Γ T'.1 (fun γ => castCarrier h γ (s γ)) := by
  subst h
  exact hs

variable (P)

/-- **The natural model of families of assemblies over `P`.** -/
@[reducible] def assemblyCwF : CwF.{max u (w + 1), w, max u (w + 1)} (assemblyCat.{u, w} P) where
  one := one P
  bang _ := ⟨fun _ => PUnit.unit, Tracked.toNablaLike (fun _ _ _ h => h) _⟩
  bang_unique _ := rfl
  Ty := Ty
  subTy σ T := ⟨fun δ => T.1 (σ.f δ), fun h _ => T.2 h _⟩
  subTy_id _ := rfl
  subTy_comp _ _ _ := rfl
  Tm := Tm
  subTm σ t := ⟨⟨fun δ => t.ty.1 (σ.f δ), fun h _ => t.ty.2 h _⟩, fun δ => t.sec (σ.f δ),
    Tracked.comp (Z := t.ty.1) σ.tracked t.tracked⟩
  subTm_id _ := rfl
  subTm_comp _ _ _ := rfl
  tp t := t.ty
  tp_subTm _ _ := rfl
  ext Γ T := extAssembly Γ T
  p T := ⟨Sigma.fst, tracked_fst _ T⟩
  q T := ⟨⟨fun z => T.1 z.1, fun h _ => T.2 h _⟩, Sigma.snd, tracked_snd _ T⟩
  tp_q _ := rfl
  pair σ a h := ⟨fun δ => ⟨σ.f δ, castCarrier h δ (a.sec δ)⟩,
    tracked_pair σ _ (by
      obtain ⟨r, hr, hr'⟩ := a.tracked
      refine ⟨r, hr, fun δ d hd => ?_⟩
      obtain ⟨b, hb, hb'⟩ := hr' δ d hd
      exact ⟨b, hb, (castCarrier_R h δ _ b).mpr hb'⟩)⟩
  p_pair _ _ _ := rfl
  q_pair σ a h := Tm.ext' h.symm fun δ => castCarrier_heq h δ (a.sec δ)
  hom_ext τ τ' h₁ h₂ := TrackedMap.ext (funext fun δ =>
    Sigma.ext (congrFun (congrArg TrackedMap.f h₁) δ) (Tm.sec_heq h₂ δ))

end Realizability
