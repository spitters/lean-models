/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Realizability.Pi
import Cwf.Quot

/-!
# Quotients of assemblies

The elements of the quotient of `T` by a relation `R` are the classes of `R`, and a realizer of a class
is a realizer of one of its elements (van Oosten, *Realizability*, §1.5, on coequalizers of
assemblies). `Quot.mk` is tracked by the identity, and `Quot.lift f` by the value that tracks `f`.
-/

namespace Realizability

open Cwf ApplicativeStructure

universe u w

variable {A : ApplicativeStructure.{u}} {P : A.PCA}

/-- **The quotient assembly**: the realizers of a class are the realizers of its
representatives. -/
def quotAssembly (X : Assembly.{u, w} P) (r : X.X → X.X → Prop) : Assembly.{u, w} P where
  X := Quot r
  R q e := ∃ x, Quot.mk r x = q ∧ X.R x e
  total q := by
    induction q using Quot.ind with
    | mk x =>
      obtain ⟨e, he⟩ := X.total x
      exact ⟨e, x, rfl, he⟩
  val _ e := by
    rintro ⟨x, -, hx⟩
    exact X.val x e hx

/-- The relation of a quotient, from a family of ∇ propositions over two variables. -/
def quotRel {ℓ : Nat} {Γ : Assembly.{u, w} P} (T : Ty ℓ Γ) (R : (assemblyCwF P).Ty 0 ((assemblyCwF P).ext2 Γ T))
    (γ : Γ.X) (x y : (T.1 γ).X) : Prop :=
  Nonempty (R.1 ⟨⟨γ, x⟩, y⟩).X

variable (P)

/-- The quotient type former on families. -/
def quotTy {ℓ : Nat} {Γ : Assembly.{u, w} P} (T : Ty ℓ Γ) (R : (assemblyCwF P).Ty 0 ((assemblyCwF P).ext2 Γ T)) :
    Ty (max 1 ℓ) Γ :=
  ⟨fun γ => quotAssembly (T.1 γ) (quotRel T R γ), fun h => absurd h (Nat.ne_of_gt (Nat.le_max_left 1 ℓ))⟩

/-- **Quotients** in the natural model of assemblies. -/
def quot : (assemblyCwF P).QuotF where
  Quot T R := quotTy P T R
  subTy_Quot _ _ _ := rfl
  mkHom T R := ⟨fun z => ⟨z.1, Quot.mk _ z.2⟩, by
    obtain ⟨f, hfD, hf⟩ := P.ident
    refine ⟨f, hfD, fun z p hp => ⟨p, (hf ((extAssembly _ T).val z p hp)).mpr rfl, ?_⟩⟩
    obtain ⟨d, e, hd, he, hde⟩ := hp
    exact ⟨d, e, hd, ⟨z.2, rfl, he⟩, hde⟩⟩
  mkHom_p _ _ := rfl
  sound T R := TrackedMap.ext (funext fun z => Sigma.ext rfl (heq_of_eq (Quot.sound ⟨z.2⟩)))
  lift T R X f hf hr := ⟨(assemblyCwF P).subTy ((assemblyCwF P).p (quotTy P T R)) X,
    fun z => Quot.lift (fun x => castCarrier hf ⟨z.1, x⟩ (f.sec ⟨z.1, x⟩))
      (fun x y hxy => by
        obtain ⟨w⟩ := hxy
        have h := Tm.sec_heq hr ⟨⟨⟨z.1, x⟩, y⟩, w⟩
        exact eq_of_heq ((castCarrier_heq hf _ _).trans (h.trans (castCarrier_heq hf _ _).symm)))
      z.2, by
    obtain ⟨r, hrD, hr'⟩ := f.tracked
    refine ⟨r, hrD, fun z p hp => ?_⟩
    obtain ⟨γ, q⟩ := z
    obtain ⟨d, e, hd, ⟨x, hxq, hx⟩, hde⟩ := hp
    dsimp only at hd hx hxq
    show ∃ b, A.app r p b ∧ (X.1 γ).R _ b
    rw [← hxq]
    obtain ⟨b, hb, hb'⟩ := hr' ⟨γ, x⟩ p ⟨d, e, hd, hx, hde⟩
    exact ⟨b, hb, (castCarrier_R hf ⟨γ, x⟩ _ b).mpr hb'⟩⟩
  tp_lift _ _ _ _ _ _ := rfl
  lift_mk T R X f hf hr := Tm.ext' hf.symm fun z => castCarrier_heq hf z (f.sec z)
  ind T R Q h hh := ⟨Q, fun z => nablaElem (Q.2 rfl z)
      (Quot.ind (β := fun q => Nonempty (Q.1 ⟨z.1, q⟩).X)
        (fun x => ⟨castCarrier hh ⟨z.1, x⟩ (h.sec ⟨z.1, x⟩)⟩) z.2),
    Tracked.toNablaLike (fun z y a ha => nabla_R (Q.2 rfl z) y a ha) _⟩
  tp_ind _ _ _ _ _ := rfl
  mkHom_wk _ _ _ := rfl
  subTm_lift σ T R X f hf hr hf' hr' := by
    refine Tm.ext' rfl fun z => ?_
    obtain ⟨δ, q⟩ := z
    induction q using Quot.ind with
    | mk x => rfl

end Realizability
