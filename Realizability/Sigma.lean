/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Realizability.NaturalModel
import Cwf.Formers2

/-!
# `Σ`-types of assemblies

The elements of `Σ A B` are the dependent pairs, and a realizer of a pair is a pair of realizers of its
components (van Oosten, *Realizability*, §1.5). Pairing is tracked by `PCA.fork`, the projections by the
projections of the algebra.
-/

namespace Realizability

open Cwf ApplicativeStructure

universe u w

variable {A : ApplicativeStructure.{u}} {P : A.PCA}

theorem max1_ne_zero (n : Nat) : max 1 n ≠ 0 := Nat.ne_of_gt (Nat.le_max_left 1 n)

/-- The first components of a tracked section of a family of `Σ`s are tracked. -/
theorem tracked_proj₁ {Γ : Assembly.{u, w} P} {X : Γ.X → Assembly.{u, w} P}
    {Y : (γ : Γ.X) → (X γ).X → Assembly.{u, w} P} {s : (γ : Γ.X) → (sigAssembly (X γ) (Y γ)).X}
    (h : Tracked Γ (fun γ => sigAssembly (X γ) (Y γ)) s) : Tracked Γ X (fun γ => (s γ).1) := by
  obtain ⟨r, hrD, hr⟩ := h
  obtain ⟨c, hcD, hc⟩ := P.compose hrD P.fst_D
  refine ⟨c, hcD, fun γ a ha => ?_⟩
  obtain ⟨p, hp, d, e, hd, he, hde⟩ := hr γ a ha
  exact ⟨d, (hc (Γ.val γ a ha)).mpr
    ⟨p, hp, P.fst_pair ((X γ).val _ _ hd) ((Y γ _).val _ _ he) hde⟩, hd⟩

/-- The second components of a tracked section of a family of `Σ`s are tracked. -/
theorem tracked_proj₂ {Γ : Assembly.{u, w} P} {X : Γ.X → Assembly.{u, w} P}
    {Y : (γ : Γ.X) → (X γ).X → Assembly.{u, w} P} {s : (γ : Γ.X) → (sigAssembly (X γ) (Y γ)).X}
    (h : Tracked Γ (fun γ => sigAssembly (X γ) (Y γ)) s) : Tracked Γ (fun γ => Y γ (s γ).1) (fun γ => (s γ).2) := by
  obtain ⟨r, hrD, hr⟩ := h
  obtain ⟨c, hcD, hc⟩ := P.compose hrD P.snd_D
  refine ⟨c, hcD, fun γ a ha => ?_⟩
  obtain ⟨p, hp, d, e, hd, he, hde⟩ := hr γ a ha
  exact ⟨e, (hc (Γ.val γ a ha)).mpr
    ⟨p, hp, P.snd_pair ((X γ).val _ _ hd) ((Y γ _).val _ _ he) hde⟩, he⟩

variable (P)

/-- The `Σ`-type former on families. -/
def sigTy {ℓ ℓ' : Nat} {Γ : Assembly.{u, w} P} (T : Ty ℓ Γ) (B : Ty ℓ' (extAssembly Γ T)) :
    Ty (max 1 (max ℓ ℓ')) Γ :=
  ⟨fun γ => sigAssembly (T.1 γ) (fun x => B.1 ⟨γ, x⟩), fun h => absurd h (max1_ne_zero _)⟩

/-- **`Σ`-types** in the natural model of assemblies. -/
def sig : (assemblyCwF P).SigF where
  Sig T B := sigTy P T B
  subTy_Sig _ _ _ := rfl
  pr T B a ha b hb := ⟨sigTy P T B, fun γ => ⟨castCarrier ha γ (a.sec γ), castCarrier hb γ (b.sec γ)⟩,
    tracked_sig (Y := fun γ x => B.1 ⟨γ, x⟩) _ _ (tracked_castCarrier ha a.tracked) (tracked_castCarrier hb b.tracked)⟩
  tp_pr _ _ _ _ _ _ := rfl
  fst T B s hs := ⟨T, fun γ => (castCarrier hs γ (s.sec γ)).1,
    tracked_proj₁ (Y := fun γ x => B.1 ⟨γ, x⟩) (tracked_castCarrier hs s.tracked)⟩
  tp_fst _ _ _ _ := rfl
  snd T B s hs := ⟨_, fun γ => (castCarrier hs γ (s.sec γ)).2,
    tracked_proj₂ (Y := fun γ x => B.1 ⟨γ, x⟩) (tracked_castCarrier hs s.tracked)⟩
  tp_snd _ _ _ _ := rfl
  fst_pr T B a ha b hb h := by
    obtain ⟨Ta, sa, ta⟩ := a
    obtain ⟨Tb, sb, tb⟩ := b
    cases ha
    cases hb
    rfl
  snd_pr T B a ha b hb h := by
    obtain ⟨Ta, sa, ta⟩ := a
    obtain ⟨Tb, sb, tb⟩ := b
    cases ha
    cases hb
    rfl
  pr_fst_snd T B s hs := by
    obtain ⟨Ts, ss, ts⟩ := s
    cases hs
    rfl
  subTm_fst σ T B s hs hs' := by
    obtain ⟨Ts, ss, ts⟩ := s
    cases hs
    rfl
  subTm_snd σ T B s hs hs' := by
    obtain ⟨Ts, ss, ts⟩ := s
    cases hs
    rfl

end Realizability
