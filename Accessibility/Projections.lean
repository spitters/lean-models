/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Accessibility.Weakening

/-!
# Comparison maps, and the projections of a `Σ`-type along a substitution

The comparison `reext` with respect to weakening, to `Π` and to abstraction, and the projections `fstAt` and `sndAt` of a term
of a substituted `Σ`-type.
-/

namespace Cwf

noncomputable section

open Cat

universe u v w

namespace CwF

variable {C : Cat.{u, v}} (M : CwF.{u, v, w} C) (P : M.PiF Level.imax) (S : M.SigF)

/-! ## The comparison of equal extensions -/

section Helpers

variable {M}

theorem p_pair_assoc {ℓ₀ : Nat} {Θ Δ Γ : C.Obj} {A₀ : M.Ty ℓ₀ Γ} (σ : C.Hom Δ Γ)
    (a : M.Tm ℓ₀ Δ) (ha : M.tp a = M.subTy σ A₀) (h : C.Hom Γ Θ) :
    C.comp (M.pair σ a ha) (C.comp (M.p A₀) h) = C.comp σ h := by
  rw [← C.assoc, M.p_pair]

theorem reext_p_assoc {ℓ₀ : Nat} {Θ Γ : C.Obj} {A₀ A₁ : M.Ty ℓ₀ Γ} (e : A₀ = A₁)
    (h : C.Hom Γ Θ) :
    C.comp (M.reext e) (C.comp (M.p A₁) h) = C.comp (M.p A₀) h := by
  rw [← C.assoc, M.reext_p]

theorem reext_comp {ℓ₀ : Nat} {Γ : C.Obj} {A₀ A₁ A₂ : M.Ty ℓ₀ Γ} (e : A₀ = A₁) (e' : A₁ = A₂) :
    C.comp (M.reext e) (M.reext e') = M.reext (e.trans e') := by
  subst e e'
  rw [M.reext_rfl, C.id_comp]

/-- `unlam` over equal domains. -/
theorem unlam_reext (P : M.PiF Level.imax) {ℓ₀ ℓ₁ : Nat} {Δ : C.Obj} {D D' : M.Ty ℓ₀ Δ} (e : D = D')
    {E : M.Ty ℓ₁ (M.ext Δ D)} {E' : M.Ty ℓ₁ (M.ext Δ D')} (eE : E = M.subTy (M.reext e) E')
    (f : M.Tm (Level.imax ℓ₀ ℓ₁) Δ) (h : M.tp f = P.Pi D E) (h' : M.tp f = P.Pi D' E') :
    P.unlam D E f h = M.subTm (M.reext e) (P.unlam D' E' f h') := by
  subst e
  rw [M.reext_rfl, M.subTy_id] at eE
  subst eE
  rw [M.reext_rfl, M.subTm_id]

theorem pi_reext (P : M.PiF Level.imax) {ℓ₀ ℓ₁ : Nat} {Δ : C.Obj} {D D' : M.Ty ℓ₀ Δ} (e : D' = D)
    (E : M.Ty ℓ₁ (M.ext Δ D)) : P.Pi D' (M.subTy (M.reext e) E) = P.Pi D E := by
  subst e
  rw [M.reext_rfl, M.subTy_id]

/-- `λ` over equal domains. -/
theorem lam_reext_dom (P : M.PiF Level.imax) {ℓ₀ ℓ₁ : Nat} {Δ : C.Obj} {D D' : M.Ty ℓ₀ Δ} (e : D' = D)
    (b : M.Tm ℓ₁ (M.ext Δ D)) : P.lam D' (M.subTm (M.reext e) b) = P.lam D b := by
  subst e
  rw [M.reext_rfl, M.subTm_id]

theorem subTm_reext_self {ℓ₀ ℓ₁ : Nat} {Δ : C.Obj} {D : M.Ty ℓ₀ Δ} (e : D = D)
    (b : M.Tm ℓ₁ (M.ext Δ D)) : M.subTm (M.reext e) b = b := by
  rw [M.reext_rfl, M.subTm_id]

end Helpers

/-! ## The first projection along a substitution -/

section FstAt

variable {M} {S}

theorem fst_congr_heq {ℓ₀ ℓ₁ : Nat} {Δ : C.Obj} {A A' : M.Ty ℓ₀ Δ} (eA : A = A')
    {B : M.Ty ℓ₁ (M.ext Δ A)} {B' : M.Ty ℓ₁ (M.ext Δ A')} (eB : HEq B B')
    {s s' : M.Tm (max 1 (max ℓ₀ ℓ₁)) Δ} (es : s = s') (h : M.tp s = S.Sig A B)
    (h' : M.tp s' = S.Sig A' B') : S.fst A B s h = S.fst A' B' s' h' := by
  subst eA es
  obtain rfl := eq_of_heq eB
  rfl

/-- A type over a twice-weakened context along a composite is heterogeneously equal to its
iterated substitution. -/
theorem heq_subTy_wk_comp {ℓ₀ ℓ₁ : Nat} {Θ Δ Γ : C.Obj} (τ : C.Hom Θ Δ) (σ : C.Hom Δ Γ)
    (A₀ : M.Ty ℓ₀ Γ) (B₀ : M.Ty ℓ₁ (M.ext Γ A₀)) :
    HEq (M.subTy (M.wk τ (M.subTy σ A₀)) (M.subTy (M.wk σ A₀) B₀))
      (M.subTy (M.wk (C.comp τ σ) A₀) B₀) := by
  rw [M.wk_comp, M.subTy_comp (M.reext _), M.subTy_comp (M.wk τ _) (M.wk σ A₀)]
  exact (M.heq_subTy_reext _ _).symm

/-- The first projection of a term of `Σ A₀ B₀` substituted along `σ`. -/
def fstAt {ℓ₀ ℓ₁ : Nat} {Δ Γ : C.Obj} {A₀ : M.Ty ℓ₀ Γ} {B₀ : M.Ty ℓ₁ (M.ext Γ A₀)}
    (σ : C.Hom Δ Γ) (s : M.Tm (max 1 (max ℓ₀ ℓ₁)) Δ) (hs : M.tp s = M.subTy σ (S.Sig A₀ B₀)) :
    M.Tm ℓ₀ Δ :=
  S.fst (M.subTy σ A₀) (M.subTy (M.wk σ A₀) B₀) s (hs.trans (S.subTy_Sig _ _ _))

theorem tp_fstAt {ℓ₀ ℓ₁ : Nat} {Δ Γ : C.Obj} {A₀ : M.Ty ℓ₀ Γ} {B₀ : M.Ty ℓ₁ (M.ext Γ A₀)}
    (σ : C.Hom Δ Γ) (s : M.Tm (max 1 (max ℓ₀ ℓ₁)) Δ) (hs : M.tp s = M.subTy σ (S.Sig A₀ B₀)) :
    M.tp (fstAt σ s hs) = M.subTy σ A₀ :=
  S.tp_fst _ _ _ _

theorem fstAt_congr {ℓ₀ ℓ₁ : Nat} {Δ Γ : C.Obj} {A₀ : M.Ty ℓ₀ Γ} {B₀ : M.Ty ℓ₁ (M.ext Γ A₀)}
    {σ σ' : C.Hom Δ Γ} {s s' : M.Tm (max 1 (max ℓ₀ ℓ₁)) Δ} (eσ : σ = σ') (es : s = s')
    (hs : M.tp s = M.subTy σ (S.Sig A₀ B₀)) (hs' : M.tp s' = M.subTy σ' (S.Sig A₀ B₀)) :
    fstAt σ s hs = fstAt σ' s' hs' := by
  subst eσ es
  rfl

/-- `fstAt` is natural. -/
theorem subTm_fstAt {ℓ₀ ℓ₁ : Nat} {Θ Δ Γ : C.Obj} {A₀ : M.Ty ℓ₀ Γ} {B₀ : M.Ty ℓ₁ (M.ext Γ A₀)}
    (τ : C.Hom Θ Δ) (σ : C.Hom Δ Γ) (s : M.Tm (max 1 (max ℓ₀ ℓ₁)) Δ)
    (hs : M.tp s = M.subTy σ (S.Sig A₀ B₀))
    (hs' : M.tp (M.subTm τ s) = M.subTy (C.comp τ σ) (S.Sig A₀ B₀)) :
    M.subTm τ (fstAt σ s hs) = fstAt (C.comp τ σ) (M.subTm τ s) hs' := by
  rw [fstAt, S.subTm_fst τ _ _ _ _ (by rw [M.tp_subTm, hs, S.subTy_Sig, S.subTy_Sig])]
  exact fst_congr_heq (M.subTy_comp τ σ A₀).symm (heq_subTy_wk_comp τ σ A₀ B₀) rfl _ _

/-- `β` for `fstAt`. -/
theorem fstAt_pr {ℓ₀ ℓ₁ : Nat} {Δ Γ : C.Obj} {A₀ : M.Ty ℓ₀ Γ} {B₀ : M.Ty ℓ₁ (M.ext Γ A₀)}
    (σ : C.Hom Δ Γ) (a : M.Tm ℓ₀ Δ) (ha : M.tp a = M.subTy σ A₀) (b : M.Tm ℓ₁ Δ)
    (hb : M.tp b = M.subTy (M.sec a ha) (M.subTy (M.wk σ A₀) B₀))
    (hs : M.tp (S.pr _ _ a ha b hb) = M.subTy σ (S.Sig A₀ B₀)) :
    fstAt σ (S.pr _ _ a ha b hb) hs = a :=
  S.fst_pr _ _ _ _ _ _ _

theorem snd_congr_heq {ℓ₀ ℓ₁ : Nat} {Δ : C.Obj} {A A' : M.Ty ℓ₀ Δ} (eA : A = A')
    {B : M.Ty ℓ₁ (M.ext Δ A)} {B' : M.Ty ℓ₁ (M.ext Δ A')} (eB : HEq B B')
    {s s' : M.Tm (max 1 (max ℓ₀ ℓ₁)) Δ} (es : s = s') (h : M.tp s = S.Sig A B)
    (h' : M.tp s' = S.Sig A' B') : S.snd A B s h = S.snd A' B' s' h' := by
  subst eA es
  obtain rfl := eq_of_heq eB
  rfl

/-- The second projection of a term of `Σ A₀ B₀` substituted along `σ`. -/
def sndAt {ℓ₀ ℓ₁ : Nat} {Δ Γ : C.Obj} {A₀ : M.Ty ℓ₀ Γ} {B₀ : M.Ty ℓ₁ (M.ext Γ A₀)}
    (σ : C.Hom Δ Γ) (s : M.Tm (max 1 (max ℓ₀ ℓ₁)) Δ) (hs : M.tp s = M.subTy σ (S.Sig A₀ B₀)) :
    M.Tm ℓ₁ Δ :=
  S.snd (M.subTy σ A₀) (M.subTy (M.wk σ A₀) B₀) s (hs.trans (S.subTy_Sig _ _ _))

theorem sndAt_congr {ℓ₀ ℓ₁ : Nat} {Δ Γ : C.Obj} {A₀ : M.Ty ℓ₀ Γ} {B₀ : M.Ty ℓ₁ (M.ext Γ A₀)}
    {σ σ' : C.Hom Δ Γ} {s s' : M.Tm (max 1 (max ℓ₀ ℓ₁)) Δ} (eσ : σ = σ') (es : s = s')
    (hs : M.tp s = M.subTy σ (S.Sig A₀ B₀)) (hs' : M.tp s' = M.subTy σ' (S.Sig A₀ B₀)) :
    sndAt σ s hs = sndAt σ' s' hs' := by
  subst eσ es
  rfl

/-- `sndAt` is natural. -/
theorem subTm_sndAt {ℓ₀ ℓ₁ : Nat} {Θ Δ Γ : C.Obj} {A₀ : M.Ty ℓ₀ Γ} {B₀ : M.Ty ℓ₁ (M.ext Γ A₀)}
    (τ : C.Hom Θ Δ) (σ : C.Hom Δ Γ) (s : M.Tm (max 1 (max ℓ₀ ℓ₁)) Δ)
    (hs : M.tp s = M.subTy σ (S.Sig A₀ B₀))
    (hs' : M.tp (M.subTm τ s) = M.subTy (C.comp τ σ) (S.Sig A₀ B₀)) :
    M.subTm τ (sndAt σ s hs) = sndAt (C.comp τ σ) (M.subTm τ s) hs' := by
  rw [sndAt, S.subTm_snd τ _ _ _ _ (by rw [M.tp_subTm, hs, S.subTy_Sig, S.subTy_Sig])]
  exact snd_congr_heq (M.subTy_comp τ σ A₀).symm (heq_subTy_wk_comp τ σ A₀ B₀) rfl _ _

/-- `β` for `sndAt`. -/
theorem sndAt_pr {ℓ₀ ℓ₁ : Nat} {Δ Γ : C.Obj} {A₀ : M.Ty ℓ₀ Γ} {B₀ : M.Ty ℓ₁ (M.ext Γ A₀)}
    (σ : C.Hom Δ Γ) (a : M.Tm ℓ₀ Δ) (ha : M.tp a = M.subTy σ A₀) (b : M.Tm ℓ₁ Δ)
    (hb : M.tp b = M.subTy (M.sec a ha) (M.subTy (M.wk σ A₀) B₀))
    (hs : M.tp (S.pr _ _ a ha b hb) = M.subTy σ (S.Sig A₀ B₀)) :
    sndAt σ (S.pr _ _ a ha b hb) hs = b :=
  S.snd_pr _ _ _ _ _ _ _

/-- `fstAt` along a composite is `fstAt` of the substituted data. -/
theorem fstAt_comp {ℓ₀ ℓ₁ : Nat} {Θ Δ Γ : C.Obj} {A₀ : M.Ty ℓ₀ Γ} {B₀ : M.Ty ℓ₁ (M.ext Γ A₀)}
    (τ : C.Hom Θ Δ) (σ : C.Hom Δ Γ) (s : M.Tm (max 1 (max ℓ₀ ℓ₁)) Θ)
    (hs : M.tp s = M.subTy (C.comp τ σ) (S.Sig A₀ B₀))
    (hs' : M.tp s = M.subTy τ (S.Sig (M.subTy σ A₀) (M.subTy (M.wk σ A₀) B₀))) :
    fstAt (A₀ := A₀) (B₀ := B₀) (C.comp τ σ) s hs =
      fstAt (A₀ := M.subTy σ A₀) (B₀ := M.subTy (M.wk σ A₀) B₀) τ s hs' :=
  fst_congr_heq (M.subTy_comp τ σ A₀) (heq_subTy_wk_comp τ σ A₀ B₀).symm rfl _ _

theorem pr_congr {ℓ₀ ℓ₁ : Nat} {Δ : C.Obj} {A₀ : M.Ty ℓ₀ Δ} {B₀ : M.Ty ℓ₁ (M.ext Δ A₀)}
    {a a' : M.Tm ℓ₀ Δ} (ea : a = a') {b b' : M.Tm ℓ₁ Δ} (eb : b = b') (ha : M.tp a = A₀)
    (ha' : M.tp a' = A₀) (hb : M.tp b = M.subTy (M.sec a ha) B₀)
    (hb' : M.tp b' = M.subTy (M.sec a' ha') B₀) :
    S.pr A₀ B₀ a ha b hb = S.pr A₀ B₀ a' ha' b' hb' := by
  subst ea eb
  rfl

end FstAt

/-! ## `β` over equal domains -/

/-- `β` across equal domains: `unlam` of a `λ` over an equal domain is its body carried along
`reext`. -/
theorem unlam_lam_reext {ℓ₀ ℓ₁ : Nat} {Δ : C.Obj} {D D' : M.Ty ℓ₀ Δ} (e : D' = D)
    (b : M.Tm ℓ₁ (M.ext Δ D)) (B' : M.Ty ℓ₁ (M.ext Δ D'))
    (eB : B' = M.subTy (M.reext e) (M.tp b)) (h : M.tp (P.lam D b) = P.Pi D' B') :
    P.unlam D' B' (P.lam D b) h = M.subTm (M.reext e) b := by
  subst e
  rw [M.reext_rfl, M.subTy_id] at eB
  subst eB
  rw [M.reext_rfl, M.subTm_id]
  exact P.unlam_lam _ _ _

theorem unlam_eq_reext {ℓ₀ ℓ₁ : Nat} {Δ : C.Obj} {D D' : M.Ty ℓ₀ Δ} (e : D' = D)
    (f : M.Tm (Level.imax ℓ₀ ℓ₁) Δ) (b : M.Tm ℓ₁ (M.ext Δ D)) (hf : f = P.lam D b)
    (B' : M.Ty ℓ₁ (M.ext Δ D')) (eB : B' = M.subTy (M.reext e) (M.tp b))
    (h : M.tp f = P.Pi D' B') :
    P.unlam D' B' f h = M.subTm (M.reext e) b := by
  subst hf
  exact M.unlam_lam_reext P e b B' eB h

end CwF

end

end Cwf
