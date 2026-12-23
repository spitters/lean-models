/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Accessibility.Projections

/-!
# Currying of `Π` over a `Σ`-type

`Π (p : Σ A B), C p` and `Π (a : A) (b : B a), C ⟨a, b⟩` have the same terms: `sigCurry` and `sigUncurry`. The morphisms
`sigPack` and `sigSplit` between the contexts `Γ.A.B` and `Γ.(Σ A B)` are inverse to each other.
-/

namespace Cwf

open Cat

universe u v w

namespace CwF

variable {C : Cat.{u, v}} (M : CwF.{u, v, w} C)

/-- A section followed by a weakening is a pairing. -/
theorem sec_comp_wk {ℓ : Nat} {Δ Γ : C.Obj} (σ : C.Hom Δ Γ) (A : M.Ty ℓ Γ) (a : M.Tm ℓ Δ)
    (ha : M.tp a = M.subTy σ A) :
    C.comp (M.sec a ha) (M.wk σ A) = M.pair σ a ha := by
  apply M.hom_ext
  · rw [C.assoc, M.wk_p, ← C.assoc, M.sec_p, C.id_comp, M.p_pair]
  · rw [M.subTm_comp, M.wk_q, M.sec_q, M.q_pair]

variable (S : M.SigF) (P : M.PiF Level.imax)

variable {ℓ ℓ' : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ) (B : M.Ty ℓ' (M.ext Γ A))

/-- The projection `Γ.A.B → Γ`. -/
abbrev baseProj : C.Hom (M.ext (M.ext Γ A) B) Γ := C.comp (M.p B) (M.p A)

theorem sec_wk_baseProj (ha : M.tp (M.subTm (M.p B) (M.q A)) = M.subTy (M.baseProj A B) A) :
    C.comp (M.sec (M.subTm (M.p B) (M.q A)) ha) (M.wk (M.baseProj A B) A) = M.p B := by
  rw [M.sec_comp_wk]
  exact M.pair_eta (M.p B)

theorem tp_sigPackFst : M.tp (M.subTm (M.p B) (M.q A)) = M.subTy (M.baseProj A B) A := by
  rw [M.tp_subTm, M.tp_q, M.subTy_comp]

theorem tp_sigPackSnd :
    M.tp (M.q B) = M.subTy (M.sec _ (M.tp_sigPackFst A B)) (M.subTy (M.wk (M.baseProj A B) A) B) := by
  rw [M.tp_q, ← M.subTy_comp, M.sec_wk_baseProj]

/-- The pair of the last two variables, over `Γ.A.B`. -/
def sigPackTm : M.Tm (max 1 (max ℓ ℓ')) (M.ext (M.ext Γ A) B) :=
  S.pr (M.subTy (M.baseProj A B) A) (M.subTy (M.wk (M.baseProj A B) A) B) (M.subTm (M.p B) (M.q A))
    (M.tp_sigPackFst A B) (M.q B) (M.tp_sigPackSnd A B)

theorem tp_sigPackTm : M.tp (M.sigPackTm S A B) = M.subTy (M.baseProj A B) (S.Sig A B) := by
  rw [sigPackTm, S.tp_pr, S.subTy_Sig]

/-- **`Γ.A.B → Γ.(Σ A B)`**: the pairing of the last two variables. -/
def sigPack : C.Hom (M.ext (M.ext Γ A) B) (M.ext Γ (S.Sig A B)) :=
  M.pair (M.baseProj A B) (M.sigPackTm S A B) (M.tp_sigPackTm S A B)

/-- The first projection of the last variable of `Γ.(Σ A B)`. -/
def sigFstTm : M.Tm ℓ (M.ext Γ (S.Sig A B)) :=
  fstAt (S := S) (A₀ := A) (B₀ := B) (M.p (S.Sig A B)) (M.q _) (M.tp_q _)

/-- The second projection of the last variable of `Γ.(Σ A B)`. -/
def sigSndTm : M.Tm ℓ' (M.ext Γ (S.Sig A B)) :=
  sndAt (S := S) (A₀ := A) (B₀ := B) (M.p (S.Sig A B)) (M.q _) (M.tp_q _)

theorem tp_sigFstTm : M.tp (M.sigFstTm S A B) = M.subTy (M.p (S.Sig A B)) A :=
  tp_fstAt _ _ _

/-- `Γ.(Σ A B) → Γ.A`: the first projection. -/
def sigSplit₁ : C.Hom (M.ext Γ (S.Sig A B)) (M.ext Γ A) :=
  M.pair (M.p (S.Sig A B)) (M.sigFstTm S A B) (M.tp_sigFstTm S A B)

theorem tp_sigSndTm : M.tp (M.sigSndTm S A B) = M.subTy (M.sigSplit₁ S A B) B := by
  rw [sigSndTm, sndAt, S.tp_snd, ← M.subTy_comp, M.sec_comp_wk]
  rfl

/-- **`Γ.(Σ A B) → Γ.A.B`**: the two projections of the last variable. -/
def sigSplit : C.Hom (M.ext Γ (S.Sig A B)) (M.ext (M.ext Γ A) B) :=
  M.pair (M.sigSplit₁ S A B) (M.sigSndTm S A B) (M.tp_sigSndTm S A B)

theorem sigSplit_p : C.comp (M.sigSplit S A B) (M.p B) = M.sigSplit₁ S A B :=
  M.p_pair _ _ _

theorem sigPack_p : C.comp (M.sigPack S A B) (M.p (S.Sig A B)) = M.baseProj A B :=
  M.p_pair _ _ _

theorem sigSplit_baseProj : C.comp (M.sigSplit S A B) (M.baseProj A B) = M.p (S.Sig A B) := by
  rw [baseProj, ← C.assoc, M.sigSplit_p, sigSplit₁, M.p_pair]

theorem subTm_sigPack_q : M.subTm (M.sigPack S A B) (M.q (S.Sig A B)) = M.sigPackTm S A B :=
  M.q_pair _ _ _

/-- The first projection of the last variable, after splitting and packing. -/
theorem fstAt_sigSplit_pack (h : M.tp (M.subTm (M.sigSplit S A B) (M.sigPackTm S A B)) =
      M.subTy (M.p (S.Sig A B)) (S.Sig A B)) :
    fstAt (S := S) (A₀ := A) (B₀ := B) (M.p (S.Sig A B))
      (M.subTm (M.sigSplit S A B) (M.sigPackTm S A B)) h = M.sigFstTm S A B := by
  have e := subTm_fstAt (S := S) (A₀ := A) (B₀ := B) (M.sigSplit S A B) (M.baseProj A B)
    (M.sigPackTm S A B) (M.tp_sigPackTm S A B)
    (by rw [M.tp_subTm, M.tp_sigPackTm, baseProj, M.subTy_comp, M.subTy_comp, M.subTy_comp])
  have e1 : fstAt (S := S) (A₀ := A) (B₀ := B) (M.baseProj A B) (M.sigPackTm S A B)
      (M.tp_sigPackTm S A B) = M.subTm (M.p B) (M.q A) := fstAt_pr _ _ _ _ _ _
  rw [e1, ← M.subTm_comp, M.sigSplit_p, sigSplit₁, M.q_pair] at e
  rw [e]
  exact fstAt_congr (M.sigSplit_baseProj S A B).symm rfl _ _

/-- The second projection of the last variable, after splitting and packing. -/
theorem sndAt_sigSplit_pack (h : M.tp (M.subTm (M.sigSplit S A B) (M.sigPackTm S A B)) =
      M.subTy (M.p (S.Sig A B)) (S.Sig A B)) :
    sndAt (S := S) (A₀ := A) (B₀ := B) (M.p (S.Sig A B))
      (M.subTm (M.sigSplit S A B) (M.sigPackTm S A B)) h = M.sigSndTm S A B := by
  have e := subTm_sndAt (S := S) (A₀ := A) (B₀ := B) (M.sigSplit S A B) (M.baseProj A B)
    (M.sigPackTm S A B) (M.tp_sigPackTm S A B)
    (by rw [M.tp_subTm, M.tp_sigPackTm, baseProj, M.subTy_comp, M.subTy_comp, M.subTy_comp])
  have e1 : sndAt (S := S) (A₀ := A) (B₀ := B) (M.baseProj A B) (M.sigPackTm S A B)
      (M.tp_sigPackTm S A B) = M.q B := sndAt_pr _ _ _ _ _ _
  rw [e1, show M.subTm (M.sigSplit S A B) (M.q B) = M.sigSndTm S A B from M.q_pair _ _ _] at e
  rw [e]
  exact sndAt_congr (M.sigSplit_baseProj S A B).symm rfl _ _

/-- **`sigSplit ; sigPack = id`** (`η` of `Σ`). -/
theorem sigSplit_sigPack :
    C.comp (M.sigSplit S A B) (M.sigPack S A B) = C.id (M.ext Γ (S.Sig A B)) := by
  apply M.hom_ext
  · rw [C.assoc, M.sigPack_p, M.sigSplit_baseProj, C.id_comp]
  · rw [M.subTm_comp, M.subTm_sigPack_q, M.subTm_id]
    have h : M.tp (M.subTm (M.sigSplit S A B) (M.sigPackTm S A B)) =
        M.subTy (M.p (S.Sig A B)) (S.Sig A B) := by
      rw [M.tp_subTm, M.tp_sigPackTm, ← M.subTy_comp, M.sigSplit_baseProj]
    have h' := h.trans (S.subTy_Sig _ _ _)
    have hq := (M.tp_q (S.Sig A B)).trans (S.subTy_Sig _ _ _)
    rw [← S.pr_fst_snd _ _ _ h', ← S.pr_fst_snd _ _ (M.q (S.Sig A B)) hq]
    exact pr_congr (M.fstAt_sigSplit_pack S A B h) (M.sndAt_sigSplit_pack S A B h) _ _ _ _

/-! ## Currying -/

variable {k : Nat} (Cc : M.Ty k (M.ext Γ (S.Sig A B)))

/-- The codomain of the curried function: `C ⟨a, b⟩` over `Γ.A.B`. -/
abbrev curryCod : M.Ty k (M.ext (M.ext Γ A) B) := M.subTy (M.sigPack S A B) Cc

/-- **Currying**: from `Π (p : Σ A B), C p` to `Π (a : A), Π (b : B a), C ⟨a, b⟩`. -/
def sigCurry (f : M.Tm (Level.imax (max 1 (max ℓ ℓ')) k) Γ) (hf : M.tp f = P.Pi (S.Sig A B) Cc) :
    M.Tm (Level.imax ℓ (Level.imax ℓ' k)) Γ :=
  P.lam A (P.lam B (M.subTm (M.sigPack S A B) (P.unlam _ _ f hf)))

theorem tp_sigCurry (f : M.Tm (Level.imax (max 1 (max ℓ ℓ')) k) Γ)
    (hf : M.tp f = P.Pi (S.Sig A B) Cc) :
    M.tp (M.sigCurry S P A B Cc f hf) = P.Pi A (P.Pi B (M.curryCod S A B Cc)) := by
  rw [sigCurry, P.tp_lam, P.tp_lam, M.tp_subTm, P.tp_unlam]

/-- The body of a curried function over `Γ.A.B`. -/
def uncurryBody (g : M.Tm (Level.imax ℓ (Level.imax ℓ' k)) Γ)
    (hg : M.tp g = P.Pi A (P.Pi B (M.curryCod S A B Cc))) :
    M.Tm k (M.ext (M.ext Γ A) B) :=
  P.unlam B _ (P.unlam A _ g hg) (P.tp_unlam _ _ _ _)

theorem tp_uncurryBody (g : M.Tm (Level.imax ℓ (Level.imax ℓ' k)) Γ)
    (hg : M.tp g = P.Pi A (P.Pi B (M.curryCod S A B Cc))) :
    M.tp (M.uncurryBody S P A B Cc g hg) = M.curryCod S A B Cc :=
  P.tp_unlam _ _ _ _

/-- **Uncurrying**: from `Π (a : A), Π (b : B a), C ⟨a, b⟩` to `Π (p : Σ A B), C p`. -/
def sigUncurry (g : M.Tm (Level.imax ℓ (Level.imax ℓ' k)) Γ)
    (hg : M.tp g = P.Pi A (P.Pi B (M.curryCod S A B Cc))) :
    M.Tm (Level.imax (max 1 (max ℓ ℓ')) k) Γ :=
  P.lam (S.Sig A B) (M.subTm (M.sigSplit S A B) (M.uncurryBody S P A B Cc g hg))

theorem tp_subTm_sigSplit_body (g : M.Tm (Level.imax ℓ (Level.imax ℓ' k)) Γ)
    (hg : M.tp g = P.Pi A (P.Pi B (M.curryCod S A B Cc))) :
    M.tp (M.subTm (M.sigSplit S A B) (M.uncurryBody S P A B Cc g hg)) = Cc := by
  rw [M.tp_subTm, M.tp_uncurryBody, curryCod, ← M.subTy_comp, M.sigSplit_sigPack, M.subTy_id]

theorem tp_sigUncurry (g : M.Tm (Level.imax ℓ (Level.imax ℓ' k)) Γ)
    (hg : M.tp g = P.Pi A (P.Pi B (M.curryCod S A B Cc))) :
    M.tp (M.sigUncurry S P A B Cc g hg) = P.Pi (S.Sig A B) Cc := by
  rw [sigUncurry, P.tp_lam, M.tp_subTm_sigSplit_body]

end CwF

end Cwf
