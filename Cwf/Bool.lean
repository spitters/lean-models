/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Cwf.Basic

/-!
# The former `BoolF`, a type of two elements with large elimination

`CwF.BoolF` is the type `Bool` (level `1`) of a natural model, stable under substitution, with
`true`, `false`, and the elimination into a family over `Bool` of every level with its two `β`
laws and its `η` law (`elim_unique`), from which naturality follows (`BoolF.subTm_elim`).
Instances: `SetCwF.boolF` (`Cwf/Instances/Set.lean`), `GpdCwF.boolF`
(`Cwf/Instances/GroupoidFormers.lean`) and `ContF.boolF` (`Cwf/Instances/Cont.lean`).

Counterpart: the booleans of a category with families with their dependent elimination
(Hofmann, *Syntax and semantics of dependent types*, §3; Dybjer, *Internal type theory*).
-/

namespace Cwf

universe u v w

open Cat

namespace CwF

variable {C : Cat.{u, v}} (M : CwF.{u, v, w} C)

/-- **A type of two elements** with its dependent elimination into types of every level, natural
in the context, with the two `β` laws and the `η` law. -/
structure BoolF where
  /-- `Bool`, at level `1`. -/
  B : (Γ : C.Obj) → M.Ty 1 Γ
  subTy_B : ∀ {Δ Γ : C.Obj} (σ : C.Hom Δ Γ), M.subTy σ (B Γ) = B Δ
  /-- `true`. -/
  tt : (Γ : C.Obj) → M.Tm 1 Γ
  tp_tt : ∀ (Γ : C.Obj), M.tp (tt Γ) = B Γ
  subTm_tt : ∀ {Δ Γ : C.Obj} (σ : C.Hom Δ Γ), M.subTm σ (tt Γ) = tt Δ
  /-- `false`. -/
  ff : (Γ : C.Obj) → M.Tm 1 Γ
  tp_ff : ∀ (Γ : C.Obj), M.tp (ff Γ) = B Γ
  subTm_ff : ∀ {Δ Γ : C.Obj} (σ : C.Hom Δ Γ), M.subTm σ (ff Γ) = ff Δ
  /-- `Bool.rec` into a family of any level. -/
  elim : {k : Nat} → {Γ : C.Obj} → (P : M.Ty k (M.ext Γ (B Γ))) → (t f : M.Tm k Γ) →
    M.tp t = M.subTy (M.sec (tt Γ) (tp_tt Γ)) P → M.tp f = M.subTy (M.sec (ff Γ) (tp_ff Γ)) P →
    M.Tm k (M.ext Γ (B Γ))
  tp_elim : ∀ {k : Nat} {Γ : C.Obj} (P : M.Ty k (M.ext Γ (B Γ))) (t f : M.Tm k Γ)
    (ht : M.tp t = M.subTy (M.sec (tt Γ) (tp_tt Γ)) P)
    (hf : M.tp f = M.subTy (M.sec (ff Γ) (tp_ff Γ)) P), M.tp (elim P t f ht hf) = P
  /-- `β` at `true`. -/
  elim_tt : ∀ {k : Nat} {Γ : C.Obj} (P : M.Ty k (M.ext Γ (B Γ))) (t f : M.Tm k Γ)
    (ht : M.tp t = M.subTy (M.sec (tt Γ) (tp_tt Γ)) P)
    (hf : M.tp f = M.subTy (M.sec (ff Γ) (tp_ff Γ)) P),
    M.subTm (M.sec (tt Γ) (tp_tt Γ)) (elim P t f ht hf) = t
  /-- `β` at `false`. -/
  elim_ff : ∀ {k : Nat} {Γ : C.Obj} (P : M.Ty k (M.ext Γ (B Γ))) (t f : M.Tm k Γ)
    (ht : M.tp t = M.subTy (M.sec (tt Γ) (tp_tt Γ)) P)
    (hf : M.tp f = M.subTy (M.sec (ff Γ) (tp_ff Γ)) P),
    M.subTm (M.sec (ff Γ) (tp_ff Γ)) (elim P t f ht hf) = f
  /-- `η`: a term over `Bool` is determined by its values at `true` and `false`. -/
  elim_unique : ∀ {k : Nat} {Γ : C.Obj} (P : M.Ty k (M.ext Γ (B Γ))) (s : M.Tm k (M.ext Γ (B Γ))),
    M.tp s = P → ∀ (ht : M.tp (M.subTm (M.sec (tt Γ) (tp_tt Γ)) s) = M.subTy (M.sec (tt Γ) (tp_tt Γ)) P)
    (hf : M.tp (M.subTm (M.sec (ff Γ) (tp_ff Γ)) s) = M.subTy (M.sec (ff Γ) (tp_ff Γ)) P),
    s = elim P _ _ ht hf

namespace BoolF

variable {M} (Bo : M.BoolF)

/-- `σ` extended by `Bool`. -/
abbrev wkB {Δ Γ : C.Obj} (σ : C.Hom Δ Γ) : C.Hom (M.ext Δ (Bo.B Δ)) (M.ext Γ (Bo.B Γ)) :=
  C.comp (M.reext (Bo.subTy_B σ).symm) (M.wk σ (Bo.B Γ))

theorem wkB_p {Δ Γ : C.Obj} (σ : C.Hom Δ Γ) :
    C.comp (Bo.wkB σ) (M.p (Bo.B Γ)) = C.comp (M.p (Bo.B Δ)) σ := by
  rw [wkB, C.assoc, M.wk_p, ← C.assoc, M.reext_p]

theorem wkB_q {Δ Γ : C.Obj} (σ : C.Hom Δ Γ) :
    M.subTm (Bo.wkB σ) (M.q (Bo.B Γ)) = M.q (Bo.B Δ) := by
  rw [wkB, M.subTm_comp, M.wk_q, M.reext_q]

theorem sec_tt_wkB {Δ Γ : C.Obj} (σ : C.Hom Δ Γ) :
    C.comp (M.sec (Bo.tt Δ) (Bo.tp_tt Δ)) (Bo.wkB σ) = C.comp σ (M.sec (Bo.tt Γ) (Bo.tp_tt Γ)) := by
  apply M.hom_ext
  · rw [C.assoc, Bo.wkB_p, ← C.assoc, M.sec_p, C.id_comp, C.assoc, M.sec_p, C.comp_id]
  · rw [M.subTm_comp, Bo.wkB_q, M.sec_q, M.subTm_comp, M.sec_q, Bo.subTm_tt]

theorem sec_ff_wkB {Δ Γ : C.Obj} (σ : C.Hom Δ Γ) :
    C.comp (M.sec (Bo.ff Δ) (Bo.tp_ff Δ)) (Bo.wkB σ) = C.comp σ (M.sec (Bo.ff Γ) (Bo.tp_ff Γ)) := by
  apply M.hom_ext
  · rw [C.assoc, Bo.wkB_p, ← C.assoc, M.sec_p, C.id_comp, C.assoc, M.sec_p, C.comp_id]
  · rw [M.subTm_comp, Bo.wkB_q, M.sec_q, M.subTm_comp, M.sec_q, Bo.subTm_ff]

/-- `elim` at equal cases. -/
theorem elim_congr {k : Nat} {Γ : C.Obj} (P : M.Ty k (M.ext Γ (Bo.B Γ))) {t t' f f' : M.Tm k Γ}
    (et : t = t') (ef : f = f')
    (ht : M.tp t = M.subTy (M.sec (Bo.tt Γ) (Bo.tp_tt Γ)) P)
    (hf : M.tp f = M.subTy (M.sec (Bo.ff Γ) (Bo.tp_ff Γ)) P)
    (ht' : M.tp t' = M.subTy (M.sec (Bo.tt Γ) (Bo.tp_tt Γ)) P)
    (hf' : M.tp f' = M.subTy (M.sec (Bo.ff Γ) (Bo.tp_ff Γ)) P) :
    Bo.elim P t f ht hf = Bo.elim P t' f' ht' hf' := by
  subst et ef
  rfl

/-- `elim` at equal families and cases. -/
theorem elim_congr' {k : Nat} {Γ : C.Obj} {P P' : M.Ty k (M.ext Γ (Bo.B Γ))} {t t' f f' : M.Tm k Γ}
    (eP : P = P') (et : t = t') (ef : f = f')
    (ht : M.tp t = M.subTy (M.sec (Bo.tt Γ) (Bo.tp_tt Γ)) P)
    (hf : M.tp f = M.subTy (M.sec (Bo.ff Γ) (Bo.tp_ff Γ)) P)
    (ht' : M.tp t' = M.subTy (M.sec (Bo.tt Γ) (Bo.tp_tt Γ)) P')
    (hf' : M.tp f' = M.subTy (M.sec (Bo.ff Γ) (Bo.tp_ff Γ)) P') :
    Bo.elim P t f ht hf = Bo.elim P' t' f' ht' hf' := by
  subst eP et ef
  rfl

/-- **The elimination is natural** (from its `η` law). Counterpart: stability of the
eliminator under substitution (Hofmann, §3). -/
theorem subTm_elim {k : Nat} {Δ Γ : C.Obj} (σ : C.Hom Δ Γ) (P : M.Ty k (M.ext Γ (Bo.B Γ)))
    (t f : M.Tm k Γ) (ht : M.tp t = M.subTy (M.sec (Bo.tt Γ) (Bo.tp_tt Γ)) P)
    (hf : M.tp f = M.subTy (M.sec (Bo.ff Γ) (Bo.tp_ff Γ)) P)
    (ht' : M.tp (M.subTm σ t) = M.subTy (M.sec (Bo.tt Δ) (Bo.tp_tt Δ)) (M.subTy (Bo.wkB σ) P))
    (hf' : M.tp (M.subTm σ f) = M.subTy (M.sec (Bo.ff Δ) (Bo.tp_ff Δ)) (M.subTy (Bo.wkB σ) P)) :
    M.subTm (Bo.wkB σ) (Bo.elim P t f ht hf) =
      Bo.elim (M.subTy (Bo.wkB σ) P) (M.subTm σ t) (M.subTm σ f) ht' hf' := by
  have et : M.subTm (M.sec (Bo.tt Δ) (Bo.tp_tt Δ)) (M.subTm (Bo.wkB σ) (Bo.elim P t f ht hf)) =
      M.subTm σ t := by
    rw [← M.subTm_comp, Bo.sec_tt_wkB, M.subTm_comp, Bo.elim_tt]
  have ef : M.subTm (M.sec (Bo.ff Δ) (Bo.tp_ff Δ)) (M.subTm (Bo.wkB σ) (Bo.elim P t f ht hf)) =
      M.subTm σ f := by
    rw [← M.subTm_comp, Bo.sec_ff_wkB, M.subTm_comp, Bo.elim_ff]
  refine (Bo.elim_unique _ _ (by rw [M.tp_subTm, Bo.tp_elim]) (by rw [et]; exact ht')
    (by rw [ef]; exact hf')).trans ?_
  exact Bo.elim_congr _ et ef _ _ _ _

end BoolF

end CwF

end Cwf
