/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Cwf.InductiveFamily
import Cwf.ModelHom
import Cwf.Quot
import Cwf.Model
import Cwf.Formers

/-!
# Naturality of the constructor and of the recursor

`InductiveF.SupNatural` and `InductiveF.FoldNatural` state the naturality of the constructor and of the recursor of inductive
families as properties. They hold for every `InductiveF` (`InductiveF.supNatural`, `InductiveF.foldNatural`), since they are
among its fields.
-/

namespace Cwf

universe u v w u' v' w'

namespace CwF

variable {C : Cat.{u, v}} (M : CwF.{u, v, w} C) (P : M.PiF Level.imax)

/-- **Naturality of the constructor of an indexed family** (as `WF.supHom_wk`), a property of an
`InductiveF`: along `σ`, the constructor of the substituted family is the weakened constructor. -/
def InductiveF.SupNatural (W : M.InductiveF P) : Prop :=
  ∀ {ℓI ℓA ℓB : Nat} {Δ Γ : C.Obj} (σ : C.Hom Δ Γ) (I : M.Ty ℓI Γ)
    (A : M.Ty ℓA (M.ext Γ I)) (B : M.Ty ℓB (M.ext (M.ext Γ I) A))
    (src : M.Tm ℓI (M.ext (M.ext (M.ext Γ I) A) B)) (h : M.tp src = M.subTy (M.positionProj I A B) I)
    (h' : M.tp (M.subTm (M.wk (M.wk (M.wk σ I) A) B) src) =
      M.subTy (M.positionProj (M.subTy σ I) (M.subTy (M.wk σ I) A) (M.subTy (M.wk (M.wk σ I) A) B))
        (M.subTy σ I)),
    C.comp (W.supHom (M.subTy σ I) (M.subTy (M.wk σ I) A) (M.subTy (M.wk (M.wk σ I) A) B)
        (M.subTm (M.wk (M.wk (M.wk σ I) A) B) src) h')
      (C.comp (M.reext (W.subTy_W σ I A B src h h').symm) (M.wk (M.wk σ I) (W.W I A B src h))) =
    C.comp (M.reext (congrArg (M.childrenTy P (M.subTy σ I) (M.subTy (M.wk σ I) A)
        (M.subTy (M.wk (M.wk σ I) A) B) (M.subTm (M.wk (M.wk (M.wk σ I) A) B) src) h')
        (W.subTy_W σ I A B src h h')).symm)
      (C.comp (M.wkArg P σ I A B src h h' (W.W I A B src h)) (W.supHom I A B src h))

/-- **Naturality of the recursor of an indexed family** (as `WF.subTm_fold`), a property of an
`InductiveF`. -/
def InductiveF.FoldNatural (W : M.InductiveF P) : Prop :=
  ∀ {ℓI ℓA ℓB k : Nat} {Δ Γ : C.Obj} (σ : C.Hom Δ Γ) (I : M.Ty ℓI Γ)
    (A : M.Ty ℓA (M.ext Γ I)) (B : M.Ty ℓB (M.ext (M.ext Γ I) A))
    (src : M.Tm ℓI (M.ext (M.ext (M.ext Γ I) A) B)) (h : M.tp src = M.subTy (M.positionProj I A B) I)
    (h' : M.tp (M.subTm (M.wk (M.wk (M.wk σ I) A) B) src) =
      M.subTy (M.positionProj (M.subTy σ I) (M.subTy (M.wk σ I) A) (M.subTy (M.wk (M.wk σ I) A) B))
        (M.subTy σ I))
    (X : M.Ty k (M.ext Γ I)) (alg : M.Tm k (M.argCtx P I A B src h X))
    (ha : M.tp alg = M.subTy (C.comp (M.p (M.childrenTy P I A B src h X)) (M.p A)) X)
    (ha' : M.tp (M.subTm (M.wkArg P σ I A B src h h' X) alg) =
      M.subTy (C.comp (M.p (M.childrenTy P (M.subTy σ I) (M.subTy (M.wk σ I) A)
        (M.subTy (M.wk (M.wk σ I) A) B) (M.subTm (M.wk (M.wk (M.wk σ I) A) B) src) h'
        (M.subTy (M.wk σ I) X))) (M.p (M.subTy (M.wk σ I) A))) (M.subTy (M.wk σ I) X)),
    M.subTm (C.comp (M.reext (W.subTy_W σ I A B src h h').symm)
        (M.wk (M.wk σ I) (W.W I A B src h))) (W.fold I A B src h X alg ha) =
      W.fold (M.subTy σ I) (M.subTy (M.wk σ I) A) (M.subTy (M.wk (M.wk σ I) A) B)
        (M.subTm (M.wk (M.wk (M.wk σ I) A) B) src) h' (M.subTy (M.wk σ I) X)
        (M.subTm (M.wkArg P σ I A B src h h' X) alg) ha'

/-- **Every `InductiveF` has a natural constructor** (its field `supHom_wk`). -/
theorem InductiveF.supNatural (W : M.InductiveF P) : W.SupNatural :=
  fun σ I A B src h h' => W.supHom_wk σ I A B src h h'

/-- **Every `InductiveF` has a natural recursor** (its field `subTm_fold`). -/
theorem InductiveF.foldNatural (W : M.InductiveF P) : W.FoldNatural :=
  fun σ I A B src h h' X alg ha ha' => W.subTm_fold σ I A B src h h' X alg ha ha'

end CwF

end Cwf
