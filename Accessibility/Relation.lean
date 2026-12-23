/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Cwf.Model
import Cwf.Basic
import Cwf.Quot
import Cwf.Bool
import Cwf.TyIso
import Cwf.Formers

/-!
# The relation given by a term of `A → A → Prop`

`relationOf A φ` is the proposition over `Γ.A.A` that a term `φ` of `A → A → Prop` gives by application to the last two
variables.
-/

namespace Cwf

open Cat

universe u v w

namespace Model

variable {C : Cat.{u, v}} (M : Model.{u, v, w} C)

theorem tp_unlam_rel {k k' : Nat} {Γ : C.Obj} (A : M.toCwF.Ty k Γ)
    (X : M.toCwF.Ty k' (M.toCwF.ext Γ A))
    (φ : M.toCwF.Tm (Level.imax k (Level.imax k' 1)) Γ)
    (hφ : M.toCwF.tp φ =
      M.pi.Pi A (M.pi.Pi X (M.univ.U 0 (M.toCwF.ext (M.toCwF.ext Γ A) X)))) :
    M.toCwF.tp (M.pi.unlam A _ φ hφ) =
      M.pi.Pi X (M.univ.U 0 (M.toCwF.ext (M.toCwF.ext Γ A) X)) :=
  M.pi.tp_unlam _ _ _ _

/-- The proposition over `ext (ext Γ A) X` read off a term `φ` of `Π (x : A), Π (y : X), Ω`: its
body in the two variables, decoded. -/
def relationOfTerm {k k' : Nat} {Γ : C.Obj} (A : M.toCwF.Ty k Γ) (X : M.toCwF.Ty k' (M.toCwF.ext Γ A))
    (φ : M.toCwF.Tm (Level.imax k (Level.imax k' 1)) Γ)
    (hφ : M.toCwF.tp φ =
      M.pi.Pi A (M.pi.Pi X (M.univ.U 0 (M.toCwF.ext (M.toCwF.ext Γ A) X)))) :
    M.toCwF.Ty 0 (M.toCwF.ext (M.toCwF.ext Γ A) X) :=
  M.univ.el (M.pi.unlam X _ (M.pi.unlam A _ φ hφ) (M.tp_unlam_rel A X φ hφ))
    (M.pi.tp_unlam _ _ _ _)

/-- The relation on `A` read off a term of `A → A → Prop` (the second variable has the type
`wkSelf A`). -/
abbrev relationOf {k : Nat} {Γ : C.Obj} (A : M.toCwF.Ty k Γ)
    (φ : M.toCwF.Tm (Level.imax k (Level.imax k 1)) Γ)
    (hφ : M.toCwF.tp φ = M.pi.Pi A (M.pi.Pi (M.toCwF.wkSelf A) (M.univ.U 0 (M.toCwF.ext2 Γ A)))) :
    M.toCwF.Ty 0 (M.toCwF.ext2 Γ A) :=
  M.relationOfTerm A (M.toCwF.wkSelf A) φ hφ

end Model

end Cwf
