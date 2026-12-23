/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import FilterQuotient.QuotientMapModel
import Cwf.Quot

/-!
# Comparison maps on partial values

The comparison `reext` of the extensions of a context by two equal types, and the weakening of a morphism, on partial values
(`reextPart`, `wkMPart`) and on germs (`germReext`, `germWkM`), with their values on total partial values. The operations of
the natural model and of `Π` on total partial values are those of the factor (`subTyPart_pure_rfl`, `PiPart_pure_rfl`, …).
-/

namespace Cwf

universe uI u v w

namespace CwF

open Cat

variable {C : Cat.{u, v}} {N : CwF.{u, v, w} C} {P : N.PiF Level.imax}

/-! ## Operations on total partial values -/

theorem subTyPart_pure_rfl {ℓ : Nat} {d g : C.Obj} (σ : C.Hom d g) (A : N.Ty ℓ g) :
    N.subTyPart ℓ (PartialValue.pure (⟨d, g, σ⟩ : C.Arrow)) (PartialValue.pure (⟨g, A⟩ : N.TypeInContext ℓ)) =
      PartialValue.pure (⟨d, N.subTy σ A⟩ : N.TypeInContext ℓ) :=
  subPart_pure (⟨d, g, σ⟩ : C.Arrow) ⟨g, A⟩ rfl

theorem subTmPart_pure_rfl {ℓ : Nat} {d g : C.Obj} (σ : C.Hom d g) (t : N.Tm ℓ g) :
    N.subTmPart ℓ (PartialValue.pure (⟨d, g, σ⟩ : C.Arrow)) (PartialValue.pure (⟨g, t⟩ : N.TermInContext ℓ)) =
      PartialValue.pure (⟨d, N.subTm σ t⟩ : N.TermInContext ℓ) :=
  subPart_pure (⟨d, g, σ⟩ : C.Arrow) ⟨g, t⟩ rfl

theorem pairPart_pure_rfl {ℓ : Nat} {Δ Γ : C.Obj} (σ : C.Hom Δ Γ) (t : N.Tm ℓ Δ) (A : N.Ty ℓ Γ)
    (h : N.tp t = N.subTy σ A) :
    N.pairPart (PartialValue.pure (⟨Δ, Γ, σ⟩ : C.Arrow)) (PartialValue.pure (⟨Δ, t⟩ : N.TermInContext ℓ))
        (PartialValue.pure (⟨Γ, A⟩ : N.TypeInContext ℓ)) =
      PartialValue.pure (⟨Δ, N.ext Γ A, N.pair σ t h⟩ : C.Arrow) :=
  pairPart_pure (⟨Δ, Γ, σ⟩ : C.Arrow) ⟨Δ, t⟩ ⟨Γ, A⟩ rfl rfl (congrArg (Sigma.mk Δ) h)

theorem PiPart_pure_rfl {ℓ ℓ' : Nat} {Γ : C.Obj} (A : N.Ty ℓ Γ) (B : N.Ty ℓ' (N.ext Γ A)) :
    PiPart P (PartialValue.pure (⟨Γ, A⟩ : N.TypeInContext ℓ)) (PartialValue.pure (⟨N.ext Γ A, B⟩ : N.TypeInContext ℓ')) =
      PartialValue.pure (⟨Γ, P.Pi A B⟩ : N.TypeInContext (Level.imax ℓ ℓ')) :=
  (PartialValue.bind₂_pure _ _ _).trans (PartialValue.mk_of rfl _)

theorem lamPart_pure_rfl {ℓ ℓ' : Nat} {Γ : C.Obj} (A : N.Ty ℓ Γ) (b : N.Tm ℓ' (N.ext Γ A)) :
    lamPart P (PartialValue.pure (⟨Γ, A⟩ : N.TypeInContext ℓ)) (PartialValue.pure (⟨N.ext Γ A, b⟩ : N.TermInContext ℓ')) =
      PartialValue.pure (⟨Γ, P.lam A b⟩ : N.TermInContext (Level.imax ℓ ℓ')) :=
  (PartialValue.bind₂_pure _ _ _).trans (PartialValue.mk_of rfl _)

theorem unlamPart_pure_rfl {ℓ ℓ' : Nat} {Γ : C.Obj} (A : N.Ty ℓ Γ) (B : N.Ty ℓ' (N.ext Γ A))
    (f : N.Tm (Level.imax ℓ ℓ') Γ) (h : N.tp f = P.Pi A B) :
    unlamPart P (PartialValue.pure (⟨Γ, A⟩ : N.TypeInContext ℓ)) (PartialValue.pure (⟨N.ext Γ A, B⟩ : N.TypeInContext ℓ'))
        (PartialValue.pure (⟨Γ, f⟩ : N.TermInContext (Level.imax ℓ ℓ'))) =
      PartialValue.pure (⟨N.ext Γ A, P.unlam A B f h⟩ : N.TermInContext ℓ') :=
  PartialValue.ext ⟨fun _ => trivial, fun _ => ⟨trivial, trivial, trivial, rfl, rfl, congrArg (Sigma.mk Γ) h⟩⟩
    fun _ _ => rfl

/-! ## Weakening and comparison -/

/-- Weakening, on partial values (the pairing that defines `CwF.wk`). -/
def wkMPart {ℓ : Nat} (u : PartialValue C.Arrow) (a : PartialValue (N.TypeInContext ℓ)) : PartialValue C.Arrow :=
  N.pairPart (compPart (PartialValue.map N.pTotal (N.subTyPart ℓ u a)) u)
    (PartialValue.map N.qTotal (N.subTyPart ℓ u a)) a

theorem wkMPart_pure {ℓ : Nat} {Δ Γ : C.Obj} (σ : C.Hom Δ Γ) (A : N.Ty ℓ Γ) :
    wkMPart (PartialValue.pure (⟨Δ, Γ, σ⟩ : C.Arrow)) (PartialValue.pure (⟨Γ, A⟩ : N.TypeInContext ℓ)) =
      PartialValue.pure (⟨N.ext Δ (N.subTy σ A), N.ext Γ A, N.wk σ A⟩ : C.Arrow) := by
  unfold wkMPart
  rw [subTyPart_pure_rfl]
  simp only [PartialValue.map_pure, pTotal, qTotal]
  rw [compPart_pure_rfl]
  exact pairPart_pure_rfl _ _ _ (N.tp_q_sub σ A)

/-- The morphism between the extensions by two types, on partial values (the pairing that
defines `CwF.reext`). -/
def reextPart {ℓ : Nat} (x y : PartialValue (N.TypeInContext ℓ)) : PartialValue C.Arrow :=
  N.pairPart (PartialValue.map N.pTotal x) (PartialValue.map N.qTotal x) y

theorem tp_q_eq {ℓ : Nat} {Γ : C.Obj} {X Y : N.Ty ℓ Γ} (e : X = Y) :
    N.tp (N.q X) = N.subTy (N.p X) Y := by
  rw [N.tp_q, e]

theorem reextPart_pure {ℓ : Nat} {Γ : C.Obj} {X Y : N.Ty ℓ Γ} (e : X = Y) :
    reextPart (PartialValue.pure (⟨Γ, X⟩ : N.TypeInContext ℓ)) (PartialValue.pure ⟨Γ, Y⟩) =
      PartialValue.pure (⟨N.ext Γ X, N.ext Γ Y, N.reext e⟩ : C.Arrow) := by
  unfold reextPart
  simp only [PartialValue.map_pure, pTotal, qTotal]
  exact pairPart_pure_rfl _ _ _ (tp_q_eq e)

end CwF

/-! ## Germs -/

namespace SetFilter

open Cat CwF

variable {I : Type uI} {C : I → Cat.{u, v}} {F : SetFilter I} {N : ∀ i, CwF.{u, v, w} (C i)}

/-- A defined partial value is the total one with its value. -/
theorem pure_of_dom {β : Type w} {x : PartialValue β} (h : x.dom) : x = PartialValue.pure (x.val h) :=
  PartialValue.mk_of h _

/-- The germ of weakenings (the pairing that defines `CwF.wk`). -/
def germWkM {ℓ : Nat} (f : GermHom C F) (A : GermTy N F ℓ) : GermHom C F :=
  germPair N (germComp (germP N (germSubTy N f A)) f) (germQ N (germSubTy N f A)) A

/-- The germ of the morphisms between the extensions by two types (`CwF.reext`). -/
def germReext {ℓ : Nat} (X Y : GermTy N F ℓ) : GermHom C F := germPair N (germP N X) (germQ N X) Y

end SetFilter

end Cwf
