/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import FilterQuotient.Model
import Cwf.ModelHom

/-!
# The quotient map to the filter quotient

`quotientMap N F : (familyCwF N).Hom (filterCwF N F)` sends a family of contexts, types, terms or
morphisms to the germ of the family of its total partial values (`PartialValue.pure`). It is a
morphism of natural models whose comparison maps are identities. The underlying functor is the
quotient functor from the product of the categories to the filter quotient (Johnstone, *Sketches of an
Elephant*, A2.1).
-/

namespace Cwf

open Cat SetFilter

universe uI u v w

namespace CwF

variable {C₀ : Cat.{u, v}} {N₀ : CwF.{u, v, w} C₀}

/-! ## Total partial values at one index -/

theorem compPart_pure (f g : C₀.Arrow) (e : f.2.1 = g.1) :
    compPart (PartialValue.pure f) (PartialValue.pure g) = PartialValue.pure (compVal f g e) :=
  (PartialValue.bind₂_pure _ _ _).trans (PartialValue.mk_of e _)

theorem compPart_pure_rfl {a b c : C₀.Obj} (f : C₀.Hom a b) (g : C₀.Hom b c) :
    compPart (PartialValue.pure (⟨a, b, f⟩ : C₀.Arrow)) (PartialValue.pure ⟨b, c, g⟩) = PartialValue.pure ⟨a, c, C₀.comp f g⟩ :=
  compPart_pure ⟨a, b, f⟩ ⟨b, c, g⟩ rfl

theorem subPart_pure {P : C₀.Obj → Type w} {sub : ∀ {Δ Γ : C₀.Obj}, C₀.Hom Δ Γ → P Γ → P Δ}
    (f : C₀.Arrow) (a : Σ Γ, P Γ) (e : f.2.1 = a.1) :
    subPart P sub (PartialValue.pure f) (PartialValue.pure a) = PartialValue.pure (subVal P sub f a e) :=
  (PartialValue.bind₂_pure _ _ _).trans (PartialValue.mk_of e _)

theorem pairVal_pTotal_qTotal {ℓ : Nat} : ∀ (A : N₀.TypeInContext ℓ) (e1 : (N₀.qTotal A).1 = (N₀.pTotal A).1)
    (e2 : (N₀.pTotal A).2.1 = A.1)
    (h : N₀.tpTotal (N₀.qTotal A) = subVal (N₀.Ty ℓ) (fun σ A => N₀.subTy σ A) (N₀.pTotal A) A e2),
    N₀.pairVal (N₀.pTotal A) (N₀.qTotal A) A e1 e2 h = idTotal (N₀.extTotal A)
  | ⟨Γ, A⟩, e1, e2, _ => by
    cases e1
    cases e2
    exact congrArg (fun φ => (⟨N₀.ext Γ A, N₀.ext Γ A, φ⟩ : C₀.Arrow)) (N₀.pair_p_q A)

theorem pairPart_pure_pq {ℓ : Nat} : ∀ A : N₀.TypeInContext ℓ,
    N₀.pairPart (PartialValue.pure (N₀.pTotal A)) (PartialValue.pure (N₀.qTotal A)) (PartialValue.pure A) = PartialValue.pure (idTotal (N₀.extTotal A))
  | ⟨_, A⟩ => (PartialValue.bind₃_pure _ _ _ _).trans ((PartialValue.mk_of
      (⟨rfl, rfl, congrArg (Sigma.mk _) (N₀.tp_q A)⟩ : N₀.pairDom _ _ _) _).trans
      (congrArg PartialValue.pure (pairVal_pTotal_qTotal _ _ _ _)))

end CwF

/-! ## The quotient functor and the morphism of natural models -/

variable {I : Type uI} {C : I → Cat.{u, v}}

namespace Cat

variable (C) (F : SetFilter I)

/-- **The quotient functor** from the product category to the filter quotient. -/
def quotientFunctor : Functor (familyCat C) (filterCat C F) where
  obj X := ⟨F.germ fun i => PartialValue.pure (X i), F.mono F.univ_mem fun _ _ => trivial⟩
  map {X Y} f := ⟨F.germ fun i => PartialValue.pure (⟨X i, Y i, f i⟩ : (C i).Arrow), rfl, rfl⟩
  map_id _ := rfl
  map_comp _ _ := Subtype.ext (F.germ_sound (F.mono F.univ_mem fun _ _ =>
    (CwF.compPart_pure_rfl _ _).symm))

end Cat

namespace CwF

variable (N : ∀ i, CwF.{u, v, w} (C i)) (F : SetFilter I)

/-- **The quotient map as a morphism of natural models**, with identities as the inverse
comparisons. -/
def quotientMap : (familyCwF N).Hom (filterCwF N F) where
  F := Cat.quotientFunctor C F
  ty {_ Γ} A := ⟨F.germ fun i => PartialValue.pure (⟨Γ i, A i⟩ : (N i).TypeInContext _), rfl⟩
  tm {_ Γ} t := ⟨F.germ fun i => PartialValue.pure (⟨Γ i, t i⟩ : (N i).TermInContext _), rfl⟩
  ty_sub {_ Δ Γ} σ A := by
    apply Subtype.ext
    exact F.germ_sound (F.mono F.univ_mem fun i _ =>
      (subPart_pure (sub := fun σ A => (N i).subTy σ A) ⟨Δ i, Γ i, σ i⟩ ⟨Γ i, A i⟩ rfl).symm)
  tm_sub {_ Δ Γ} σ t := by
    apply Subtype.ext
    exact F.germ_sound (F.mono F.univ_mem fun i _ =>
      (subPart_pure (sub := fun σ t => (N i).subTm σ t) ⟨Δ i, Γ i, σ i⟩ ⟨Γ i, t i⟩ rfl).symm)
  tp_tm _ := rfl
  oneInv := (Cat.filterCat C F).id _
  oneInv_bang := by
    apply Subtype.ext
    refine F.germ_sound (F.mono F.univ_mem fun i _ => ?_)
    show compPart (PartialValue.pure (idTotal (N i).one)) (PartialValue.pure ((N i).bangTotal (N i).one)) = PartialValue.pure (idTotal (N i).one)
    exact (compPart_pure_rfl _ _).trans (congrArg (fun φ => PartialValue.pure (⟨_, _, φ⟩ : (C i).Arrow))
      (((C i).id_comp _).trans ((N i).bang_unique _).symm))
  bang_oneInv := by
    apply Subtype.ext
    refine F.germ_sound (F.mono F.univ_mem fun i _ => ?_)
    show compPart (PartialValue.pure ((N i).bangTotal (N i).one)) (PartialValue.pure (idTotal (N i).one)) = PartialValue.pure (idTotal (N i).one)
    exact (compPart_pure_rfl _ _).trans (congrArg (fun φ => PartialValue.pure (⟨_, _, φ⟩ : (C i).Arrow))
      (((C i).comp_id _).trans ((N i).bang_unique _).symm))
  extInv _ := (Cat.filterCat C F).id _
  extInv_cmp {_ Γ} A := by
    apply Subtype.ext
    refine F.germ_sound (F.mono F.univ_mem fun i _ => ?_)
    show compPart (PartialValue.pure (idTotal ((N i).ext (Γ i) (A i))))
      ((N i).pairPart (PartialValue.pure ((N i).pTotal ⟨Γ i, A i⟩)) (PartialValue.pure ((N i).qTotal ⟨Γ i, A i⟩))
        (PartialValue.pure ⟨Γ i, A i⟩)) = PartialValue.pure (idTotal ((N i).ext (Γ i) (A i)))
    rw [pairPart_pure_pq]
    exact (compPart_pure_rfl _ _).trans
      (congrArg (fun φ => PartialValue.pure (⟨_, _, φ⟩ : (C i).Arrow)) ((C i).id_comp _))
  cmp_extInv {_ Γ} A := by
    apply Subtype.ext
    refine F.germ_sound (F.mono F.univ_mem fun i _ => ?_)
    show compPart ((N i).pairPart (PartialValue.pure ((N i).pTotal ⟨Γ i, A i⟩)) (PartialValue.pure ((N i).qTotal ⟨Γ i, A i⟩))
        (PartialValue.pure ⟨Γ i, A i⟩)) (PartialValue.pure (idTotal ((N i).ext (Γ i) (A i)))) =
      PartialValue.pure (idTotal ((N i).ext (Γ i) (A i)))
    rw [pairPart_pure_pq]
    exact (compPart_pure_rfl _ _).trans
      (congrArg (fun φ => PartialValue.pure (⟨_, _, φ⟩ : (C i).Arrow)) ((C i).id_comp _))

end CwF

end Cwf
