/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import FilterQuotient.QuotientMap

/-!
# The quotient map preserves the formers

`quotientMapModel M F : (familyModel M).Hom (filterModel M F)`: the quotient map from the product to
the filter quotient is a strict morphism of models. It preserves the universes, `Π`, `Σ`, identity
types, `False` and quotients on the nose. An operation on total partial values is the operation of the
factor (`PartialValue.bind₂_pure`, `PartialValue.mk_of`), and the comparison of two-variable contexts
is the identity at each index (`extInv2Part`).
-/

namespace Cwf

open Cat SetFilter

universe uI u v w

namespace CwF

variable {C₀ : Cat.{u, v}} {N₀ : CwF.{u, v, w} C₀}

/-! ## Total partial values at one index -/

theorem subTyPart_id_pure {ℓ : Nat} : ∀ a : N₀.TypeInContext ℓ,
    N₀.subTyPart ℓ (PartialValue.pure (idTotal a.1)) (PartialValue.pure a) = PartialValue.pure a
  | ⟨Γ, A⟩ => (subPart_pure (P := N₀.Ty ℓ) (sub := fun σ A => N₀.subTy σ A) (idTotal Γ) ⟨Γ, A⟩
      rfl).trans (congrArg PartialValue.pure (congrArg (Sigma.mk Γ) (N₀.subTy_id A)))

theorem subTmPart_id_pure {ℓ : Nat} : ∀ t : N₀.TermInContext ℓ,
    N₀.subTmPart ℓ (PartialValue.pure (idTotal t.1)) (PartialValue.pure t) = PartialValue.pure t
  | ⟨Γ, t⟩ => (subPart_pure (P := N₀.Tm ℓ) (sub := fun σ t => N₀.subTm σ t) (idTotal Γ) ⟨Γ, t⟩
      rfl).trans (congrArg PartialValue.pure (congrArg (Sigma.mk Γ) (N₀.subTm_id t)))

theorem pairPart_pure {ℓ : Nat} (f : C₀.Arrow) (t : N₀.TermInContext ℓ) (A : N₀.TypeInContext ℓ) (e1 : t.1 = f.1)
    (e2 : f.2.1 = A.1) (h : N₀.tpTotal t = subVal (N₀.Ty ℓ) (fun σ A => N₀.subTy σ A) f A e2) :
    N₀.pairPart (PartialValue.pure f) (PartialValue.pure t) (PartialValue.pure A) = PartialValue.pure (N₀.pairVal f t A e1 e2 h) :=
  (PartialValue.bind₃_pure _ _ _ _).trans (PartialValue.mk_of ⟨e1, e2, h⟩ _)

theorem wkPart_pure {ℓ : Nat} (f : C₀.Arrow) (A : N₀.TypeInContext ℓ) (e : f.2.1 = A.1) :
    N₀.wkPart (PartialValue.pure f) (PartialValue.pure A) = PartialValue.pure (N₀.wkVal f A e) :=
  (PartialValue.bind₂_pure _ _ _).trans (PartialValue.mk_of e _)

/-- **The comparison of two-variable contexts is the identity at each index.** -/
theorem extInv2Part {ℓ : Nat} (Γ : C₀.Obj) (A : N₀.Ty ℓ Γ) :
    compPart (N₀.pairPart (PartialValue.map N₀.pTotal (N₀.subTyPart ℓ (PartialValue.map N₀.pTotal (PartialValue.pure ⟨Γ, A⟩)) (PartialValue.pure ⟨Γ, A⟩)))
        (PartialValue.map N₀.qTotal (N₀.subTyPart ℓ (PartialValue.map N₀.pTotal (PartialValue.pure ⟨Γ, A⟩)) (PartialValue.pure ⟨Γ, A⟩)))
        (N₀.subTyPart ℓ (PartialValue.map idTotal (PartialValue.pure (N₀.ext Γ A))) (PartialValue.pure ⟨N₀.ext Γ A, N₀.wkSelf A⟩)))
      (compPart (N₀.wkPart (PartialValue.map idTotal (PartialValue.pure (N₀.ext Γ A))) (PartialValue.pure ⟨N₀.ext Γ A, N₀.wkSelf A⟩))
        (PartialValue.map idTotal (PartialValue.pure (N₀.ext2 Γ A)))) = PartialValue.pure (idTotal (N₀.ext2 Γ A)) := by
  have h1 : N₀.subTyPart ℓ (PartialValue.map N₀.pTotal (PartialValue.pure ⟨Γ, A⟩)) (PartialValue.pure ⟨Γ, A⟩) =
      PartialValue.pure ⟨N₀.ext Γ A, N₀.wkSelf A⟩ :=
    subPart_pure (P := N₀.Ty ℓ) (sub := fun σ A => N₀.subTy σ A) (N₀.pTotal ⟨Γ, A⟩) ⟨Γ, A⟩ rfl
  have h2 : N₀.subTyPart ℓ (PartialValue.map idTotal (PartialValue.pure (N₀.ext Γ A))) (PartialValue.pure ⟨N₀.ext Γ A, N₀.wkSelf A⟩) =
      PartialValue.pure ⟨N₀.ext Γ A, N₀.subTy (C₀.id _) (N₀.wkSelf A)⟩ :=
    subPart_pure (P := N₀.Ty ℓ) (sub := fun σ A => N₀.subTy σ A) (idTotal (N₀.ext Γ A))
      ⟨N₀.ext Γ A, N₀.wkSelf A⟩ rfl
  rw [h1, h2]
  have hq : N₀.tpTotal (N₀.qTotal ⟨N₀.ext Γ A, N₀.wkSelf A⟩) =
      subVal (N₀.Ty ℓ) (fun σ A => N₀.subTy σ A) (N₀.pTotal ⟨N₀.ext Γ A, N₀.wkSelf A⟩)
        ⟨N₀.ext Γ A, N₀.subTy (C₀.id _) (N₀.wkSelf A)⟩ rfl :=
    congrArg (Sigma.mk _) ((N₀.tp_q _).trans (by rw [N₀.subTy_id]))
  refine (congrArg₂ compPart (pairPart_pure _ _ _ rfl rfl hq)
    (congrArg₂ compPart (wkPart_pure (idTotal (N₀.ext Γ A)) ⟨N₀.ext Γ A, N₀.wkSelf A⟩ rfl) rfl)).trans ?_
  refine (congrArg (compPart _) (compPart_pure _ (idTotal (N₀.ext2 Γ A)) rfl)).trans
    ((compPart_pure _ _ rfl).trans ?_)
  refine congrArg (fun φ => PartialValue.pure (⟨N₀.ext2 Γ A, N₀.ext2 Γ A, φ⟩ : C₀.Arrow)) ?_
  show C₀.comp (N₀.reext (N₀.subTy_id (N₀.wkSelf A)).symm)
    (C₀.comp (N₀.wk (C₀.id _) (N₀.wkSelf A)) (C₀.id _)) = C₀.id _
  rw [C₀.comp_id]
  exact reext_wk_id (N₀.wkSelf A)

section Formers

variable {ℓ ℓ' k : Nat} (Γ : C₀.Obj) (A : N₀.Ty ℓ Γ)

theorem Pi_pure (P : N₀.PiF Level.imax) (B : N₀.Ty ℓ' (N₀.ext Γ A)) :
    PiPart P (PartialValue.pure ⟨Γ, A⟩) (N₀.subTyPart ℓ' (PartialValue.pure (idTotal (N₀.ext Γ A))) (PartialValue.pure ⟨N₀.ext Γ A, B⟩)) =
      PartialValue.pure ⟨Γ, P.Pi A B⟩ :=
  (congrArg (PiPart P (PartialValue.pure ⟨Γ, A⟩)) (subTyPart_id_pure (N₀ := N₀) ⟨N₀.ext Γ A, B⟩)).trans
    ((PartialValue.bind₂_pure _ _ _).trans (PartialValue.mk_of rfl _))

theorem lam_pure (P : N₀.PiF Level.imax) (b : N₀.Tm ℓ' (N₀.ext Γ A)) :
    lamPart P (PartialValue.pure ⟨Γ, A⟩) (N₀.subTmPart ℓ' (PartialValue.pure (idTotal (N₀.ext Γ A))) (PartialValue.pure ⟨N₀.ext Γ A, b⟩)) =
      PartialValue.pure ⟨Γ, P.lam A b⟩ :=
  (congrArg (lamPart P (PartialValue.pure ⟨Γ, A⟩)) (subTmPart_id_pure (N₀ := N₀) ⟨N₀.ext Γ A, b⟩)).trans
    ((PartialValue.bind₂_pure _ _ _).trans (PartialValue.mk_of rfl _))

theorem Sig_pure (S : N₀.SigF) (B : N₀.Ty ℓ' (N₀.ext Γ A)) :
    SigPart S (PartialValue.pure ⟨Γ, A⟩) (N₀.subTyPart ℓ' (PartialValue.pure (idTotal (N₀.ext Γ A))) (PartialValue.pure ⟨N₀.ext Γ A, B⟩)) =
      PartialValue.pure ⟨Γ, S.Sig A B⟩ :=
  (congrArg (SigPart S (PartialValue.pure ⟨Γ, A⟩)) (subTyPart_id_pure (N₀ := N₀) ⟨N₀.ext Γ A, B⟩)).trans
    ((PartialValue.bind₂_pure _ _ _).trans (PartialValue.mk_of rfl _))

theorem fst_pure (S : N₀.SigF) (B : N₀.Ty ℓ' (N₀.ext Γ A)) (s : N₀.Tm (max 1 (max ℓ ℓ')) Γ)
    (h : N₀.tp s = S.Sig A B) :
    fstPart S (PartialValue.pure ⟨Γ, A⟩) (N₀.subTyPart ℓ' (PartialValue.pure (idTotal (N₀.ext Γ A))) (PartialValue.pure ⟨N₀.ext Γ A, B⟩))
      (PartialValue.pure ⟨Γ, s⟩) = PartialValue.pure ⟨Γ, S.fst A B s h⟩ :=
  (congrArg (fun x => fstPart S (PartialValue.pure ⟨Γ, A⟩) x (PartialValue.pure ⟨Γ, s⟩))
    (subTyPart_id_pure (N₀ := N₀) ⟨N₀.ext Γ A, B⟩)).trans
    ((PartialValue.bind₃_pure _ _ _ _).trans (PartialValue.mk_of (⟨rfl, rfl, congrArg (Sigma.mk Γ) h⟩ :
      projDom S ⟨Γ, A⟩ ⟨N₀.ext Γ A, B⟩ ⟨Γ, s⟩) _))

theorem snd_pure (S : N₀.SigF) (B : N₀.Ty ℓ' (N₀.ext Γ A)) (s : N₀.Tm (max 1 (max ℓ ℓ')) Γ)
    (h : N₀.tp s = S.Sig A B) :
    sndPart S (PartialValue.pure ⟨Γ, A⟩) (N₀.subTyPart ℓ' (PartialValue.pure (idTotal (N₀.ext Γ A))) (PartialValue.pure ⟨N₀.ext Γ A, B⟩))
      (PartialValue.pure ⟨Γ, s⟩) = PartialValue.pure ⟨Γ, S.snd A B s h⟩ :=
  (congrArg (fun x => sndPart S (PartialValue.pure ⟨Γ, A⟩) x (PartialValue.pure ⟨Γ, s⟩))
    (subTyPart_id_pure (N₀ := N₀) ⟨N₀.ext Γ A, B⟩)).trans
    ((PartialValue.bind₃_pure _ _ _ _).trans (PartialValue.mk_of (⟨rfl, rfl, congrArg (Sigma.mk Γ) h⟩ :
      projDom S ⟨Γ, A⟩ ⟨N₀.ext Γ A, B⟩ ⟨Γ, s⟩) _))

theorem Id_pure (J : N₀.ExtIdAll) (a b : N₀.Tm ℓ Γ) :
    IdPart J (PartialValue.pure ⟨Γ, A⟩) (PartialValue.pure ⟨Γ, a⟩) (PartialValue.pure ⟨Γ, b⟩) = PartialValue.pure ⟨Γ, J.Id A a b⟩ :=
  (PartialValue.bind₃_pure _ _ _ _).trans (PartialValue.mk_of (⟨rfl, rfl⟩ : ∃ _ : (⟨Γ, a⟩ : N₀.TermInContext ℓ).1 =
    (⟨Γ, A⟩ : N₀.TypeInContext ℓ).1, (⟨Γ, b⟩ : N₀.TermInContext ℓ).1 = (⟨Γ, A⟩ : N₀.TypeInContext ℓ).1) _)

theorem Quot_pure (Q : N₀.QuotF) (R : N₀.Ty 0 (N₀.ext2 Γ A)) :
    QuotPart Q (PartialValue.pure ⟨Γ, A⟩) (PartialValue.pure ⟨N₀.ext2 Γ A, R⟩) = PartialValue.pure ⟨Γ, Q.Quot A R⟩ :=
  (PartialValue.bind₂_pure _ _ _).trans (PartialValue.mk_of rfl _)

theorem mkHom_pure_l (Q : N₀.QuotF) (R : N₀.Ty 0 (N₀.ext2 Γ A)) :
    compPart (PartialValue.pure (idTotal (N₀.ext Γ A)))
      (PartialValue.pure (⟨N₀.ext Γ A, N₀.ext Γ (Q.Quot A R), Q.mkHom A R⟩ : C₀.Arrow)) =
      PartialValue.pure ⟨N₀.ext Γ A, N₀.ext Γ (Q.Quot A R), Q.mkHom A R⟩ :=
  (compPart_pure_rfl _ _).trans
    (congrArg (fun φ => PartialValue.pure (⟨_, _, φ⟩ : C₀.Arrow)) (C₀.id_comp _))

theorem mkHom_pure_r (Q : N₀.QuotF) (R : N₀.Ty 0 (N₀.ext2 Γ A)) :
    compPart (mkHomPart Q (PartialValue.pure ⟨Γ, A⟩) (PartialValue.pure ⟨N₀.ext2 Γ A, R⟩))
      (PartialValue.pure (idTotal (N₀.ext Γ (Q.Quot A R)))) =
      PartialValue.pure ⟨N₀.ext Γ A, N₀.ext Γ (Q.Quot A R), Q.mkHom A R⟩ := by
  refine (congrArg (fun x => compPart x (PartialValue.pure (idTotal (N₀.ext Γ (Q.Quot A R)))))
    ((PartialValue.bind₂_pure _ _ _).trans (PartialValue.mk_of rfl _))).trans ?_
  exact (compPart_pure_rfl _ _).trans
    (congrArg (fun φ => PartialValue.pure (⟨_, _, φ⟩ : C₀.Arrow)) (C₀.comp_id _))

theorem liftVal_pure (Q : N₀.QuotF) (R : N₀.Ty 0 (N₀.ext2 Γ A)) (X : N₀.Ty k Γ)
    (g : N₀.Tm k (N₀.ext Γ A)) (eR : (⟨N₀.ext2 Γ A, R⟩ : N₀.TypeInContext 0).1 = N₀.ext2 Γ A)
    (eX : (⟨Γ, X⟩ : N₀.TypeInContext k).1 = Γ) (ef : (⟨N₀.ext Γ A, g⟩ : N₀.TermInContext k).1 = N₀.extTotal ⟨Γ, A⟩)
    (hd : liftDom ⟨Γ, A⟩ ⟨N₀.ext2 Γ A, R⟩ ⟨Γ, X⟩ ⟨N₀.ext Γ A, g⟩ eR eX ef)
    (hg : N₀.tp g = N₀.subTy (N₀.p A) X)
    (hr : N₀.subTm (C₀.comp (N₀.p R) (N₀.proj1 A)) g = N₀.subTm (C₀.comp (N₀.p R) (N₀.proj2 A)) g) :
    liftVal Q ⟨Γ, A⟩ ⟨N₀.ext2 Γ A, R⟩ ⟨Γ, X⟩ ⟨N₀.ext Γ A, g⟩ eR eX ef hd =
      ⟨N₀.ext Γ (Q.Quot A R), Q.lift A R X g hg hr⟩ := by
  cases eR
  cases eX
  cases ef
  rfl

theorem lift_pure (Q : N₀.QuotF) (R : N₀.Ty 0 (N₀.ext2 Γ A)) (X : N₀.Ty k Γ)
    (g : N₀.Tm k (N₀.ext Γ A)) (hg : N₀.tp g = N₀.subTy (N₀.p A) X)
    (hr : N₀.subTm (C₀.comp (N₀.p R) (N₀.proj1 A)) g = N₀.subTm (C₀.comp (N₀.p R) (N₀.proj2 A)) g) :
    liftPart Q (PartialValue.pure ⟨Γ, A⟩) (PartialValue.pure ⟨N₀.ext2 Γ A, R⟩) (PartialValue.pure ⟨Γ, X⟩)
      (N₀.subTmPart k (PartialValue.pure (idTotal (N₀.ext Γ A))) (PartialValue.pure ⟨N₀.ext Γ A, g⟩)) =
      PartialValue.pure ⟨N₀.ext Γ (Q.Quot A R), Q.lift A R X g hg hr⟩ := by
  refine (congrArg (liftPart Q (PartialValue.pure ⟨Γ, A⟩) (PartialValue.pure ⟨N₀.ext2 Γ A, R⟩) (PartialValue.pure ⟨Γ, X⟩))
    (subTmPart_id_pure (N₀ := N₀) ⟨N₀.ext Γ A, g⟩)).trans
    ((PartialValue.bind₄_pure _ _ _ _ _).trans ((PartialValue.mk_of ?_ _).trans (congrArg PartialValue.pure
      (liftVal_pure Γ A Q R X g _ _ _ _ hg hr))))
  exact ⟨rfl, rfl, rfl, hg, hr⟩

end Formers

end CwF

/-! ## The quotient map of models -/

namespace Model

open CwF

variable {I : Type uI} {C : I → Cat.{u, v}} (M : ∀ i, Model.{u, v, w} (C i)) (F : SetFilter I)

/-- The quotient map of natural models from the product to the filter quotient model. -/
abbrev filterQuotGH : (familyModel M).toCwF.Hom (filterModel M F).toCwF :=
  quotientMap (fun i => (M i).toCwF) F

theorem extInv2_val {ℓ : Nat} {Γ : (familyCat C).Obj} (A : (familyModel M).toCwF.Ty ℓ Γ) :
    ((filterQuotGH M F).extInv2 A).1 =
      F.germ fun i => PartialValue.pure (idTotal ((M i).toCwF.ext2 (Γ i) (A i))) := by
  refine (congrArg (germComp ((filterCwF (fun i => (M i).toCwF) F).reext
    ((filterQuotGH M F).wkSelf_ty A)).1) (congrArg (fun w => germComp w
      ((filterQuotGH M F).extInv ((familyModel M).toCwF.wkSelf A)).1)
      (wk_val ((filterQuotGH M F).extInv A) ((filterQuotGH M F).ty ((familyModel M).toCwF.wkSelf A))))).trans ?_
  refine F.germ_sound (F.mono F.univ_mem fun i _ => ?_)
  exact extInv2Part (Γ i) (A i)

theorem subTy_extInv2_val {ℓ : Nat} {Γ : (familyCat C).Obj} (A : (familyModel M).toCwF.Ty ℓ Γ)
    (R : (familyModel M).toCwF.Ty 0 ((familyModel M).toCwF.ext2 Γ A)) :
    ((filterModel M F).toCwF.subTy ((filterQuotGH M F).extInv2 A) ((filterQuotGH M F).ty R)).1 =
      F.germ fun i => PartialValue.pure (⟨(M i).toCwF.ext2 (Γ i) (A i), R i⟩ : (M i).toCwF.TypeInContext 0) := by
  refine (congrArg (fun w => germSubTy (fun i => (M i).toCwF) w ((filterQuotGH M F).ty R).1)
    (extInv2_val M F A)).trans ?_
  exact F.germ_sound (F.mono F.univ_mem fun i _ => subTyPart_id_pure ⟨_, R i⟩)

theorem comp_val {X Y Z : (Cat.filterCat C F).Obj} (f : (Cat.filterCat C F).Hom X Y)
    (g : (Cat.filterCat C F).Hom Y Z) : ((Cat.filterCat C F).comp f g).1 = germComp f.1 g.1 := rfl

theorem subTm_valD {k : Nat} {X Y : (Cat.filterCat C F).Obj} (σ : (Cat.filterCat C F).Hom X Y)
    (t : (filterModel M F).toCwF.Tm k Y) :
    ((filterModel M F).toCwF.subTm σ t).1 = germSubTm (fun i => (M i).toCwF) σ.1 t.1 := rfl

theorem map_mkHom_lhs {ℓ : Nat} {Γ : (familyCat C).Obj} (A : (familyModel M).toCwF.Ty ℓ Γ)
    (R : (familyModel M).toCwF.Ty 0 ((familyModel M).toCwF.ext2 Γ A)) :
    ((Cat.filterCat C F).comp ((filterQuotGH M F).extInv A)
      ((filterQuotGH M F).F.map ((familyModel M).quot.mkHom A R))).1 =
      F.germ fun i => PartialValue.pure (⟨(M i).toCwF.ext (Γ i) (A i),
        (M i).toCwF.ext (Γ i) ((M i).quot.Quot (A i) (R i)), (M i).quot.mkHom (A i) (R i)⟩ :
          (C i).Arrow) :=
  F.germ_sound (F.mono F.univ_mem fun i _ => mkHom_pure_l (Γ i) (A i) (M i).quot (R i))

theorem map_mkHom_rhs {ℓ : Nat} {Γ : (familyCat C).Obj} (A : (familyModel M).toCwF.Ty ℓ Γ)
    (R : (familyModel M).toCwF.Ty 0 ((familyModel M).toCwF.ext2 Γ A))
    (h : (filterModel M F).quot.Quot ((filterQuotGH M F).ty A)
      ((filterModel M F).toCwF.subTy ((filterQuotGH M F).extInv2 A) ((filterQuotGH M F).ty R)) =
      (filterQuotGH M F).ty ((familyModel M).quot.Quot A R)) :
    ((Cat.filterCat C F).comp ((filterModel M F).quot.mkHom ((filterQuotGH M F).ty A)
      ((filterModel M F).toCwF.subTy ((filterQuotGH M F).extInv2 A) ((filterQuotGH M F).ty R)))
      ((Cat.filterCat C F).comp ((filterModel M F).toCwF.reext h)
        ((filterQuotGH M F).extInv ((familyModel M).quot.Quot A R)))).1 =
      F.germ fun i => PartialValue.pure (⟨(M i).toCwF.ext (Γ i) (A i),
        (M i).toCwF.ext (Γ i) ((M i).quot.Quot (A i) (R i)), (M i).quot.mkHom (A i) (R i)⟩ :
          (C i).Arrow) := by
  refine (comp_val F _ _).trans ?_
  refine (congrArg (germComp _) (reext_comp_val (C := C) (F := F) h _)).trans ?_
  refine (congrArg (fun w => germComp (germMkHom (fun i => (M i).quot)
    ((filterQuotGH M F).ty A).1 w) _) (subTy_extInv2_val M F A R)).trans ?_
  exact F.germ_sound (F.mono F.univ_mem fun i _ => mkHom_pure_r (Γ i) (A i) (M i).quot (R i))

theorem map_lift_lhs {ℓ k : Nat} {Γ : (familyCat C).Obj} (A : (familyModel M).toCwF.Ty ℓ Γ)
    (R : (familyModel M).toCwF.Ty 0 ((familyModel M).toCwF.ext2 Γ A)) (X : (familyModel M).toCwF.Ty k Γ)
    (g : (familyModel M).toCwF.Tm k ((familyModel M).toCwF.ext Γ A))
    (hg : (familyModel M).toCwF.tp g = (familyModel M).toCwF.subTy ((familyModel M).toCwF.p A) X)
    (hr : (familyModel M).toCwF.subTm ((familyCat C).comp ((familyModel M).toCwF.p R)
        ((familyModel M).toCwF.proj1 A)) g =
      (familyModel M).toCwF.subTm ((familyCat C).comp ((familyModel M).toCwF.p R)
        ((familyModel M).toCwF.proj2 A)) g)
    (h : (filterModel M F).quot.Quot ((filterQuotGH M F).ty A)
      ((filterModel M F).toCwF.subTy ((filterQuotGH M F).extInv2 A) ((filterQuotGH M F).ty R)) =
      (filterQuotGH M F).ty ((familyModel M).quot.Quot A R)) :
    ((filterModel M F).toCwF.subTm ((Cat.filterCat C F).comp ((filterModel M F).toCwF.reext h)
        ((filterQuotGH M F).extInv ((familyModel M).quot.Quot A R)))
        ((filterQuotGH M F).tm ((familyModel M).quot.lift A R X g hg hr))).1 =
      F.germ fun i => PartialValue.pure (⟨(M i).toCwF.ext (Γ i) ((M i).quot.Quot (A i) (R i)),
        (M i).quot.lift (A i) (R i) (X i) (g i) (congrFun hg i) (congrFun hr i)⟩ :
          (M i).toCwF.TermInContext k) := by
  refine (subTm_valD M F _ _).trans ?_
  refine (congrArg (fun w => germSubTm (fun i => (M i).toCwF) w _)
    (reext_comp_val (C := C) (F := F) h _)).trans ?_
  exact F.germ_sound (F.mono F.univ_mem fun i _ =>
    subTmPart_id_pure (N₀ := (M i).toCwF) ⟨_, (M i).quot.lift (A i) (R i) (X i) (g i)
      (congrFun hg i) (congrFun hr i)⟩)

theorem map_lift_rhs {ℓ k : Nat} {Γ : (familyCat C).Obj} (A : (familyModel M).toCwF.Ty ℓ Γ)
    (R : (familyModel M).toCwF.Ty 0 ((familyModel M).toCwF.ext2 Γ A)) (X : (familyModel M).toCwF.Ty k Γ)
    (g : (familyModel M).toCwF.Tm k ((familyModel M).toCwF.ext Γ A))
    (hg : (familyModel M).toCwF.tp g = (familyModel M).toCwF.subTy ((familyModel M).toCwF.p A) X)
    (hr : (familyModel M).toCwF.subTm ((familyCat C).comp ((familyModel M).toCwF.p R)
        ((familyModel M).toCwF.proj1 A)) g =
      (familyModel M).toCwF.subTm ((familyCat C).comp ((familyModel M).toCwF.p R)
        ((familyModel M).toCwF.proj2 A)) g) (hg' hr') :
    ((filterModel M F).quot.lift ((filterQuotGH M F).ty A)
      ((filterModel M F).toCwF.subTy ((filterQuotGH M F).extInv2 A) ((filterQuotGH M F).ty R))
      ((filterQuotGH M F).ty X)
      ((filterModel M F).toCwF.subTm ((filterQuotGH M F).extInv A) ((filterQuotGH M F).tm g))
      hg' hr').1 =
      F.germ fun i => PartialValue.pure (⟨(M i).toCwF.ext (Γ i) ((M i).quot.Quot (A i) (R i)),
        (M i).quot.lift (A i) (R i) (X i) (g i) (congrFun hg i) (congrFun hr i)⟩ :
          (M i).toCwF.TermInContext k) := by
  refine (congrArg (fun w => germLift (fun i => (M i).quot) ((filterQuotGH M F).ty A).1 w
    ((filterQuotGH M F).ty X).1
    ((filterModel M F).toCwF.subTm ((filterQuotGH M F).extInv A) ((filterQuotGH M F).tm g)).1)
    (subTy_extInv2_val M F A R)).trans ?_
  exact F.germ_sound (F.mono F.univ_mem fun i _ =>
    lift_pure (Γ i) (A i) (M i).quot (R i) (X i) (g i) (congrFun hg i) (congrFun hr i))

/-- **The quotient map from the product to the filter quotient is a strict morphism of
`Model`s.** -/
def quotientMapModel : (familyModel M).Hom (filterModel M F) where
  toHom := filterQuotGH M F
  ty_U _ _ := rfl
  tm_code _ := rfl
  ty_Pi {_ _ Γ} A B := by
    apply Subtype.ext
    exact F.germ_sound (F.mono F.univ_mem fun i _ => (Pi_pure (Γ i) (A i) (M i).pi (B i)).symm)
  tm_lam {_ _ Γ} A b := by
    apply Subtype.ext
    exact F.germ_sound (F.mono F.univ_mem fun i _ => (lam_pure (Γ i) (A i) (M i).pi (b i)).symm)
  ty_Sig {_ _ Γ} A B := by
    apply Subtype.ext
    exact F.germ_sound (F.mono F.univ_mem fun i _ => (Sig_pure (Γ i) (A i) (M i).sig (B i)).symm)
  tm_fst {_ _ Γ} A B s hs _ := by
    apply Subtype.ext
    exact F.germ_sound (F.mono F.univ_mem fun i _ =>
      (fst_pure (Γ i) (A i) (M i).sig (B i) (s i) (congrFun hs i)).symm)
  tm_snd {_ _ Γ} A B s hs _ := by
    apply Subtype.ext
    exact F.germ_sound (F.mono F.univ_mem fun i _ =>
      (snd_pure (Γ i) (A i) (M i).sig (B i) (s i) (congrFun hs i)).symm)
  ty_Id {_ Γ} A a b := by
    apply Subtype.ext
    exact F.germ_sound (F.mono F.univ_mem fun i _ => (Id_pure (Γ i) (A i) (M i).id (a i) (b i)).symm)
  ty_Empty _ := rfl
  ty_Quot {_ Γ} A R := by
    apply Subtype.ext
    refine Eq.trans ?_ (congrArg (germQuot (fun i => (M i).quot) ((filterQuotGH M F).ty A).1)
      (subTy_extInv2_val M F A R)).symm
    exact F.germ_sound (F.mono F.univ_mem fun i _ => (Quot_pure (Γ i) (A i) (M i).quot (R i)).symm)
  map_mkHom A R := Subtype.ext ((map_mkHom_lhs M F A R).trans (map_mkHom_rhs M F A R _).symm)
  map_lift A R X g hg hr hg' := Subtype.ext ((map_lift_lhs M F A R X g hg hr _).trans
    (map_lift_rhs M F A R X g hg hr hg' _).symm)

end Model

end Cwf
