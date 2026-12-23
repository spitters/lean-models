/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import FilterQuotient.QuotientAtIndex

/-!
# Quotients of the filter quotient

`filterQuot Q` is the quotient former of `filterCwF N F`, from the quotient formers `Q i` of the
factors: `Quot`, `Quot.mk`, `Quot.lift` and `Quot.ind` are computed at each index. A relation lives
over the two-variable context, which the filter quotient also computes at each index
(`germPair_proj2`, `germPair_wk2`). That a function respects the relation is an equation between
germs, so it holds in the factors on a set of the filter.

Quotient types in a category with families are those of Hofmann, *Extensional concepts in intensional
type theory*.
-/

namespace Cwf

universe uI u v w

namespace CwF

open Cat

variable {C : Cat.{u, v}} {N : CwF.{u, v, w} C} {Q : N.QuotF}

/-! ## Laws of the partial values -/

section PartialValue

variable {ℓ k : Nat} {a : PartialValue (N.TypeInContext ℓ)} {r : PartialValue (N.TypeInContext 0)}

theorem QuotPart_dom (HR : PartialValue.map Sigma.fst r = PartialValue.map N.extTotal (PartialValue.map N.wkSelfTotal a)) :
    (QuotPart Q a r).dom ↔ a.dom := by
  obtain ⟨hdR, hvR⟩ := PartialValue.map_eq_iff.1 HR
  exact ⟨fun h => h.fst, fun ha => ⟨ha, hdR.2 ha, hvR _ _⟩⟩

theorem QuotPart_fst (HR : PartialValue.map Sigma.fst r = PartialValue.map N.extTotal (PartialValue.map N.wkSelfTotal a)) :
    PartialValue.map Sigma.fst (QuotPart Q a r) = PartialValue.map Sigma.fst a :=
  PartialValue.ext (QuotPart_dom HR) fun _ _ => QuotVal_fst _ _ _

theorem subTyPart_Quot {u : PartialValue C.Arrow} (Hu : PartialValue.map Arrow.tgt u = PartialValue.map Sigma.fst a)
    (HR : PartialValue.map Sigma.fst r = PartialValue.map N.extTotal (PartialValue.map N.wkSelfTotal a)) :
    N.subTyPart (max 1 ℓ) u (QuotPart Q a r) = QuotPart Q (N.subTyPart ℓ u a) (N.subTyPart 0 (N.wk2Part u a) r) := by
  obtain ⟨hdu, hvu⟩ := PartialValue.map_eq_iff.1 Hu
  obtain ⟨hdR, hvR⟩ := PartialValue.map_eq_iff.1 HR
  refine PartialValue.ext ⟨fun h => ?_, fun h => ?_⟩ fun _ _ => subVal_QuotVal _ _ _ _ _ _ _ _
  · obtain ⟨hu, ⟨ha, hr, _⟩, _⟩ := h
    have eA : (u.val hu).2.1 = (a.val ha).1 := hvu hu ha
    have eR : (N.wk2Val (u.val hu) (a.val ha) eA).2.1 = (r.val hr).1 :=
      (wk2Val_tgt _ _ _).trans (hvR hr ha).symm
    have e3 := (subVal_fst (sub := fun σ A => N.subTy σ A) _ _ eR).trans (wk2Val_src _ _ eA)
    exact ⟨⟨hu, ha, eA⟩, ⟨⟨hu, ha, eA⟩, hr, eR⟩, e3⟩
  · obtain ⟨⟨hu, ha, _⟩, ⟨_, hr, _⟩, _⟩ := h
    exact ⟨hu, ⟨ha, hr, hvR hr ha⟩, (hvu hu ha).trans (QuotVal_fst _ _ _).symm⟩

theorem mkHomPart_src (HR : PartialValue.map Sigma.fst r = PartialValue.map N.extTotal (PartialValue.map N.wkSelfTotal a)) :
    PartialValue.map Arrow.src (mkHomPart Q a r) = PartialValue.map N.extTotal a :=
  PartialValue.ext (QuotPart_dom (Q := Q) HR) fun _ _ => mkHomVal_src _ _ _

theorem mkHomPart_tgt :
    PartialValue.map Arrow.tgt (mkHomPart Q a r) = PartialValue.map N.extTotal (QuotPart Q a r) :=
  PartialValue.ext Iff.rfl fun _ _ => mkHomVal_tgt _ _ _

theorem mkHom_pPart (HR : PartialValue.map Sigma.fst r = PartialValue.map N.extTotal (PartialValue.map N.wkSelfTotal a)) :
    compPart (mkHomPart Q a r) (PartialValue.map N.pTotal (QuotPart Q a r)) = PartialValue.map N.pTotal a := by
  have hd := QuotPart_dom (Q := Q) HR
  exact PartialValue.ext ⟨fun h => h.fst.fst, fun ha => ⟨hd.2 ha, hd.2 ha, mkHomVal_tgt _ _ _⟩⟩
    fun _ _ => compVal_mkHomVal_pTotal _ _ _ _

theorem soundPart (HR : PartialValue.map Sigma.fst r = PartialValue.map N.extTotal (PartialValue.map N.wkSelfTotal a)) :
    compPart (PartialValue.map N.pTotal r) (compPart (PartialValue.map N.pTotal (PartialValue.map N.wkSelfTotal a)) (mkHomPart Q a r)) =
      compPart (PartialValue.map N.pTotal r) (compPart (PartialValue.map N.proj2Total a) (mkHomPart Q a r)) := by
  obtain ⟨hdR, hvR⟩ := PartialValue.map_eq_iff.1 HR
  have hd := QuotPart_dom (Q := Q) HR
  have key : ∀ (hr : r.dom) (ha : a.dom) (hm : (mkHomPart Q a r).dom),
      (∃ (e1 : (N.pTotal (N.wkSelfTotal (a.val ha))).2.1 = ((mkHomPart Q a r).val hm).1),
        (N.pTotal (r.val hr)).2.1 = (compVal (N.pTotal (N.wkSelfTotal (a.val ha))) ((mkHomPart Q a r).val hm) e1).1) ∧
      (∃ (e3 : (N.proj2Total (a.val ha)).2.1 = ((mkHomPart Q a r).val hm).1),
        (N.pTotal (r.val hr)).2.1 = (compVal (N.proj2Total (a.val ha)) ((mkHomPart Q a r).val hm) e3).1) := by
    intro hr ha hm
    have e1 : (N.pTotal (N.wkSelfTotal (a.val ha))).2.1 = ((mkHomPart Q a r).val hm).1 :=
      (mkHomVal_src _ _ _).symm
    have e3 : (N.proj2Total (a.val ha)).2.1 = ((mkHomPart Q a r).val hm).1 := (mkHomVal_src _ _ _).symm
    exact ⟨⟨e1, (hvR hr ha).trans (compVal_src _ _ e1).symm⟩,
      ⟨e3, (hvR hr ha).trans (compVal_src _ _ e3).symm⟩⟩
  refine PartialValue.ext ⟨fun h => ?_, fun h => ?_⟩ fun h h' => soundVal _ _ _ _ _ _ _
  · obtain ⟨hr, ⟨ha, hm, _⟩, _⟩ := h
    obtain ⟨_, ⟨e3, e4⟩⟩ := key hr ha hm
    exact ⟨hr, ⟨ha, hm, e3⟩, e4⟩
  · obtain ⟨hr, ⟨ha, hm, _⟩, _⟩ := h
    obtain ⟨⟨e1, e2⟩, _⟩ := key hr ha hm
    exact ⟨hr, ⟨ha, hm, e1⟩, e2⟩

section Lift

variable {x : PartialValue (N.TypeInContext k)} {t : PartialValue (N.TermInContext k)}

theorem liftPart_dom (HR : PartialValue.map Sigma.fst r = PartialValue.map N.extTotal (PartialValue.map N.wkSelfTotal a))
    (Hx : PartialValue.map Sigma.fst x = PartialValue.map Sigma.fst a) (Ht : PartialValue.map Sigma.fst t = PartialValue.map N.extTotal a)
    (Hf : PartialValue.map N.tpTotal t = N.subTyPart k (PartialValue.map N.pTotal a) x)
    (Hr : N.subTmPart k (compPart (PartialValue.map N.pTotal r) (PartialValue.map N.pTotal (PartialValue.map N.wkSelfTotal a))) t =
      N.subTmPart k (compPart (PartialValue.map N.pTotal r) (PartialValue.map N.proj2Total a)) t) :
    (liftPart Q a r x t).dom ↔ a.dom := by
  obtain ⟨hdR, hvR⟩ := PartialValue.map_eq_iff.1 HR
  obtain ⟨hdx, hvx⟩ := PartialValue.map_eq_iff.1 Hx
  obtain ⟨hdt, hvt⟩ := PartialValue.map_eq_iff.1 Ht
  refine ⟨fun h => h.fst, fun ha => ?_⟩
  have hr := hdR.2 ha
  have hx := hdx.2 ha
  have ht := hdt.2 ha
  have e0 : (N.pTotal (a.val ha)).2.1 = (x.val hx).1 := (hvx hx ha).symm
  have e1 : (N.pTotal (r.val hr)).2.1 = (N.pTotal (N.wkSelfTotal (a.val ha))).1 := hvR hr ha
  have e2 : (compVal (N.pTotal (r.val hr)) (N.pTotal (N.wkSelfTotal (a.val ha))) e1).2.1 = (t.val ht).1 :=
    (compVal_tgt _ _ _).trans (hvt ht ha).symm
  have e3 : (N.pTotal (r.val hr)).2.1 = (N.proj2Total (a.val ha)).1 := hvR hr ha
  have e4 : (compVal (N.pTotal (r.val hr)) (N.proj2Total (a.val ha)) e3).2.1 = (t.val ht).1 :=
    (compVal_tgt _ _ _).trans (hvt ht ha).symm
  exact ⟨ha, hr, hx, ht, hvR hr ha, hvx hx ha, hvt ht ha,
    liftDom_of _ _ _ _ _ _ _ e0 (PartialValue.val_eq Hf ht ⟨ha, hx, e0⟩) e1 e2 e3 e4
      (PartialValue.val_eq Hr ⟨⟨hr, ha, e1⟩, ht, e2⟩ ⟨⟨hr, ha, e3⟩, ht, e4⟩)⟩

theorem liftPart_fst (HR : PartialValue.map Sigma.fst r = PartialValue.map N.extTotal (PartialValue.map N.wkSelfTotal a))
    (Hx : PartialValue.map Sigma.fst x = PartialValue.map Sigma.fst a) (Ht : PartialValue.map Sigma.fst t = PartialValue.map N.extTotal a)
    (Hf : PartialValue.map N.tpTotal t = N.subTyPart k (PartialValue.map N.pTotal a) x)
    (Hr : N.subTmPart k (compPart (PartialValue.map N.pTotal r) (PartialValue.map N.pTotal (PartialValue.map N.wkSelfTotal a))) t =
      N.subTmPart k (compPart (PartialValue.map N.pTotal r) (PartialValue.map N.proj2Total a)) t) :
    PartialValue.map Sigma.fst (liftPart Q a r x t) = PartialValue.map N.extTotal (QuotPart Q a r) :=
  PartialValue.ext ((liftPart_dom HR Hx Ht Hf Hr).trans (QuotPart_dom HR).symm) fun _ _ => liftVal_fst _ _ _ _ _ _ _ _

theorem tp_liftPart (HR : PartialValue.map Sigma.fst r = PartialValue.map N.extTotal (PartialValue.map N.wkSelfTotal a))
    (Hx : PartialValue.map Sigma.fst x = PartialValue.map Sigma.fst a) (Ht : PartialValue.map Sigma.fst t = PartialValue.map N.extTotal a)
    (Hf : PartialValue.map N.tpTotal t = N.subTyPart k (PartialValue.map N.pTotal a) x)
    (Hr : N.subTmPart k (compPart (PartialValue.map N.pTotal r) (PartialValue.map N.pTotal (PartialValue.map N.wkSelfTotal a))) t =
      N.subTmPart k (compPart (PartialValue.map N.pTotal r) (PartialValue.map N.proj2Total a)) t) :
    PartialValue.map N.tpTotal (liftPart Q a r x t) = N.subTyPart k (PartialValue.map N.pTotal (QuotPart Q a r)) x := by
  obtain ⟨hdx, hvx⟩ := PartialValue.map_eq_iff.1 Hx
  have hd := liftPart_dom (Q := Q) HR Hx Ht Hf Hr
  have hq := QuotPart_dom (Q := Q) HR
  refine PartialValue.ext ⟨fun h => ?_, fun h => hd.2 h.fst.fst⟩ fun _ _ => tpTotal_liftVal _ _ _ _ _ _ _ _ _
  have ha := hd.1 h
  exact ⟨hq.2 ha, hdx.2 ha, (QuotVal_fst _ _ _).trans (hvx _ _).symm⟩

theorem lift_mkPart (HR : PartialValue.map Sigma.fst r = PartialValue.map N.extTotal (PartialValue.map N.wkSelfTotal a))
    (Hx : PartialValue.map Sigma.fst x = PartialValue.map Sigma.fst a) (Ht : PartialValue.map Sigma.fst t = PartialValue.map N.extTotal a)
    (Hf : PartialValue.map N.tpTotal t = N.subTyPart k (PartialValue.map N.pTotal a) x)
    (Hr : N.subTmPart k (compPart (PartialValue.map N.pTotal r) (PartialValue.map N.pTotal (PartialValue.map N.wkSelfTotal a))) t =
      N.subTmPart k (compPart (PartialValue.map N.pTotal r) (PartialValue.map N.proj2Total a)) t) :
    N.subTmPart k (mkHomPart Q a r) (liftPart Q a r x t) = t := by
  have hd := liftPart_dom (Q := Q) HR Hx Ht Hf Hr
  have hq := QuotPart_dom (Q := Q) HR
  have hdt := PartialValue.dom_iff Ht
  refine PartialValue.ext ⟨fun h => hdt.2 (hd.1 h.snd.fst), fun ht => ?_⟩
    fun _ _ => subVal_mkHomVal_liftVal _ _ _ _ _ _ _ _ _
  have ha := hdt.1 ht
  exact ⟨hq.2 ha, hd.2 ha, (mkHomVal_tgt _ _ _).trans (liftVal_fst _ _ _ _ _ _ _ _).symm⟩

end Lift

section Ind

variable {p : PartialValue (N.TypeInContext 0)} {h : PartialValue (N.TermInContext 0)}

theorem indPart_dom (HR : PartialValue.map Sigma.fst r = PartialValue.map N.extTotal (PartialValue.map N.wkSelfTotal a))
    (Hp : PartialValue.map Sigma.fst p = PartialValue.map N.extTotal (QuotPart Q a r))
    (Hh : PartialValue.map Sigma.fst h = PartialValue.map N.extTotal a)
    (Hhh : PartialValue.map N.tpTotal h = N.subTyPart 0 (mkHomPart Q a r) p) : (indPart Q a r p h).dom ↔ a.dom := by
  obtain ⟨hdR, hvR⟩ := PartialValue.map_eq_iff.1 HR
  obtain ⟨hdp, hvp⟩ := PartialValue.map_eq_iff.1 Hp
  obtain ⟨hdh, hvh⟩ := PartialValue.map_eq_iff.1 Hh
  have hq := QuotPart_dom (Q := Q) HR
  refine ⟨fun h => h.fst, fun ha => ?_⟩
  have hr := hdR.2 ha
  have hp := hdp.2 (hq.2 ha)
  have hh := hdh.2 ha
  have eP := hvp hp ⟨ha, hr, hvR hr ha⟩
  have e : (mkHomVal Q (a.val ha) (r.val hr) (hvR hr ha)).2.1 = (p.val hp).1 :=
    (mkHomVal_tgt _ _ _).trans eP.symm
  exact ⟨ha, hr, hp, hh, hvR hr ha, eP, hvh hh ha,
    indDom_of _ _ _ _ _ _ _ e (PartialValue.val_eq Hhh hh ⟨⟨ha, hr, hvR hr ha⟩, hp, e⟩)⟩

theorem indPart_fst (HR : PartialValue.map Sigma.fst r = PartialValue.map N.extTotal (PartialValue.map N.wkSelfTotal a))
    (Hp : PartialValue.map Sigma.fst p = PartialValue.map N.extTotal (QuotPart Q a r))
    (Hh : PartialValue.map Sigma.fst h = PartialValue.map N.extTotal a)
    (Hhh : PartialValue.map N.tpTotal h = N.subTyPart 0 (mkHomPart Q a r) p) :
    PartialValue.map Sigma.fst (indPart Q a r p h) = PartialValue.map N.extTotal (QuotPart Q a r) :=
  PartialValue.ext ((indPart_dom HR Hp Hh Hhh).trans (QuotPart_dom HR).symm) fun _ _ => indVal_fst _ _ _ _ _ _ _ _

theorem tp_indPart (HR : PartialValue.map Sigma.fst r = PartialValue.map N.extTotal (PartialValue.map N.wkSelfTotal a))
    (Hp : PartialValue.map Sigma.fst p = PartialValue.map N.extTotal (QuotPart Q a r))
    (Hh : PartialValue.map Sigma.fst h = PartialValue.map N.extTotal a)
    (Hhh : PartialValue.map N.tpTotal h = N.subTyPart 0 (mkHomPart Q a r) p) :
    PartialValue.map N.tpTotal (indPart Q a r p h) = p := by
  have hdp := PartialValue.dom_iff Hp
  exact PartialValue.ext ((indPart_dom HR Hp Hh Hhh).trans ((QuotPart_dom HR).symm.trans hdp.symm))
    fun _ _ => tpTotal_indVal _ _ _ _ _ _ _ _

end Ind

theorem mkHom_wkPart {u : PartialValue C.Arrow} (Hu : PartialValue.map Arrow.tgt u = PartialValue.map Sigma.fst a)
    (HR : PartialValue.map Sigma.fst r = PartialValue.map N.extTotal (PartialValue.map N.wkSelfTotal a)) :
    compPart (mkHomPart Q (N.subTyPart ℓ u a) (N.subTyPart 0 (N.wk2Part u a) r)) (N.wkPart u (QuotPart Q a r)) =
      compPart (N.wkPart u a) (mkHomPart Q a r) := by
  obtain ⟨hdu, hvu⟩ := PartialValue.map_eq_iff.1 Hu
  obtain ⟨hdR, hvR⟩ := PartialValue.map_eq_iff.1 HR
  have key : ∀ (hu : u.dom) (ha : a.dom), ∃ (hr : r.dom) (eA : (u.val hu).2.1 = (a.val ha).1)
      (eR : (N.wk2Val (u.val hu) (a.val ha) eA).2.1 = (r.val hr).1),
      (subVal (N.Ty 0) (fun σ A => N.subTy σ A) (N.wk2Val (u.val hu) (a.val ha) eA) (r.val hr) eR).1 =
        N.ext2 (subVal (N.Ty ℓ) (fun σ A => N.subTy σ A) (u.val hu) (a.val ha) eA).1
          (subVal (N.Ty ℓ) (fun σ A => N.subTy σ A) (u.val hu) (a.val ha) eA).2 := by
    intro hu ha
    have hr := hdR.2 ha
    have eA : (u.val hu).2.1 = (a.val ha).1 := hvu hu ha
    have eR : (N.wk2Val (u.val hu) (a.val ha) eA).2.1 = (r.val hr).1 :=
      (wk2Val_tgt _ _ _).trans (hvR hr ha).symm
    exact ⟨hr, eA, eR, (subVal_fst (sub := fun σ A => N.subTy σ A) _ _ eR).trans (wk2Val_src _ _ eA)⟩
  refine PartialValue.ext ⟨fun h => ?_, fun h => ?_⟩ fun _ _ => mkHom_wkVal _ _ _ _ _ _ _ _ _ _
  · obtain ⟨⟨⟨hu, ha, _⟩, _⟩, _⟩ := h
    obtain ⟨hr, eA, _, _⟩ := key hu ha
    exact ⟨⟨hu, ha, eA⟩, ⟨ha, hr, hvR hr ha⟩, (wkVal_tgt _ _ _).trans (mkHomVal_src _ _ _).symm⟩
  · obtain ⟨⟨hu, ha, _⟩, _⟩ := h
    obtain ⟨hr, eA, eR, e3⟩ := key hu ha
    have eQ : (u.val hu).2.1 = (QuotVal Q (a.val ha) (r.val hr) (hvR hr ha)).1 :=
      eA.trans (QuotVal_fst _ _ _).symm
    have hsub := subVal_QuotVal (Q := Q) (u.val hu) (a.val ha) (r.val hr) (hvR hr ha) eQ eA eR e3
    refine ⟨⟨⟨hu, ha, eA⟩, ⟨⟨hu, ha, eA⟩, hr, eR⟩, e3⟩, ⟨hu, ⟨ha, hr, hvR hr ha⟩, eQ⟩, ?_⟩
    exact (mkHomVal_tgt _ _ _).trans ((congrArg N.extTotal hsub).symm.trans (wkVal_src _ _ _).symm)

theorem subTm_liftPart {u : PartialValue C.Arrow} {x : PartialValue (N.TypeInContext k)} {t : PartialValue (N.TermInContext k)}
    (Hu : PartialValue.map Arrow.tgt u = PartialValue.map Sigma.fst a)
    (HR : PartialValue.map Sigma.fst r = PartialValue.map N.extTotal (PartialValue.map N.wkSelfTotal a))
    (Hx : PartialValue.map Sigma.fst x = PartialValue.map Sigma.fst a) (Ht : PartialValue.map Sigma.fst t = PartialValue.map N.extTotal a)
    (Hf : PartialValue.map N.tpTotal t = N.subTyPart k (PartialValue.map N.pTotal a) x)
    (Hr : N.subTmPart k (compPart (PartialValue.map N.pTotal r) (PartialValue.map N.pTotal (PartialValue.map N.wkSelfTotal a))) t =
      N.subTmPart k (compPart (PartialValue.map N.pTotal r) (PartialValue.map N.proj2Total a)) t)
    (HR' : PartialValue.map Sigma.fst (N.subTyPart 0 (N.wk2Part u a) r) =
      PartialValue.map N.extTotal (PartialValue.map N.wkSelfTotal (N.subTyPart ℓ u a)))
    (Hx' : PartialValue.map Sigma.fst (N.subTyPart k u x) = PartialValue.map Sigma.fst (N.subTyPart ℓ u a))
    (Ht' : PartialValue.map Sigma.fst (N.subTmPart k (N.wkPart u a) t) = PartialValue.map N.extTotal (N.subTyPart ℓ u a))
    (Hf' : PartialValue.map N.tpTotal (N.subTmPart k (N.wkPart u a) t) =
      N.subTyPart k (PartialValue.map N.pTotal (N.subTyPart ℓ u a)) (N.subTyPart k u x))
    (Hr' : N.subTmPart k (compPart (PartialValue.map N.pTotal (N.subTyPart 0 (N.wk2Part u a) r))
        (PartialValue.map N.pTotal (PartialValue.map N.wkSelfTotal (N.subTyPart ℓ u a)))) (N.subTmPart k (N.wkPart u a) t) =
      N.subTmPart k (compPart (PartialValue.map N.pTotal (N.subTyPart 0 (N.wk2Part u a) r))
        (PartialValue.map N.proj2Total (N.subTyPart ℓ u a))) (N.subTmPart k (N.wkPart u a) t)) :
    N.subTmPart k (N.wkPart u (QuotPart Q a r)) (liftPart Q a r x t) =
      liftPart Q (N.subTyPart ℓ u a) (N.subTyPart 0 (N.wk2Part u a) r) (N.subTyPart k u x)
        (N.subTmPart k (N.wkPart u a) t) := by
  obtain ⟨hdu, hvu⟩ := PartialValue.map_eq_iff.1 Hu
  have hd := liftPart_dom (Q := Q) HR Hx Ht Hf Hr
  have hd' := liftPart_dom (Q := Q) HR' Hx' Ht' Hf' Hr'
  have hq := QuotPart_dom (Q := Q) HR
  have hsa : (N.subTyPart ℓ u a).dom ↔ u.dom :=
    ⟨fun h => h.fst, fun hu => ⟨hu, hdu.1 hu, hvu _ _⟩⟩
  refine PartialValue.ext ⟨fun h => hd'.2 (hsa.2 h.fst.fst), fun h => ?_⟩
    fun _ h' => subVal_liftVal _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h'.snd.snd.snd.snd.snd.snd.snd
  have hu := hsa.1 (hd'.1 h)
  have ha := hdu.1 hu
  exact ⟨⟨hu, hq.2 ha, (hvu hu ha).trans (QuotVal_fst _ _ _).symm⟩, hd.2 ha,
    (wkVal_tgt _ _ _).trans (liftVal_fst _ _ _ _ _ _ _ _).symm⟩

end PartialValue

end CwF

/-! ## Germs -/

namespace SetFilter

open Cat CwF

variable {I : Type uI} {C : I → Cat.{u, v}} {F : SetFilter I} {N : ∀ i, CwF.{u, v, w} (C i)}

section Derived

variable (N)

/-- The germ of the types of the second variable. -/
def germWkSelf {ℓ : Nat} (A : GermTy N F ℓ) : GermTy N F ℓ := Germ.map F (fun i => PartialValue.map (N i).wkSelfTotal) A

/-- The germ of the second projections. -/
def germProj2 {ℓ : Nat} (A : GermTy N F ℓ) : GermHom C F := Germ.map F (fun i => PartialValue.map (N i).proj2Total) A

/-- The germ of the double weakenings. -/
def germWk2 {ℓ : Nat} (f : GermHom C F) (A : GermTy N F ℓ) : GermHom C F :=
  Germ.map₂ F (fun i => (N i).wk2Part) f A

variable {N}

theorem germSubTy_germP_self {ℓ : Nat} (A : GermTy N F ℓ) : germSubTy N (germP N A) A = germWkSelf N A := by
  induction A using Quotient.inductionOn with
  | h a => exact F.germ_sound (F.mono F.univ_mem fun i _ => subTyPart_pTotal_self (a i))

theorem germPair_proj2 {ℓ : Nat} (A : GermTy N F ℓ) :
    germPair N (germComp (germP N (germWkSelf N A)) (germP N A)) (germQ N (germWkSelf N A)) A = germProj2 N A := by
  induction A using Quotient.inductionOn with
  | h a => exact F.germ_sound (F.mono F.univ_mem fun i _ => pair_proj2Part (a i))

theorem germPair_wk2 {ℓ : Nat} {f : GermHom C F} {A : GermTy N F ℓ} (Hu : germTgt f = germContext _ A) :
    germPair N (germComp (germP N (germWkSelf N (germSubTy N f A))) (germWk N f A)) (germQ N (germWkSelf N (germSubTy N f A)))
      (germWkSelf N A) = germWk2 N f A := by
  induction f using Quotient.inductionOn with
  | h f =>
  induction A using Quotient.inductionOn with
  | h a => exact F.germ_sound (F.mono (F.germ_exact Hu) fun _ e => pair_wk2Part e)

end Derived

/-! ### The derived morphisms of `filterCwF` -/

section Vals

variable {X Y : (Cat.filterCat C F).Obj}

theorem wkSelf_val {ℓ : Nat} (A : (filterCwF N F).Ty ℓ X) :
    ((filterCwF N F).wkSelf A).1 = germWkSelf N A.1 :=
  germSubTy_germP_self A.1

theorem proj1_val {ℓ : Nat} (A : (filterCwF N F).Ty ℓ X) :
    ((filterCwF N F).proj1 A).1 = germP N (germWkSelf N A.1) :=
  congrArg (germP N) (germSubTy_germP_self A.1)

theorem proj2_val {ℓ : Nat} (A : (filterCwF N F).Ty ℓ X) :
    ((filterCwF N F).proj2 A).1 = germProj2 N A.1 := by
  show germPair N (germComp (germP N (germSubTy N (germP N A.1) A.1)) (germP N A.1)) (germQ N (germSubTy N (germP N A.1) A.1))
    A.1 = _
  rw [germSubTy_germP_self]
  exact germPair_proj2 A.1

theorem wk_val {ℓ : Nat} (σ : (Cat.filterCat C F).Hom Y X) (A : (filterCwF N F).Ty ℓ X) :
    ((filterCwF N F).wk σ A).1 = germWk N σ.1 A.1 :=
  germPair_wk (σ.2.2.trans A.2.symm)

theorem wk2_val {ℓ : Nat} (σ : (Cat.filterCat C F).Hom Y X) (A : (filterCwF N F).Ty ℓ X) :
    ((filterCwF N F).wk2 σ A).1 = germWk2 N σ.1 A.1 := by
  show germPair N (germComp (germP N (germSubTy N (germP N (germSubTy N σ.1 A.1)) (germSubTy N σ.1 A.1)))
    ((filterCwF N F).wk σ A).1) (germQ N (germSubTy N (germP N (germSubTy N σ.1 A.1)) (germSubTy N σ.1 A.1)))
    (germSubTy N (germP N A.1) A.1) = _
  rw [germSubTy_germP_self, germSubTy_germP_self, wk_val]
  exact germPair_wk2 (σ.2.2.trans A.2.symm)

theorem reext_comp_val {ℓ : Nat} {Z : (Cat.filterCat C F).Obj} {A B : (filterCwF N F).Ty ℓ X}
    (h : A = B) (g : (Cat.filterCat C F).Hom ((filterCwF N F).ext X B) Z) :
    ((Cat.filterCat C F).comp ((filterCwF N F).reext h) g).1 = g.1 := by
  subst h
  rw [CwF.reext_rfl, Cat.id_comp]

end Vals

variable (Q : ∀ i, (N i).QuotF)

/-- The germ of quotients. -/
def germQuot {ℓ : Nat} (A : GermTy N F ℓ) (R : GermTy N F 0) : GermTy N F (max 1 ℓ) :=
  Germ.map₂ F (fun i => QuotPart (Q i)) A R

/-- The germ of quotient maps. -/
def germMkHom {ℓ : Nat} (A : GermTy N F ℓ) (R : GermTy N F 0) : GermHom C F :=
  Germ.map₂ F (fun i => mkHomPart (Q i)) A R

/-- The germ of lifts. -/
def germLift {ℓ k : Nat} (A : GermTy N F ℓ) (R : GermTy N F 0) (X : GermTy N F k) (f : GermTm N F k) :
    GermTm N F k :=
  Germ.map₄ F (fun i => liftPart (Q i)) A R X f

/-- The germ of the induction principles. -/
def germInd {ℓ : Nat} (A : GermTy N F ℓ) (R : GermTy N F 0) (P : GermTy N F 0) (h : GermTm N F 0) : GermTm N F 0 :=
  Germ.map₄ F (fun i => indPart (Q i)) A R P h

variable {Q}

section
variable {ℓ k : Nat} {A : GermTy N F ℓ} {R : GermTy N F 0}

theorem germContext_germQuot (HR : germContext _ R = germExt N (germWkSelf N A)) : germContext _ (germQuot Q A R) = germContext _ A := by
  induction A using Quotient.inductionOn with
  | h a =>
  induction R using Quotient.inductionOn with
  | h r => exact F.germ_sound (F.mono (F.germ_exact HR) fun _ e => QuotPart_fst e)

theorem germSubTy_germQuot {f : GermHom C F} (Hu : germTgt f = germContext _ A) (HR : germContext _ R = germExt N (germWkSelf N A)) :
    germSubTy N f (germQuot Q A R) = germQuot Q (germSubTy N f A) (germSubTy N (germWk2 N f A) R) := by
  induction f using Quotient.inductionOn with
  | h f =>
  induction A using Quotient.inductionOn with
  | h a =>
  induction R using Quotient.inductionOn with
  | h r =>
  exact F.germ_sound (F.mono (F.inter_mem (F.germ_exact Hu) (F.germ_exact HR))
    fun _ ⟨e1, e2⟩ => subTyPart_Quot e1 e2)

theorem germSrc_germMkHom (HR : germContext _ R = germExt N (germWkSelf N A)) : germSrc (germMkHom Q A R) = germExt N A := by
  induction A using Quotient.inductionOn with
  | h a =>
  induction R using Quotient.inductionOn with
  | h r => exact F.germ_sound (F.mono (F.germ_exact HR) fun _ e => mkHomPart_src e)

theorem germTgt_germMkHom : germTgt (germMkHom Q A R) = germExt N (germQuot Q A R) := by
  induction A using Quotient.inductionOn with
  | h a =>
  induction R using Quotient.inductionOn with
  | h r => exact F.germ_sound (F.mono F.univ_mem fun _ _ => mkHomPart_tgt)

theorem germMkHom_p (HR : germContext _ R = germExt N (germWkSelf N A)) :
    germComp (germMkHom Q A R) (germP N (germQuot Q A R)) = germP N A := by
  induction A using Quotient.inductionOn with
  | h a =>
  induction R using Quotient.inductionOn with
  | h r => exact F.germ_sound (F.mono (F.germ_exact HR) fun _ e => mkHom_pPart e)

theorem germSound (HR : germContext _ R = germExt N (germWkSelf N A)) :
    germComp (germP N R) (germComp (germP N (germWkSelf N A)) (germMkHom Q A R)) =
      germComp (germP N R) (germComp (germProj2 N A) (germMkHom Q A R)) := by
  induction A using Quotient.inductionOn with
  | h a =>
  induction R using Quotient.inductionOn with
  | h r => exact F.germ_sound (F.mono (F.germ_exact HR) fun _ e => soundPart e)

section Lift

variable {X : GermTy N F k} {f : GermTm N F k}

theorem germContext_germLift (HR : germContext _ R = germExt N (germWkSelf N A)) (Hx : germContext _ X = germContext _ A)
    (Ht : germContext _ f = germExt N A) (Hf : germTp N f = germSubTy N (germP N A) X)
    (Hr : germSubTm N (germComp (germP N R) (germP N (germWkSelf N A))) f = germSubTm N (germComp (germP N R) (germProj2 N A)) f) :
    germContext _ (germLift Q A R X f) = germExt N (germQuot Q A R) := by
  induction A using Quotient.inductionOn with
  | h a =>
  induction R using Quotient.inductionOn with
  | h r =>
  induction X using Quotient.inductionOn with
  | h x =>
  induction f using Quotient.inductionOn with
  | h t =>
  exact F.germ_sound (F.mono (F.inter_mem (F.inter_mem (F.germ_exact HR) (F.germ_exact Hx))
    (F.inter_mem (F.germ_exact Ht) (F.inter_mem (F.germ_exact Hf) (F.germ_exact Hr))))
    fun _ ⟨⟨e1, e2⟩, e3, e4, e5⟩ => liftPart_fst e1 e2 e3 e4 e5)

theorem germTp_germLift (HR : germContext _ R = germExt N (germWkSelf N A)) (Hx : germContext _ X = germContext _ A)
    (Ht : germContext _ f = germExt N A) (Hf : germTp N f = germSubTy N (germP N A) X)
    (Hr : germSubTm N (germComp (germP N R) (germP N (germWkSelf N A))) f = germSubTm N (germComp (germP N R) (germProj2 N A)) f) :
    germTp N (germLift Q A R X f) = germSubTy N (germP N (germQuot Q A R)) X := by
  induction A using Quotient.inductionOn with
  | h a =>
  induction R using Quotient.inductionOn with
  | h r =>
  induction X using Quotient.inductionOn with
  | h x =>
  induction f using Quotient.inductionOn with
  | h t =>
  exact F.germ_sound (F.mono (F.inter_mem (F.inter_mem (F.germ_exact HR) (F.germ_exact Hx))
    (F.inter_mem (F.germ_exact Ht) (F.inter_mem (F.germ_exact Hf) (F.germ_exact Hr))))
    fun _ ⟨⟨e1, e2⟩, e3, e4, e5⟩ => tp_liftPart e1 e2 e3 e4 e5)

theorem germLift_mk (HR : germContext _ R = germExt N (germWkSelf N A)) (Hx : germContext _ X = germContext _ A)
    (Ht : germContext _ f = germExt N A) (Hf : germTp N f = germSubTy N (germP N A) X)
    (Hr : germSubTm N (germComp (germP N R) (germP N (germWkSelf N A))) f = germSubTm N (germComp (germP N R) (germProj2 N A)) f) :
    germSubTm N (germMkHom Q A R) (germLift Q A R X f) = f := by
  induction A using Quotient.inductionOn with
  | h a =>
  induction R using Quotient.inductionOn with
  | h r =>
  induction X using Quotient.inductionOn with
  | h x =>
  induction f using Quotient.inductionOn with
  | h t =>
  exact F.germ_sound (F.mono (F.inter_mem (F.inter_mem (F.germ_exact HR) (F.germ_exact Hx))
    (F.inter_mem (F.germ_exact Ht) (F.inter_mem (F.germ_exact Hf) (F.germ_exact Hr))))
    fun _ ⟨⟨e1, e2⟩, e3, e4, e5⟩ => lift_mkPart e1 e2 e3 e4 e5)

end Lift

section Ind

variable {P : GermTy N F 0} {h : GermTm N F 0}

theorem germContext_germInd (HR : germContext _ R = germExt N (germWkSelf N A)) (Hp : germContext _ P = germExt N (germQuot Q A R))
    (Hh : germContext _ h = germExt N A) (Hhh : germTp N h = germSubTy N (germMkHom Q A R) P) :
    germContext _ (germInd Q A R P h) = germExt N (germQuot Q A R) := by
  induction A using Quotient.inductionOn with
  | h a =>
  induction R using Quotient.inductionOn with
  | h r =>
  induction P using Quotient.inductionOn with
  | h p =>
  induction h using Quotient.inductionOn with
  | h t =>
  exact F.germ_sound (F.mono (F.inter_mem (F.inter_mem (F.germ_exact HR) (F.germ_exact Hp))
    (F.inter_mem (F.germ_exact Hh) (F.germ_exact Hhh)))
    fun _ ⟨⟨e1, e2⟩, e3, e4⟩ => indPart_fst e1 e2 e3 e4)

theorem germTp_germInd (HR : germContext _ R = germExt N (germWkSelf N A)) (Hp : germContext _ P = germExt N (germQuot Q A R))
    (Hh : germContext _ h = germExt N A) (Hhh : germTp N h = germSubTy N (germMkHom Q A R) P) :
    germTp N (germInd Q A R P h) = P := by
  induction A using Quotient.inductionOn with
  | h a =>
  induction R using Quotient.inductionOn with
  | h r =>
  induction P using Quotient.inductionOn with
  | h p =>
  induction h using Quotient.inductionOn with
  | h t =>
  exact F.germ_sound (F.mono (F.inter_mem (F.inter_mem (F.germ_exact HR) (F.germ_exact Hp))
    (F.inter_mem (F.germ_exact Hh) (F.germ_exact Hhh)))
    fun _ ⟨⟨e1, e2⟩, e3, e4⟩ => tp_indPart e1 e2 e3 e4)

end Ind

theorem germMkHom_wk {f : GermHom C F} (Hu : germTgt f = germContext _ A) (HR : germContext _ R = germExt N (germWkSelf N A)) :
    germComp (germMkHom Q (germSubTy N f A) (germSubTy N (germWk2 N f A) R)) (germWk N f (germQuot Q A R)) =
      germComp (germWk N f A) (germMkHom Q A R) := by
  induction f using Quotient.inductionOn with
  | h f =>
  induction A using Quotient.inductionOn with
  | h a =>
  induction R using Quotient.inductionOn with
  | h r =>
  exact F.germ_sound (F.mono (F.inter_mem (F.germ_exact Hu) (F.germ_exact HR))
    fun _ ⟨e1, e2⟩ => mkHom_wkPart e1 e2)

theorem germSubTm_germLift {f : GermHom C F} {X : GermTy N F k} {t : GermTm N F k} (Hu : germTgt f = germContext _ A)
    (HR : germContext _ R = germExt N (germWkSelf N A)) (Hx : germContext _ X = germContext _ A)
    (Ht : germContext _ t = germExt N A) (Hf : germTp N t = germSubTy N (germP N A) X)
    (Hr : germSubTm N (germComp (germP N R) (germP N (germWkSelf N A))) t = germSubTm N (germComp (germP N R) (germProj2 N A)) t)
    (HR' : germContext _ (germSubTy N (germWk2 N f A) R) = germExt N (germWkSelf N (germSubTy N f A)))
    (Hx' : germContext _ (germSubTy N f X) = germContext _ (germSubTy N f A))
    (Ht' : germContext _ (germSubTm N (germWk N f A) t) = germExt N (germSubTy N f A))
    (Hf' : germTp N (germSubTm N (germWk N f A) t) = germSubTy N (germP N (germSubTy N f A)) (germSubTy N f X))
    (Hr' : germSubTm N (germComp (germP N (germSubTy N (germWk2 N f A) R)) (germP N (germWkSelf N (germSubTy N f A))))
        (germSubTm N (germWk N f A) t) =
      germSubTm N (germComp (germP N (germSubTy N (germWk2 N f A) R)) (germProj2 N (germSubTy N f A)))
        (germSubTm N (germWk N f A) t)) :
    germSubTm N (germWk N f (germQuot Q A R)) (germLift Q A R X t) =
      germLift Q (germSubTy N f A) (germSubTy N (germWk2 N f A) R) (germSubTy N f X) (germSubTm N (germWk N f A) t) := by
  induction f using Quotient.inductionOn with
  | h f =>
  induction A using Quotient.inductionOn with
  | h a =>
  induction R using Quotient.inductionOn with
  | h r =>
  induction X using Quotient.inductionOn with
  | h x =>
  induction t using Quotient.inductionOn with
  | h t =>
  exact F.germ_sound (F.mono (F.inter_mem (F.inter_mem (F.inter_mem (F.germ_exact Hu)
    (F.germ_exact HR)) (F.inter_mem (F.germ_exact Hx) (F.germ_exact Ht)))
    (F.inter_mem (F.inter_mem (F.germ_exact Hf) (F.germ_exact Hr))
    (F.inter_mem (F.inter_mem (F.germ_exact HR') (F.germ_exact Hx'))
      (F.inter_mem (F.germ_exact Ht') (F.inter_mem (F.germ_exact Hf') (F.germ_exact Hr'))))))
    fun _ ⟨⟨⟨e1, e2⟩, e3, e4⟩, ⟨e5, e6⟩, ⟨e7, e8⟩, e9, e10, e11⟩ =>
      subTm_liftPart e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11)

end

end SetFilter

/-! ## The former -/

namespace CwF

open SetFilter

variable {I : Type uI} {C : I → Cat.{u, v}} {N : ∀ i, CwF.{u, v, w} (C i)} {F : SetFilter I}

theorem hr_val {ℓ k : Nat} {X : (Cat.filterCat C F).Obj} (A : (filterCwF N F).Ty ℓ X)
    (R : (filterCwF N F).Ty 0 ((filterCwF N F).ext2 X A)) (f : (filterCwF N F).Tm k
      ((filterCwF N F).ext X A))
    (hr : (filterCwF N F).subTm ((Cat.filterCat C F).comp ((filterCwF N F).p R)
        ((filterCwF N F).proj1 A)) f =
      (filterCwF N F).subTm ((Cat.filterCat C F).comp ((filterCwF N F).p R)
        ((filterCwF N F).proj2 A)) f) :
    germSubTm N (germComp (germP N R.1) (germP N (germWkSelf N A.1))) f.1 =
      germSubTm N (germComp (germP N R.1) (germProj2 N A.1)) f.1 := by
  have h := congrArg Subtype.val hr
  change germSubTm N (germComp (germP N R.1) ((filterCwF N F).proj1 A).1) f.1 =
    germSubTm N (germComp (germP N R.1) ((filterCwF N F).proj2 A).1) f.1 at h
  rwa [proj1_val, proj2_val] at h

theorem hR_val {ℓ : Nat} {X : (Cat.filterCat C F).Obj} (A : (filterCwF N F).Ty ℓ X)
    (R : (filterCwF N F).Ty 0 ((filterCwF N F).ext2 X A)) : germContext _ R.1 = germExt N (germWkSelf N A.1) :=
  R.2.trans (congrArg (germExt N) (wkSelf_val A))

/-- **Quotients of the filter quotient.** -/
def filterQuot (Q : ∀ i, (N i).QuotF) : (filterCwF N F).QuotF where
  Quot A R := ⟨germQuot Q A.1 R.1, (germContext_germQuot (hR_val A R)).trans A.2⟩
  subTy_Quot σ A R := by
    apply Subtype.ext
    show germSubTy N σ.1 (germQuot Q A.1 R.1) =
      germQuot Q (germSubTy N σ.1 A.1) (germSubTy N ((filterCwF N F).wk2 σ A).1 R.1)
    rw [wk2_val]
    exact germSubTy_germQuot (σ.2.2.trans A.2.symm) (hR_val A R)
  mkHom A R := ⟨germMkHom Q A.1 R.1, germSrc_germMkHom (hR_val A R), germTgt_germMkHom⟩
  mkHom_p A R := Subtype.ext (germMkHom_p (hR_val A R))
  sound A R := Subtype.ext (by
    show germComp (germP N R.1) (germComp ((filterCwF N F).proj1 A).1 (germMkHom Q A.1 R.1)) =
      germComp (germP N R.1) (germComp ((filterCwF N F).proj2 A).1 (germMkHom Q A.1 R.1))
    rw [proj1_val, proj2_val]
    exact germSound (hR_val A R))
  lift A R X f hf hr := ⟨germLift Q A.1 R.1 X.1 f.1, germContext_germLift (hR_val A R) (X.2.trans A.2.symm) f.2
    (congrArg Subtype.val hf) (hr_val A R f hr)⟩
  tp_lift A R X f hf hr := Subtype.ext (germTp_germLift (hR_val A R) (X.2.trans A.2.symm) f.2
    (congrArg Subtype.val hf) (hr_val A R f hr))
  lift_mk A R X f hf hr := Subtype.ext (germLift_mk (hR_val A R) (X.2.trans A.2.symm) f.2
    (congrArg Subtype.val hf) (hr_val A R f hr))
  ind A R P h hh := ⟨germInd Q A.1 R.1 P.1 h.1, germContext_germInd (hR_val A R) P.2 h.2
    (congrArg Subtype.val hh)⟩
  tp_ind A R P h hh := Subtype.ext (germTp_germInd (hR_val A R) P.2 h.2 (congrArg Subtype.val hh))
  mkHom_wk σ A R := by
    apply Subtype.ext
    refine (congrArg (germComp _) (reext_comp_val _ _)).trans ?_
    refine (congrArg (germComp _) (wk_val σ _)).trans ?_
    refine Eq.trans ?_ (congrArg (fun w => germComp w (germMkHom Q A.1 R.1)) (wk_val σ A)).symm
    refine Eq.trans ?_ (germMkHom_wk (σ.2.2.trans A.2.symm) (hR_val A R))
    exact congrArg (fun w => germComp (germMkHom Q (germSubTy N σ.1 A.1) (germSubTy N w R.1))
      (germWk N σ.1 (germQuot Q A.1 R.1))) (wk2_val σ A)
  subTm_lift σ A R X f hf hr hf' hr' := by
    apply Subtype.ext
    refine (congrArg (fun w => germSubTm N w _) (reext_comp_val _ _)).trans ?_
    refine (congrArg (fun w => germSubTm N w _) (wk_val σ _)).trans ?_
    have HR' := hR_val _ ((filterCwF N F).subTy ((filterCwF N F).wk2 σ A) R)
    have Ht' := ((filterCwF N F).subTm ((filterCwF N F).wk σ A) f).2
    have Hf' := congrArg Subtype.val hf'
    have Hr' := hr_val _ _ _ hr'
    change germContext _ (germSubTy N ((filterCwF N F).wk2 σ A).1 R.1) = _ at HR'
    change germContext _ (germSubTm N ((filterCwF N F).wk σ A).1 f.1) = _ at Ht'
    change germTp N (germSubTm N ((filterCwF N F).wk σ A).1 f.1) = _ at Hf'
    change germSubTm N (germComp (germP N (germSubTy N ((filterCwF N F).wk2 σ A).1 R.1)) _)
      (germSubTm N ((filterCwF N F).wk σ A).1 f.1) =
      germSubTm N (germComp (germP N (germSubTy N ((filterCwF N F).wk2 σ A).1 R.1)) _)
        (germSubTm N ((filterCwF N F).wk σ A).1 f.1) at Hr'
    rw [wk2_val] at HR' Hr'
    rw [wk_val] at Ht' Hf' Hr'
    refine Eq.trans ?_ (congrArg₂ (fun w w' => germLift Q (germSubTy N σ.1 A.1) (germSubTy N w R.1)
      (germSubTy N σ.1 X.1) (germSubTm N w' f.1)) (wk2_val σ A) (wk_val σ A)).symm
    exact germSubTm_germLift (σ.2.2.trans A.2.symm) (hR_val A R) (X.2.trans A.2.symm) f.2
      (congrArg Subtype.val hf) (hr_val A R f hr) HR'
      (((filterCwF N F).subTy σ X).2.trans ((filterCwF N F).subTy σ A).2.symm) Ht' Hf' Hr'

end CwF

end Cwf
