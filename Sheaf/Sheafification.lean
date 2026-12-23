/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Sheaf.Plus
import Sheaf.PresheafNat

/-!
# Sheafification

The sheafification `Ty.sheafify A` is the plus construction applied twice; it is a sheaf (`Ty.IsSheaf.sheafify`), with the
unit `Tm.sheafEta`.

* `Tm.sheafInd`: a section over `Ty.sheafify A` of a sheaf that depends on `Ty.sheafify A` is given by its values on the
  units. `Tm.sheafInd_eta` is the computation rule and `Tm.sheafInd_unique` the uniqueness. So sheafification is a modality
  in the sense of E. Rijke, M. Shulman and B. Spitters, *Modalities in homotopy type theory*, 2020.
* `Tm.natSheafInd`: the eliminator of the sheafified natural numbers `Ty.natSheaf` into sheaves, with its computation rules
  `Tm.natSheafInd_zero` and `Tm.natSheafInd_succ`.
-/

set_option autoImplicit false

universe u

namespace Sheaf

open Sheaf.Setoid (Proof SmallSetoid)

variable {K : BasePreorder.{u}} [Topology K] {Γ : Ctx K}

/-! ## The eliminator of the plus construction -/

section PlusInd

variable {A : Ty Γ} (B : Ty (ext Γ (Ty.plus A))) (hB : B.IsSheaf)
  (f : Tm (ext Γ A) (B.sub (liftEta A)))

/-- The edge from the unit of a value of a family to a restriction of the family. -/
theorem plusIndEdge {p q : K.P} {h : K.le q p} {γ : Γ.V p} (F : PlusEl A p γ) (m : F.C.C q h)
    (x' : (ext Γ (Ty.plus A)).V q) (e : (ext Γ (Ty.plus A)).R h ⟨γ, F⟩ x') :
    (ext Γ (Ty.plus A)).R (K.refl q) ⟨x'.1, plusUnit A (F.x q h m x'.1 e.fst)⟩ x' :=
  ⟨Γ.R_refl q x'.1,
    (Ty.plus A).R_func (r₁ := e.fst) (r₂ := e.fst) (plusR_eta_of_mem e.fst F m) e.snd⟩

/-- The family of values of `f` on a family, transported to the restrictions of the family. -/
def plusIndFam (p : K.P) (γ : Γ.V p) (F : PlusEl A p γ) :
    Fam B (Γ := ext Γ (Ty.plus A)) ⟨γ, F⟩ F.C :=
  fun q h m x' e => B.res (plusIndEdge F m x' e) (f.V q ⟨x'.1, F.x q h m x'.1 e.fst⟩)

theorem plusIndFam_compat (p : K.P) (γ : Γ.V p) (F : PlusEl A p γ) :
    Fam.Compat (plusIndFam B f p γ F) :=
  fun q s h h' m m' x' x'' e e' =>
    B.R_trans (B.R_trans (B.R_symm (B.res_R _ _))
      (f.R (edge e'.fst (F.c q s h h' m m' x'.1 x''.1 e.fst e'.fst)))) (B.res_R _ _)

/-- The eliminator of the plus construction into a sheaf family. -/
def Tm.plusInd : Tm (ext Γ (Ty.plus A)) B where
  V := fun p x => hB.glue p x x.2.C (plusIndFam B f p x.1 x.2) (plusIndFam_compat B f p x.1 x.2)
  R := fun {p q h x y} e => by
    obtain ⟨T, hT, HT⟩ := e.snd
    refine hB.separated.R_of e (Sieve.and (Sieve.and (Cover.res h x.2.C).sieve y.2.C.sieve) T)
      (((Cover.sieve_dense _).and (Cover.sieve_dense _)).and hT) ?_
    intro t k mT x' et b₁ b₂ hb₁ hb₂
    obtain ⟨⟨⟨mF⟩, ⟨mG⟩⟩, mt⟩ := mT
    have a₁ := hB.glue_amalg p x x.2.C _ (plusIndFam_compat B f p x.1 x.2) t (K.trans k h) mF x'
      ((ext Γ (Ty.plus A)).R_trans e et)
    have a₂ := hB.glue_amalg q y y.2.C _ (plusIndFam_compat B f q y.1 y.2) t k mG x' et
    have fv := f.R (edge (Γ.R_refl t x'.1) (HT t k mt mF mG x'.1 et.fst))
    exact B.R_trans (B.R_trans (B.R_func hb₁ a₁)
      (B.R_trans (B.R_trans (B.R_symm (B.res_R _ _)) fv) (B.res_R _ _))) (B.R_func a₂ hb₂)

/-- The computation rule: on units the eliminator is `f`, as an identity of the model. -/
def Tm.plusInd_eta : Tm (ext Γ A) (Ty.id ((Tm.plusInd B hB f).sub (liftEta A)) f) where
  V := fun _ x => ⟨⟨B.R_symm (hB.amalg_unique _ _ fun _ _ _ _ e =>
    B.R_trans (f.R (edge e.fst (A.res_R e.fst x.2))) (B.res_R _ _))⟩⟩
  R := fun _ => trivial

/-- Uniqueness: a section that agrees with `f` on units is the eliminator, as an identity of the
model. -/
def Tm.plusInd_unique (g : Tm (ext Γ (Ty.plus A)) B)
    (e : Tm (ext Γ A) (Ty.id (g.sub (liftEta A)) f)) :
    Tm (ext Γ (Ty.plus A)) (Ty.id g (Tm.plusInd B hB f)) where
  V := fun _ x => ⟨⟨hB.amalg_unique _ _ fun q h m x' ex =>
    B.R_trans (B.R_trans (g.R (edge ex.fst (plusR_eta_of_mem ex.fst x.2 m)))
      (e.V q ⟨x'.1, x.2.x q h m x'.1 ex.fst⟩).down.down) (B.res_R _ _)⟩⟩
  R := fun _ => trivial

end PlusInd

/-! ## The associated sheaf -/

section Sheafify

variable {A : Ty Γ}

/-- The associated sheaf: the plus construction applied twice. -/
def Ty.sheafify (A : Ty Γ) : Ty Γ := Ty.plus (Ty.plus A)

/-- The associated sheaf is a sheaf. -/
def Ty.IsSheaf.sheafify (A : Ty Γ) : (Ty.sheafify A).IsSheaf :=
  Ty.IsSheaf.plus Ty.plus_separated

/-- The unit of the associated sheaf on the last variable. -/
def liftEta2 (A : Ty Γ) : Hom (ext Γ A) (ext Γ (Ty.sheafify A)) :=
  (liftEta (Ty.plus A)).comp (liftEta A)

/-- The unit of the associated sheaf on terms. -/
def Tm.sheafEta (a : Tm Γ A) : Tm Γ (Ty.sheafify A) := Tm.plusEta (Tm.plusEta a)

variable (B : Ty (ext Γ (Ty.sheafify A))) (hB : B.IsSheaf)
  (f : Tm (ext Γ A) (B.sub (liftEta2 A)))

/-- The eliminator of the associated sheaf into a sheaf family. -/
def Tm.sheafInd : Tm (ext Γ (Ty.sheafify A)) B :=
  Tm.plusInd (A := Ty.plus A) B hB
    (Tm.plusInd (A := A) (B.sub (liftEta (Ty.plus A))) (hB.sub _) f)

/-- The computation rule, as an identity of the model. -/
def Tm.sheafInd_eta : Tm (ext Γ A) (Ty.id ((Tm.sheafInd B hB f).sub (liftEta2 A)) f) :=
  Tm.idTrans (b := (Tm.plusInd (A := A) (B.sub (liftEta (Ty.plus A))) (hB.sub _) f).sub
      (liftEta A))
    ((Tm.plusInd_eta (A := Ty.plus A) B hB
      (Tm.plusInd (A := A) (B.sub (liftEta (Ty.plus A))) (hB.sub _) f)).sub (liftEta A))
    (Tm.plusInd_eta (A := A) (B.sub (liftEta (Ty.plus A))) (hB.sub _) f)

/-- Uniqueness, as an identity of the model. -/
def Tm.sheafInd_unique (g : Tm (ext Γ (Ty.sheafify A)) B)
    (e : Tm (ext Γ A) (Ty.id (g.sub (liftEta2 A)) f)) :
    Tm (ext Γ (Ty.sheafify A)) (Ty.id g (Tm.sheafInd B hB f)) :=
  Tm.plusInd_unique (A := Ty.plus A) B hB _ g
    (Tm.plusInd_unique (A := A) (B.sub (liftEta (Ty.plus A))) (hB.sub _) f
      (g.sub (liftEta (Ty.plus A))) e)

end Sheafify

/-! ## The sheafified natural numbers -/

section NatSh

/-- The sheafified natural numbers. -/
abbrev Ty.natSheaf (Γ : Ctx K) : Ty Γ := Ty.sheafify (Ty.nat Γ)

/-- Zero. -/
def Tm.zeroSheaf : Tm Γ (Ty.natSheaf Γ) := Tm.sheafEta Tm.zero

/-- The unit of the successor of a numeral. -/
def Tm.succSheaf (n : Tm Γ (Ty.nat Γ)) : Tm Γ (Ty.natSheaf Γ) := Tm.sheafEta (Tm.succ n)

variable (C : Ty (ext Γ (Ty.natSheaf Γ))) (hC : C.IsSheaf)
  (z : Tm Γ (C.sub (inst Tm.zeroSheaf)))
  (s : Tm (ext (ext Γ (Ty.nat Γ)) (C.sub (liftEta2 _)))
    ((C.sub (liftEta2 _)).sub (succSub (C.sub (liftEta2 _)))))

/-- The dependent eliminator of the sheafified natural numbers into a sheaf family: recursion on
the numerals, extended along the unit. -/
def Tm.natSheafInd : Tm (ext Γ (Ty.natSheaf Γ)) C :=
  Tm.sheafInd C hC (Tm.natRec (C.sub (liftEta2 _)) z s)

/-- The computation rule at zero, as an identity of the model. -/
def Tm.natSheafInd_zero :
    Tm Γ (Ty.id ((Tm.natSheafInd C hC z s).sub (inst Tm.zeroSheaf)) z) :=
  (Tm.sheafInd_eta C hC (Tm.natRec (C.sub (liftEta2 _)) z s)).sub (inst Tm.zero)

/-- The computation rule at a successor, as an identity of the model. -/
def Tm.natSheafInd_succ (n : Tm Γ (Ty.nat Γ)) :
    Tm Γ (Ty.id ((Tm.natSheafInd C hC z s).sub (inst (Tm.succSheaf n)))
      (s.sub (extend (inst n) ((Tm.natRec (C.sub (liftEta2 _)) z s).sub (inst n))))) :=
  (Tm.sheafInd_eta C hC (Tm.natRec (C.sub (liftEta2 _)) z s)).sub (inst (Tm.succ n))

end NatSh

end Sheaf
