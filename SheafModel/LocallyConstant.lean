/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.LevelCover

/-!
# Locally constant sheaves

`constSheaf K X` is the sheafification of the constant presheaf `X`, the sheaf of the locally constant functions into `X`. It has
a glued code of level `1` (`constCode`). Every element is, at the members of its composite cover, a constant
(`constCase_spec`), and the constant is data. For `X = ℕ` this is the natural numbers object.
-/

set_option autoImplicit false

namespace SheafModel

universe u v w x₀

open Sheaf

/-! ## An element of a sheafification at the members of its composite cover -/

section Mem

variable {K : BasePreorder.{u}} [Topology K] {Γ : Ctx K} {A : Ty Γ}

/-- The composite cover of an element of a sheafification. -/
def sheafCover {p : K.P} {γ : Γ.V p} (F : (Ty.sheafify A).V p γ) : Cover K p :=
  Cover.bind F.C fun q h m => (F.x q h m (Γ.res h γ) (Γ.res_R h γ)).C

/-- **The value of an element of a sheafification at a member of its composite cover**: an element
of `A` whose unit of the unit the element is related to. -/
structure SheafMember {p : K.P} {γ : Γ.V p} (F : (Ty.sheafify A).V p γ) (t : K.P) (ht : K.le t p) :
    Type u where
  a : A.V t (Γ.res ht γ)
  eF : (Ty.sheafify A).R (Γ.res_R ht γ) F (plusUnit (Ty.plus A) (plusUnit A a))

/-- The value at a member (the non-dependent form of `sheafDep_mem`). -/
def sheaf_mem {p : K.P} {γ : Γ.V p} (F : (Ty.sheafify A).V p γ) (t : K.P) (ht : K.le t p)
    (mw : (sheafCover F).C t ht) : SheafMember F t ht := by
  obtain ⟨w, hw⟩ := mw
  cases w with
  | leaf => exact hw.elim
  | node q m w =>
    have hq : K.le q p := hw.hq
    have k : K.le t q := hw.k
    let m' : F.C.C q hq := ⟨m, hw.hm⟩
    let G := F.x q hq m' (Γ.res hq γ) (Γ.res_R hq γ)
    have eG : (Ty.sheafify A).R (Γ.res_R hq γ) F (plusUnit (Ty.plus A) G) :=
      ⟨Sieve.top q, Sieve.top_dense q, fun t' k' _ mF _ γt rt =>
        (Ty.plus A).R_func (F.c q t' hq k' m' mF (Γ.res hq γ) γt (Γ.res_R hq γ) rt)
          ((Ty.plus A).res_R rt _)⟩
    let w' : G.C.C t k := ⟨w, hw.hw⟩
    let a := G.x t k w' (Γ.res k (Γ.res hq γ)) (Γ.res_R k _)
    have ea : (Ty.plus A).R (Γ.res_R k (Γ.res hq γ)) G (plusUnit A a) :=
      ⟨Sieve.top t, Sieve.top_dense t, fun t' k' _ mF _ γt rt =>
        A.R_func (G.c t t' k k' w' mF (Γ.res k (Γ.res hq γ)) γt (Γ.res_R k _) rt)
          (A.res_R rt _)⟩
    have E : Γ.R (K.refl t) (Γ.res k (Γ.res hq γ)) (Γ.res ht γ) :=
      Γ.R_func (Γ.R_trans (Γ.res_R hq γ) (Γ.res_R k (Γ.res hq γ))) (Γ.res_R ht γ)
    have eE : A.R E a (A.res E a) := A.res_R E a
    have eE2 : (Ty.plus A).R E (plusUnit A a) (plusUnit A (A.res E a)) := plusUnit_R eE
    have f₁ := plusUnit_R (A := Ty.plus A) (r := Γ.res_R k (Γ.res hq γ)) ea
    have f₂ := plusUnit_R (A := Ty.plus A) (r := E) eE2
    exact ⟨A.res E a, (Ty.sheafify A).R_trans (r₁ := Γ.res_R hq γ)
      (r₂ := Γ.R_trans (Γ.res_R k (Γ.res hq γ)) E) eG
      ((Ty.sheafify A).R_trans (r₁ := Γ.res_R k (Γ.res hq γ)) (r₂ := E) f₁ f₂)⟩

end Mem

/-! ## The natural numbers of the sheaf model -/

section Sheaf

variable {K : BasePreorder.{0}} [Topology K]

variable (X : Type)

variable (K) in
/-- The locally constant `X`-valued functions: the sheafification of the constant presheaf. -/
noncomputable abbrev constTy : Ty (unit K) :=
  Ty.sheafify (Ty.const (unit K) (Sheaf.Setoid.SmallSetoid.ofEq X))

variable (K) in
/-- The locally constant `X`-valued functions, as a setoid presheaf. -/
noncomputable abbrev constSheaf : SetoidPresheaf.{0, 0} K := setoidPresheafOf (constTy K X)

variable (K) in
/-- They form a sheaf. -/
noncomputable def constSheaf_sheaf : (constSheaf K X).IsSheaf :=
  Ty.IsSheaf.toSetoidPresheaf (Ty.IsSheaf.sheafify _)

variable {X}

/-- The constant `k` at a stage. -/
noncomputable def constantSection (p : K.P) (k : X) : (constSheaf K X).V p :=
  plusUnit _ (plusUnit (Ty.const (unit K) (Sheaf.Setoid.SmallSetoid.ofEq X)) (γ := ⟨⟩) k)

theorem constantSection_R {p q : K.P} (h : K.le q p) (k : X) :
    (constSheaf K X).R h (constantSection p k) (constantSection q k) :=
  plusUnit_R (h := h) (r := trivial) (plusUnit_R (h := h) (r := trivial) rfl)

variable (K X) in
/-- The glued code of the locally constant `X`-valued functions, at level `1`. -/
noncomputable abbrev constCode : Tm (unit (BasePreorder.lift K)) (Ty.sheafUniverse (unit (BasePreorder.lift K))) :=
  (constSheaf K X).gluedCode (constSheaf_sheaf K X)

/-- An element of the code is related to the constant of the value of its decoding at a member of
the composite cover. -/
theorem constCase_spec {p q : K.P} (x : (gluedLevel₁.{0} K).Tm.V p)
    (hx : (gluedLevel₁.{0} K).Ty.R (K.refl p) ((gluedLevel₁.{0} K).tp.map p x)
      ((constCode K X).V ⟨p⟩ ⟨⟩))
    (h : K.le q p)
    (d : SheafMember (((constSheaf K X).gluedCodeIso (constSheaf_sheaf K X)).to ⟨p⟩ ⟨⟩
        (castU (X := constSheaf K X) (hX := constSheaf_sheaf K X) x hx)).down q h) :
    (gluedLevel₁.{0} K).Tm.R h x ⟨(constCode K X).V ⟨q⟩ ⟨⟩,
      ((constSheaf K X).gluedCodeIso (constSheaf_sheaf K X)).inv ⟨q⟩ ⟨⟩ ⟨constantSection q d.a⟩⟩ := by
  have r₁ := (elGluedCode (BasePreorder.lift K)).res_R
    (edgeU (X := constSheaf K X) (hX := constSheaf_sheaf K X) x hx) x.2
  have r₂ := ((constSheaf K X).gluedCodeIso (constSheaf_sheaf K X)).inv_to ⟨p⟩ ⟨⟩
    (castU (X := constSheaf K X) (hX := constSheaf_sheaf K X) x hx)
  have r₃ := ((constSheaf K X).gluedCodeIso (constSheaf_sheaf K X)).inv_R (h := h) (γ := ⟨⟩) (γ' := ⟨⟩)
    trivial (y := ⟨constantSection q d.a⟩) d.eF
  have r₄ := (ElSheaf (constCode K X)).R_trans (r₁ := trivial) (r₂ := trivial)
    ((ElSheaf (constCode K X)).R_symm r₂) r₃
  have r₅ : (elGluedCode (BasePreorder.lift K)).R (h := h) (γ := ⟨⟨⟩, (constCode K X).V ⟨p⟩ ⟨⟩⟩)
      (γ' := ⟨⟨⟩, (constCode K X).V ⟨q⟩ ⟨⟩⟩) ⟨trivial, (constCode K X).R (h := h) trivial⟩
      (castU (X := constSheaf K X) (hX := constSheaf_sheaf K X) x hx)
      (((constSheaf K X).gluedCodeIso (constSheaf_sheaf K X)).inv ⟨q⟩ ⟨⟩ ⟨constantSection q d.a⟩) := r₄
  have c : (Ty.sheafUniverse (unit (BasePreorder.lift K))).R (h := h) (γ := ⟨⟩) (γ' := ⟨⟩) trivial x.1
      ((constCode K X).V ⟨q⟩ ⟨⟩) :=
    (Ty.sheafUniverse (unit (BasePreorder.lift K))).R_trans (h := (BasePreorder.lift K).refl ⟨p⟩) (r₁ := trivial)
      (r₂ := trivial) hx ((constCode K X).R (h := h) trivial)
  exact ⟨c, (elGluedCode (BasePreorder.lift K)).R_trans r₁ r₅⟩

end Sheaf

end SheafModel
