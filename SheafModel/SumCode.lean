/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.SheafificationMap
import SheafModel.UniverseCode

/-!
# The code of a sum

The sum of two codes with descent data `X`, `Y` is `Σ (b : Bool), (b = true → X) × (b = false → Y)`, with the locally constant
Booleans (`sumGeneric`, `descentSum`). It extends to glued codes (`gluedSum`), and the decoding of `gluedSum` is the
sheafification of the decoding of `sumGeneric` (`gluedSumElTo`, `gluedSumElInv`). In a topos this is the sheafification of the
disjoint union (Mac Lane and Moerdijk, *Sheaves in Geometry and Logic*, III.6).
-/

set_option autoImplicit false

namespace SheafModel

universe u

open Sheaf

/-! ## The locally constant Booleans as a code with descent data -/

section Bool

variable (K : BasePreorder.{u}) [Topology K]

/-- The locally constant Booleans over `K`: the associated sheaf of the constant setoid. -/
noncomputable abbrev boolTy : Ty (unit K) :=
  Ty.sheafify (Ty.const (unit K) (Sheaf.Setoid.SmallSetoid.ofEq (ULift.{u} Bool)))

/-- They form a sheaf. -/
noncomputable def boolSheaf_sheaf : (setoidPresheafOf (boolTy K)).IsSheaf :=
  Ty.IsSheaf.toSetoidPresheaf (Ty.IsSheaf.sheafify _)

/-- **The locally constant Booleans as a code with descent data** over the lifted stages. -/
noncomputable def boolDescentCode : Tm (unit (BasePreorder.lift K)) (Ty.descentUniverse (unit (BasePreorder.lift K))) :=
  (setoidPresheafOf (boolTy K)).descentCode (boolSheaf_sheaf K)

/-- The constant `k` at a stage. -/
noncomputable def boolNum (p : K.P) (k : Bool) : (setoidPresheafOf (boolTy K)).V p :=
  plusUnit _ (plusUnit (Ty.const (unit K) (Sheaf.Setoid.SmallSetoid.ofEq (ULift.{u} Bool)))
    (γ := ⟨⟩) ⟨k⟩)

/-- `boolNum` respects the relations. -/
theorem boolNum_R {p q : K.P} (h : K.le q p) (k : Bool) :
    (setoidPresheafOf (boolTy K)).R h (boolNum K p k) (boolNum K q k) :=
  plusUnit_R (h := h) (r := trivial) (plusUnit_R (h := h) (r := trivial) rfl)

/-- The constant `k` as an element of the decoding of the Boolean code. -/
noncomputable def boolEl (k : Bool) : Tm (unit (BasePreorder.lift K)) (ElDescent (boolDescentCode K)) :=
  Tm.isoMap (elcCodeIso (setoidPresheafOf (boolTy K)))
    { V := fun p _ => ⟨boolNum K p.down k⟩
      R := fun {_ _ h _ _} _ => boolNum_R K h k }

end Bool

/-! ## The sum code -/

section Sum

variable {K : BasePreorder.{u}} [Topology K] {Γ : Ctx (BasePreorder.lift K)}

variable (K) in
/-- The Boolean code at a context. -/
noncomputable def boolΓ (Δ : Ctx (BasePreorder.lift K)) : Tm Δ (Ty.descentUniverse Δ) := (boolDescentCode K).sub (toUnit Δ)

variable (K) in
/-- The constant `k` of the Boolean code at a context. -/
noncomputable def boolElΓ (Δ : Ctx (BasePreorder.lift K)) (k : Bool) : Tm Δ (ElDescent (boolΓ K Δ)) :=
  (boolEl K k).sub (toUnit Δ)

/-- The context of a pair of codes. -/
noncomputable abbrev Γ2 (Γ : Ctx (BasePreorder.lift K)) : Ctx (BasePreorder.lift K) := ext Γ (DescentPair Γ)

/-- The first code of the pair. -/
noncomputable def sumX (Γ : Ctx (BasePreorder.lift K)) : Tm (Γ2 Γ) (Ty.descentUniverse (Γ2 Γ)) :=
  Tm.fst (A := Ty.descentUniverse (Γ2 Γ)) (B := (Ty.descentUniverse (Γ2 Γ)).sub (wk _)) (var (DescentPair Γ))

/-- The second code of the pair. -/
noncomputable def sumY (Γ : Ctx (BasePreorder.lift K)) : Tm (Γ2 Γ) (Ty.descentUniverse (Γ2 Γ)) :=
  Tm.snd (A := Ty.descentUniverse (Γ2 Γ)) (B := (Ty.descentUniverse (Γ2 Γ)).sub (wk _)) (var (DescentPair Γ))

variable (K) in
/-- The context of a pair of codes and a Boolean. -/
noncomputable abbrev Γ3 (Γ : Ctx (BasePreorder.lift K)) : Ctx (BasePreorder.lift K) :=
  ext (Γ2 Γ) (ElDescent (boolΓ K (Γ2 Γ)))

variable (K) in
/-- The identity code `b = k` at the context of a pair of codes and a Boolean `b`. -/
noncomputable def sumI (Γ : Ctx (BasePreorder.lift K)) (k : Bool) : Tm (Γ3 K Γ) (Ty.descentUniverse (Γ3 K Γ)) :=
  Tm.descentId ((boolΓ K (Γ2 Γ)).sub (wk _)) (var (ElDescent (boolΓ K (Γ2 Γ))))
    ((boolElΓ K (Γ2 Γ) k).sub (wk _))

variable (K) in
/-- The code `b = true → X`. -/
noncomputable def sumP₁ (Γ : Ctx (BasePreorder.lift K)) : Tm (Γ3 K Γ) (Ty.descentUniverse (Γ3 K Γ)) :=
  Tm.descentPi (Tm.descentCode (sumI K Γ true)) (((sumX Γ).sub (wk _)).sub (wk _))

variable (K) in
/-- The code `b = false → Y`. -/
noncomputable def sumP₂ (Γ : Ctx (BasePreorder.lift K)) : Tm (Γ3 K Γ) (Ty.descentUniverse (Γ3 K Γ)) :=
  Tm.descentPi (Tm.descentCode (sumI K Γ false)) (((sumY Γ).sub (wk _)).sub (wk _))

variable (K) in
/-- The code `(b = true → X) × (b = false → Y)`. -/
noncomputable def sumPr (Γ : Ctx (BasePreorder.lift K)) : Tm (Γ3 K Γ) (Ty.descentUniverse (Γ3 K Γ)) :=
  Tm.descentSigma (sumP₁ K Γ) ((sumP₂ K Γ).sub (wk _))

variable (K) in
/-- **The generic sum code with descent data**, over the context of a pair of codes `X`, `Y`:
`Σ (b : Bool_J) ((b = true → X) × (b = false → Y))`. -/
noncomputable def sumGeneric (Γ : Ctx (BasePreorder.lift K)) :
    Tm (ext Γ (DescentPair Γ)) (Ty.descentUniverse (ext Γ (DescentPair Γ))) :=
  Tm.descentSigma (boolΓ K (Γ2 Γ)) (sumPr K Γ)

/-- The sum of two codes with descent data at a stage. -/
noncomputable def descentSum {p : (BasePreorder.lift K).P} {γ : Γ.V p} (x : (DescentPair Γ).V p γ) :
    (Ty.descentUniverse Γ).V p γ :=
  (sumGeneric K Γ).V p ⟨γ, x⟩

/-- `descentSum` respects the relations. -/
theorem descentSum_R {p q : (BasePreorder.lift K).P} {h : (BasePreorder.lift K).le q p} {γ : Γ.V p} {γ' : Γ.V q}
    (r : Γ.R h γ γ') {x : (DescentPair Γ).V p γ} {y : (DescentPair Γ).V q γ'} (e : (DescentPair Γ).R r x y) :
    (Ty.descentUniverse Γ).R r (descentSum x) (descentSum y) :=
  (sumGeneric K Γ).R (edge r e)

/-- **The sum of two glued codes**: `descentSum` extended through the associated sheaf. -/
noncomputable def gluedSum {p : (BasePreorder.lift K).P} {γ : Γ.V p}
    (x : (Ty.prod (Ty.sheafUniverse Γ) (Ty.sheafUniverse Γ)).V p γ) : (Ty.sheafUniverse Γ).V p γ :=
  gluedOp₂ (fun _ _ x => descentSum x) (fun r _ _ e => descentSum_R r e) x

/-- `gluedSum` respects the relations. -/
theorem gluedSum_R {p q : (BasePreorder.lift K).P} {h : (BasePreorder.lift K).le q p} {γ : Γ.V p} {γ' : Γ.V q}
    (r : Γ.R h γ γ') {x : (Ty.prod (Ty.sheafUniverse Γ) (Ty.sheafUniverse Γ)).V p γ}
    {y : (Ty.prod (Ty.sheafUniverse Γ) (Ty.sheafUniverse Γ)).V q γ'} (e : (Ty.prod (Ty.sheafUniverse Γ) (Ty.sheafUniverse Γ)).R r x y) :
    (Ty.sheafUniverse Γ).R r (gluedSum x) (gluedSum y) :=
  gluedOp₂_R (fun _ _ x => descentSum x) (fun r _ _ e => descentSum_R r e) r e

/-! ## The decoding of the sum of two glued codes, first layer -/

/-- The fibre of the generic decoding at the sum code is the decoding of the generic sum code. -/
noncomputable def sumElTo (p : (BasePreorder.lift K).P) (γ : Γ.V p) (a : (DescentPair Γ).V p γ)
    (z : (ElGeneric Γ).V p ⟨γ, descentSum a⟩) : (ElDescent (sumGeneric K Γ)).V p ⟨γ, a⟩ := z

/-- The decoding of the generic sum code as the fibre of the generic decoding at the sum code. -/
noncomputable def sumElInv (p : (BasePreorder.lift K).P) (γ : Γ.V p) (a : (DescentPair Γ).V p γ)
    (z : (ElDescent (sumGeneric K Γ)).V p ⟨γ, a⟩) : (ElGeneric Γ).V p ⟨γ, descentSum a⟩ := z

/-- **The decoding of the sum of two glued codes**, as the dependent associated sheaf of the
decoding of the generic sum code at the pair. -/
noncomputable def gluedSumElTo {p : (BasePreorder.lift K).P} {γ : Γ.V p}
    (x : (Ty.prod (Ty.sheafUniverse Γ) (Ty.sheafUniverse Γ)).V p γ)
    (z : (Ty.sheafDep (ElGeneric Γ)).V p ⟨γ, gluedSum x⟩) :
    (Ty.sheafDep (ElDescent (sumGeneric K Γ))).V p ⟨γ, Ty.sheafifyProdIso.inv p γ x⟩ :=
  sheafDepUnmap (A := DescentPair Γ) (A' := Ty.descentUniverse Γ) (fun _ _ a => descentSum a)
    (fun r _ _ e => descentSum_R r e) (B := ElDescent (sumGeneric K Γ)) (B' := ElGeneric Γ) sumElTo
    (fun _ _ _ _ _ _ e => e) z

/-- The inverse of `gluedSumElTo`. -/
noncomputable def gluedSumElInv {p : (BasePreorder.lift K).P} {γ : Γ.V p}
    (x : (Ty.prod (Ty.sheafUniverse Γ) (Ty.sheafUniverse Γ)).V p γ)
    (z : (Ty.sheafDep (ElDescent (sumGeneric K Γ))).V p ⟨γ, Ty.sheafifyProdIso.inv p γ x⟩) :
    (Ty.sheafDep (ElGeneric Γ)).V p ⟨γ, gluedSum x⟩ :=
  sheafDepMap (A := DescentPair Γ) (A' := Ty.descentUniverse Γ) (fun _ _ a => descentSum a)
    (fun r _ _ e => descentSum_R r e) (B := ElDescent (sumGeneric K Γ)) (B' := ElGeneric Γ) sumElInv
    (fun _ _ _ _ _ _ e => e) z

/-- An inverse law, up to the relation. -/
theorem gluedSumElTo_inv {p : (BasePreorder.lift K).P} {γ : Γ.V p}
    (x : (Ty.prod (Ty.sheafUniverse Γ) (Ty.sheafUniverse Γ)).V p γ)
    (z : (Ty.sheafDep (ElDescent (sumGeneric K Γ))).V p ⟨γ, Ty.sheafifyProdIso.inv p γ x⟩) :
    (Ty.sheafDep (ElDescent (sumGeneric K Γ))).R
      (edge (Γ.R_refl p γ) ((Ty.sheafify (DescentPair Γ)).R_refl p γ _))
      (gluedSumElTo x (gluedSumElInv x z)) z :=
  sheafDepUnmap_map (A := DescentPair Γ) (A' := Ty.descentUniverse Γ) (fun _ _ a => descentSum a)
    (fun r _ _ e => descentSum_R r e) (B := ElDescent (sumGeneric K Γ)) (B' := ElGeneric Γ) sumElInv
    (fun _ _ _ _ _ _ e => e) sumElTo (fun _ _ _ _ _ _ e => e)
    (fun p γ a x => (ElDescent (sumGeneric K Γ)).R_refl p ⟨γ, a⟩ x) z

/-- An inverse law, up to the relation. -/
theorem gluedSumElInv_to {p : (BasePreorder.lift K).P} {γ : Γ.V p}
    (x : (Ty.prod (Ty.sheafUniverse Γ) (Ty.sheafUniverse Γ)).V p γ)
    (z : (Ty.sheafDep (ElGeneric Γ)).V p ⟨γ, gluedSum x⟩) :
    (Ty.sheafDep (ElGeneric Γ)).R (edge (Γ.R_refl p γ) ((Ty.sheafUniverse Γ).R_refl p γ (gluedSum x)))
      (gluedSumElInv x (gluedSumElTo x z)) z :=
  sheafDepMap_unmap (A := DescentPair Γ) (A' := Ty.descentUniverse Γ) (fun _ _ a => descentSum a)
    (fun r _ _ e => descentSum_R r e) (B := ElDescent (sumGeneric K Γ)) (B' := ElGeneric Γ) sumElInv
    (fun _ _ _ _ _ _ e => e) sumElTo (fun _ _ _ _ _ _ e => e)
    (fun p γ a y => (ElGeneric Γ).R_refl p ⟨γ, descentSum a⟩ y) z

end Sum

end SheafModel
