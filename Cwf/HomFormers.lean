/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Cwf.Hom2
import Cwf.Bool

/-!
# Preservation of the formers by a morphism of natural models

For a morphism of natural models `f : M.Hom N` and a former on each side, `f` preserves the
former **on the nose**: `Hom.PresUniv`, `Hom.PresPi`, `Hom.PresSig`, `Hom.PresId`,
`Hom.PresEmpty`, `Hom.PresBool`, `Hom.PresQuot`. A type over an extended context is carried
across by the inverse comparison `extInv`, a relation by the comparison of two-variable contexts
`extInv2` (`Cwf/Hom2.lean`). Each is preserved by the identity (`PresPi.id`, …) and by
composition (`PresPi.comp`, …), so a morphism of models with a chosen list of formers is a
`CwF.Hom` with the corresponding list of these propositions, and composes.

These are the strict preservation of the structure of a category with families (Dybjer, *Internal
type theory*) over a morphism that preserves context extension up to isomorphism (Clairambault
and Dybjer, MSCS 2014).
-/

namespace Cwf

open Cat

universe u₁ v₁ u₂ v₂ u₃ v₃ w₁ w₂ w₃

/-! ## Congruence lemmas -/

namespace CwF.SigF

variable {C : Cat.{u₁, v₁}} {M : CwF.{u₁, v₁, w₁} C} (S : M.SigF)

theorem fst_congr {ℓ ℓ' : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ) {B B' : M.Ty ℓ' (M.ext Γ A)}
    (e : B = B') (s : M.Tm (max 1 (max ℓ ℓ')) Γ) (h : M.tp s = S.Sig A B)
    (h' : M.tp s = S.Sig A B') : S.fst A B s h = S.fst A B' s h' := by
  subst e
  rfl

theorem snd_congr {ℓ ℓ' : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ) {B B' : M.Ty ℓ' (M.ext Γ A)}
    (e : B = B') (s : M.Tm (max 1 (max ℓ ℓ')) Γ) (h : M.tp s = S.Sig A B)
    (h' : M.tp s = S.Sig A B') : S.snd A B s h = S.snd A B' s h' := by
  subst e
  rfl

end CwF.SigF

namespace CwF

section Two

variable {C : Cat.{u₁, v₁}} {D : Cat.{u₂, v₂}} {M : CwF.{u₁, v₁, w₁} C}
  {N : CwF.{u₂, v₂, w₂} D}

/-- The morphisms between the extensions by equal types compose. -/
theorem reext_trans {ℓ : Nat} {Γ : C.Obj} {X Y Z : M.Ty ℓ Γ} (a : X = Y) (b : Y = Z) :
    C.comp (M.reext a) (M.reext b) = M.reext (a.trans b) := by
  subst a b
  rw [M.reext_rfl, C.id_comp]

/-- The quotient map along an equation of relations. -/
theorem QuotF.mkHom_reext (Q : M.QuotF) {ℓ : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ)
    {R R' : M.Ty 0 (M.ext2 Γ A)} (e : R = R') {Z : M.Ty (max 1 ℓ) Γ} (h : Q.Quot A R = Z)
    (h' : Q.Quot A R' = Z) :
    C.comp (Q.mkHom A R) (M.reext h) = C.comp (Q.mkHom A R') (M.reext h') := by
  subst e
  rfl

/-- The inverse comparison followed by the image of `reext`. -/
theorem Hom.extInv_reext (f : M.Hom N) {ℓ : Nat} {Γ : C.Obj} {X Y : M.Ty ℓ Γ} (e : X = Y) :
    D.comp (f.extInv X) (f.F.map (M.reext e)) =
      D.comp (N.reext (congrArg f.ty e)) (f.extInv Y) := by
  subst e
  rw [M.reext_rfl, f.F.map_id, D.comp_id, N.reext_rfl, D.id_comp]

/-- The image of the first projection of two-variable contexts. -/
theorem Hom.extInv2_proj1 (f : M.Hom N) {ℓ : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ) :
    D.comp (f.extInv2 A) (f.F.map (M.proj1 A)) = D.comp (N.proj1 (f.ty A)) (f.extInv A) :=
  f.extInv2_p A

/-- The image of the second projection of two-variable contexts. -/
theorem Hom.extInv2_proj2 (f : M.Hom N) {ℓ : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ) :
    D.comp (f.extInv2 A) (f.F.map (M.proj2 A)) = D.comp (N.proj2 (f.ty A)) (f.extInv A) := by
  have key : D.comp (D.comp (f.extInv2 A) (f.F.map (M.proj2 A))) (f.toPreHom.cmp A) =
      N.proj2 (f.ty A) := by
    apply N.hom_ext
    · rw [D.assoc, PreHom.cmp_p, D.assoc, ← f.F.map_comp, CwF.proj2, M.p_pair, f.F.map_comp,
        ← D.assoc, f.extInv2_p, D.assoc, Hom.extInv_p, CwF.proj2, N.p_pair]
    · rw [N.subTm_comp, PreHom.cmp_q, N.subTm_comp, ← f.tm_sub, CwF.proj2, M.q_pair,
        f.extInv2_q, CwF.proj2, N.q_pair]
  rw [← key, D.assoc, f.cmp_extInv, D.comp_id]

/-- **A morphism carries the respect of a relation** to the image relation and function. -/
theorem Hom.resp_map (f : M.Hom N) {ℓ k : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ)
    (R : M.Ty 0 (M.ext2 Γ A)) (g : M.Tm k (M.ext Γ A))
    (hr : M.subTm (C.comp (M.p R) (M.proj1 A)) g = M.subTm (C.comp (M.p R) (M.proj2 A)) g) :
    N.subTm (D.comp (N.p (N.subTy (f.extInv2 A) (f.ty R))) (N.proj1 (f.ty A)))
        (N.subTm (f.extInv A) (f.tm g)) =
      N.subTm (D.comp (N.p (N.subTy (f.extInv2 A) (f.ty R))) (N.proj2 (f.ty A)))
        (N.subTm (f.extInv A) (f.tm g)) := by
  have key : ∀ (π : C.Hom (M.ext2 Γ A) (M.ext Γ A))
      (π' : D.Hom (N.ext2 (f.F.obj Γ) (f.ty A)) (N.ext (f.F.obj Γ) (f.ty A))),
      D.comp (f.extInv2 A) (f.F.map π) = D.comp π' (f.extInv A) →
      N.subTm (D.comp (N.p (N.subTy (f.extInv2 A) (f.ty R))) π')
        (N.subTm (f.extInv A) (f.tm g)) =
      N.subTm (D.comp (N.wk (f.extInv2 A) (f.ty R)) (f.extInv R))
        (f.tm (M.subTm (C.comp (M.p R) π) g)) := by
    intro π π' hπ
    rw [f.tm_sub, ← N.subTm_comp, ← N.subTm_comp]
    congr 1
    rw [f.F.map_comp, D.assoc, D.assoc, ← D.assoc (f.extInv R), Hom.extInv_p,
      ← D.assoc (N.wk _ _), N.wk_p, D.assoc, hπ]
  rw [key _ _ (f.extInv2_proj1 A), key _ _ (f.extInv2_proj2 A), hr]

/-- `Quot.lift` along equations of the relation, the codomain and the function. -/
theorem QuotF.lift_reext (Q : M.QuotF) {ℓ k : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ)
    {R₁ R₂ : M.Ty 0 (M.ext2 Γ A)} (e : R₁ = R₂) (h : Q.Quot A R₂ = Q.Quot A R₁)
    {X X' : M.Ty k Γ} (eX : X = X') {g g' : M.Tm k (M.ext Γ A)} (eg : g = g')
    (hg : M.tp g = M.subTy (M.p A) X)
    (hr : M.subTm (C.comp (M.p R₁) (M.proj1 A)) g = M.subTm (C.comp (M.p R₁) (M.proj2 A)) g)
    (hg' : M.tp g' = M.subTy (M.p A) X')
    (hr' : M.subTm (C.comp (M.p R₂) (M.proj1 A)) g' =
      M.subTm (C.comp (M.p R₂) (M.proj2 A)) g') :
    M.subTm (M.reext h) (Q.lift A R₁ X g hg hr) = Q.lift A R₂ X' g' hg' hr' := by
  subst e eX eg
  rw [M.reext_rfl, M.subTm_id]

/-! ## The preservation of each former -/

namespace Hom

variable (f : M.Hom N)

/-- `f` preserves the universes and their codes. -/
structure PresUniv (VM : M.Univ) (VN : N.Univ) : Prop where
  ty_U : ∀ (ℓ : Nat) (Γ : C.Obj), f.ty (VM.U ℓ Γ) = VN.U ℓ (f.F.obj Γ)
  tm_code : ∀ {ℓ : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ), f.tm (VM.code A) = VN.code (f.ty A)

/-- `f` preserves `Π`-types and `λ`. -/
structure PresPi {r : Nat → Nat → Nat} (PM : M.PiF r) (PN : N.PiF r) : Prop where
  ty_Pi : ∀ {ℓ ℓ' : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ) (B : M.Ty ℓ' (M.ext Γ A)),
    f.ty (PM.Pi A B) = PN.Pi (f.ty A) (N.subTy (f.extInv A) (f.ty B))
  tm_lam : ∀ {ℓ ℓ' : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ) (b : M.Tm ℓ' (M.ext Γ A)),
    f.tm (PM.lam A b) = PN.lam (f.ty A) (N.subTm (f.extInv A) (f.tm b))

/-- `f` preserves `Σ`-types and the projections. -/
structure PresSig (SM : M.SigF) (SN : N.SigF) : Prop where
  ty_Sig : ∀ {ℓ ℓ' : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ) (B : M.Ty ℓ' (M.ext Γ A)),
    f.ty (SM.Sig A B) = SN.Sig (f.ty A) (N.subTy (f.extInv A) (f.ty B))
  tm_fst : ∀ {ℓ ℓ' : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ) (B : M.Ty ℓ' (M.ext Γ A))
    (s : M.Tm (max 1 (max ℓ ℓ')) Γ) (hs : M.tp s = SM.Sig A B)
    (hs' : N.tp (f.tm s) = SN.Sig (f.ty A) (N.subTy (f.extInv A) (f.ty B))),
    f.tm (SM.fst A B s hs) = SN.fst (f.ty A) (N.subTy (f.extInv A) (f.ty B)) (f.tm s) hs'
  tm_snd : ∀ {ℓ ℓ' : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ) (B : M.Ty ℓ' (M.ext Γ A))
    (s : M.Tm (max 1 (max ℓ ℓ')) Γ) (hs : M.tp s = SM.Sig A B)
    (hs' : N.tp (f.tm s) = SN.Sig (f.ty A) (N.subTy (f.extInv A) (f.ty B))),
    f.tm (SM.snd A B s hs) = SN.snd (f.ty A) (N.subTy (f.extInv A) (f.ty B)) (f.tm s) hs'

/-- `f` preserves identity types. -/
structure PresId (IM : M.ExtIdAll) (IN : N.ExtIdAll) : Prop where
  ty_Id : ∀ {ℓ : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ) (a b : M.Tm ℓ Γ),
    f.ty (IM.Id A a b) = IN.Id (f.ty A) (f.tm a) (f.tm b)

/-- `f` preserves the empty proposition. -/
structure PresEmpty (EM : M.EmptyF) (EN : N.EmptyF) : Prop where
  ty_Empty : ∀ Γ : C.Obj, f.ty (EM.Empty Γ) = EN.Empty (f.F.obj Γ)

/-- `f` preserves the type of two elements and its elements. The elimination is then preserved by
its `η` law. -/
structure PresBool (BM : M.BoolF) (BN : N.BoolF) : Prop where
  ty_B : ∀ Γ : C.Obj, f.ty (BM.B Γ) = BN.B (f.F.obj Γ)
  tm_tt : ∀ Γ : C.Obj, f.tm (BM.tt Γ) = BN.tt (f.F.obj Γ)
  tm_ff : ∀ Γ : C.Obj, f.tm (BM.ff Γ) = BN.ff (f.F.obj Γ)

/-- `f` preserves quotients, the quotient map and `lift` (through the comparisons). -/
structure PresQuot (QM : M.QuotF) (QN : N.QuotF) : Prop where
  ty_Quot : ∀ {ℓ : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ) (R : M.Ty 0 (M.ext2 Γ A)),
    f.ty (QM.Quot A R) = QN.Quot (f.ty A) (N.subTy (f.extInv2 A) (f.ty R))
  map_mkHom : ∀ {ℓ : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ) (R : M.Ty 0 (M.ext2 Γ A)),
    D.comp (f.extInv A) (f.F.map (QM.mkHom A R)) =
      D.comp (QN.mkHom (f.ty A) (N.subTy (f.extInv2 A) (f.ty R)))
        (D.comp (N.reext (ty_Quot A R).symm) (f.extInv (QM.Quot A R)))
  map_lift : ∀ {ℓ k : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ) (R : M.Ty 0 (M.ext2 Γ A))
    (X : M.Ty k Γ) (g : M.Tm k (M.ext Γ A)) (hg : M.tp g = M.subTy (M.p A) X)
    (hr : M.subTm (C.comp (M.p R) (M.proj1 A)) g = M.subTm (C.comp (M.p R) (M.proj2 A)) g)
    (hg' : N.tp (N.subTm (f.extInv A) (f.tm g)) = N.subTy (N.p (f.ty A)) (f.ty X)),
    N.subTm (D.comp (N.reext (ty_Quot A R).symm) (f.extInv (QM.Quot A R)))
        (f.tm (QM.lift A R X g hg hr)) =
      QN.lift (f.ty A) (N.subTy (f.extInv2 A) (f.ty R)) (f.ty X)
        (N.subTm (f.extInv A) (f.tm g)) hg' (f.resp_map A R g hr)

variable {f}

/-- The image of a lifted function, through the inverse comparison. -/
theorem PresQuot.tm_lift {QM : M.QuotF} {QN : N.QuotF} (h : f.PresQuot QM QN) {ℓ k : Nat}
    {Γ : C.Obj} (A : M.Ty ℓ Γ) (R : M.Ty 0 (M.ext2 Γ A)) (X : M.Ty k Γ) (g : M.Tm k (M.ext Γ A))
    (hg : M.tp g = M.subTy (M.p A) X)
    (hr : M.subTm (C.comp (M.p R) (M.proj1 A)) g = M.subTm (C.comp (M.p R) (M.proj2 A)) g)
    (hg' : N.tp (N.subTm (f.extInv A) (f.tm g)) = N.subTy (N.p (f.ty A)) (f.ty X)) :
    N.subTm (f.extInv (QM.Quot A R)) (f.tm (QM.lift A R X g hg hr)) =
      N.subTm (N.reext (h.ty_Quot A R))
        (QN.lift (f.ty A) (N.subTy (f.extInv2 A) (f.ty R)) (f.ty X)
          (N.subTm (f.extInv A) (f.tm g)) hg' (f.resp_map A R g hr)) := by
  rw [← h.map_lift A R X g hg hr hg', ← N.subTm_comp, ← D.assoc, reext_trans, N.reext_rfl,
    D.id_comp]

end Hom

end Two

/-! ## Identities -/

namespace Hom

section Id

variable {C : Cat.{u₁, v₁}} {M : CwF.{u₁, v₁, w₁} C}

theorem PresUniv.id (V : M.Univ) : (Hom.id M).PresUniv V V := ⟨fun _ _ => rfl, fun _ => rfl⟩

theorem PresPi.id {r : Nat → Nat → Nat} (P : M.PiF r) : (Hom.id M).PresPi P P where
  ty_Pi A B := by
    show P.Pi A B = P.Pi A (M.subTy (C.id _) B)
    rw [M.subTy_id]
  tm_lam A b := by
    show P.lam A b = P.lam A (M.subTm (C.id _) b)
    rw [M.subTm_id]

theorem PresSig.id (S : M.SigF) : (Hom.id M).PresSig S S where
  ty_Sig A B := by
    show S.Sig A B = S.Sig A (M.subTy (C.id _) B)
    rw [M.subTy_id]
  tm_fst A B s hs hs' := S.fst_congr A (M.subTy_id B).symm s hs hs'
  tm_snd A B s hs hs' := S.snd_congr A (M.subTy_id B).symm s hs hs'

theorem PresId.id (I : M.ExtIdAll) : (Hom.id M).PresId I I := ⟨fun _ _ _ => rfl⟩

theorem PresEmpty.id (E : M.EmptyF) : (Hom.id M).PresEmpty E E := ⟨fun _ => rfl⟩

theorem PresBool.id (Bo : M.BoolF) : (Hom.id M).PresBool Bo Bo :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem PresQuot.id (Q : M.QuotF) : (Hom.id M).PresQuot Q Q where
  ty_Quot A R := by
    show Q.Quot A R = Q.Quot A (M.subTy ((Hom.id M).extInv2 A) R)
    rw [Hom.extInv2_id, M.subTy_id]
  map_mkHom A R := by
    show C.comp (C.id _) (Q.mkHom A R) =
      C.comp (Q.mkHom A _) (C.comp (M.reext _) (C.id _))
    rw [C.id_comp, C.comp_id]
    refine (C.comp_id _).symm.trans ?_
    rw [← M.reext_rfl (Q.Quot A R)]
    exact Q.mkHom_reext A (by rw [Hom.extInv2_id, M.subTy_id]) _ _
  map_lift A R X g hg hr hg' := by
    refine (congrArg (fun σ => M.subTm σ (Q.lift A R X g hg hr)) (C.comp_id _)).trans ?_
    exact Q.lift_reext A (by rw [Hom.extInv2_id, M.subTy_id]) _ rfl (M.subTm_id g).symm _ _ _ _

end Id

/-! ## Composition -/

section Comp

variable {C : Cat.{u₁, v₁}} {D : Cat.{u₂, v₂}} {E : Cat.{u₃, v₃}} {M : CwF.{u₁, v₁, w₁} C}
  {N : CwF.{u₂, v₂, w₂} D} {K : CwF.{u₃, v₃, w₃} E} {f : M.Hom N} {g : N.Hom K}

theorem PresUniv.comp {VM : M.Univ} {VN : N.Univ} {VK : K.Univ} (hf : f.PresUniv VM VN)
    (hg : g.PresUniv VN VK) : (f.comp g).PresUniv VM VK where
  ty_U ℓ Γ := by
    show g.ty (f.ty _) = _
    rw [hf.ty_U, hg.ty_U]
  tm_code A := by
    show g.tm (f.tm _) = _
    rw [hf.tm_code, hg.tm_code]

theorem PresPi.comp {r : Nat → Nat → Nat} {PM : M.PiF r} {PN : N.PiF r} {PK : K.PiF r}
    (hf : f.PresPi PM PN) (hg : g.PresPi PN PK) : (f.comp g).PresPi PM PK where
  ty_Pi A B := by
    show g.ty (f.ty _) = _
    rw [hf.ty_Pi, hg.ty_Pi, g.ty_sub, ← K.subTy_comp]
  tm_lam A b := by
    show g.tm (f.tm _) = _
    rw [hf.tm_lam, hg.tm_lam, g.tm_sub, ← K.subTm_comp]

theorem PresSig.comp {SM : M.SigF} {SN : N.SigF} {SK : K.SigF} (hf : f.PresSig SM SN)
    (hg : g.PresSig SN SK) : (f.comp g).PresSig SM SK where
  ty_Sig A B := by
    show g.ty (f.ty _) = _
    rw [hf.ty_Sig, hg.ty_Sig, g.ty_sub, ← K.subTy_comp]
  tm_fst A B s hs hs' := by
    show g.tm (f.tm _) = _
    have h1 : N.tp (f.tm s) = SN.Sig (f.ty A) (N.subTy (f.extInv A) (f.ty B)) := by
      rw [f.tp_tm, hs, hf.ty_Sig]
    have h3 : K.tp (g.tm (f.tm s)) = SK.Sig (g.ty (f.ty A))
        (K.subTy (g.extInv (f.ty A)) (g.ty (N.subTy (f.extInv A) (f.ty B)))) := by
      rw [g.tp_tm, h1, hg.ty_Sig]
    rw [hf.tm_fst A B s hs h1, hg.tm_fst _ _ _ h1 h3]
    refine SK.fst_congr _ ?_ _ h3 hs'
    rw [g.ty_sub, ← K.subTy_comp]
  tm_snd A B s hs hs' := by
    show g.tm (f.tm _) = _
    have h1 : N.tp (f.tm s) = SN.Sig (f.ty A) (N.subTy (f.extInv A) (f.ty B)) := by
      rw [f.tp_tm, hs, hf.ty_Sig]
    have h3 : K.tp (g.tm (f.tm s)) = SK.Sig (g.ty (f.ty A))
        (K.subTy (g.extInv (f.ty A)) (g.ty (N.subTy (f.extInv A) (f.ty B)))) := by
      rw [g.tp_tm, h1, hg.ty_Sig]
    rw [hf.tm_snd A B s hs h1, hg.tm_snd _ _ _ h1 h3]
    refine SK.snd_congr _ ?_ _ h3 hs'
    rw [g.ty_sub, ← K.subTy_comp]

theorem PresId.comp {IM : M.ExtIdAll} {IN : N.ExtIdAll} {IK : K.ExtIdAll} (hf : f.PresId IM IN)
    (hg : g.PresId IN IK) : (f.comp g).PresId IM IK where
  ty_Id A a b := by
    show g.ty (f.ty _) = _
    rw [hf.ty_Id, hg.ty_Id]

theorem PresEmpty.comp {EM : M.EmptyF} {EN : N.EmptyF} {EK : K.EmptyF} (hf : f.PresEmpty EM EN)
    (hg : g.PresEmpty EN EK) : (f.comp g).PresEmpty EM EK where
  ty_Empty Γ := by
    show g.ty (f.ty _) = _
    rw [hf.ty_Empty, hg.ty_Empty]

theorem PresBool.comp {BM : M.BoolF} {BN : N.BoolF} {BK : K.BoolF} (hf : f.PresBool BM BN)
    (hg : g.PresBool BN BK) : (f.comp g).PresBool BM BK where
  ty_B Γ := by
    show g.ty (f.ty _) = _
    rw [hf.ty_B, hg.ty_B]
  tm_tt Γ := by
    show g.tm (f.tm _) = _
    rw [hf.tm_tt, hg.tm_tt]
  tm_ff Γ := by
    show g.tm (f.tm _) = _
    rw [hf.tm_ff, hg.tm_ff]

theorem PresQuot.comp {QM : M.QuotF} {QN : N.QuotF} {QK : K.QuotF} (hf : f.PresQuot QM QN)
    (hg : g.PresQuot QN QK) : (f.comp g).PresQuot QM QK where
  ty_Quot A R := by
    show g.ty (f.ty _) = _
    rw [hf.ty_Quot, hg.ty_Quot, g.ty_sub, ← K.subTy_comp, ← Hom.extInv2_comp]
  map_mkHom A R := by
    show E.comp (E.comp (g.extInv (f.ty A)) (g.F.map (f.extInv A)))
        (g.F.map (f.F.map (QM.mkHom A R))) = _
    rw [E.assoc, ← g.F.map_comp, hf.map_mkHom, g.F.map_comp, g.F.map_comp,
      ← E.assoc, hg.map_mkHom, E.assoc, E.assoc, ← E.assoc (g.extInv _),
      Hom.extInv_reext, E.assoc, ← E.assoc (K.reext _) (K.reext _),
      reext_trans, ← E.assoc, QK.mkHom_reext _ (by
        rw [g.ty_sub, ← K.subTy_comp, ← Hom.extInv2_comp]) _ _]
    exact E.assoc _ _ _
  map_lift A R X g₀ hg₀ hr hg' := by
    have hgN : N.tp (N.subTm (f.extInv A) (f.tm g₀)) = N.subTy (N.p (f.ty A)) (f.ty X) := by
      rw [N.tp_subTm, f.tp_tm, hg₀, f.ty_sub, ← N.subTy_comp, Hom.extInv_p]
    have hgK : K.tp (K.subTm (g.extInv (f.ty A)) (g.tm (N.subTm (f.extInv A) (f.tm g₀)))) =
        K.subTy (K.p (g.ty (f.ty A))) (g.ty (f.ty X)) := by
      rw [K.tp_subTm, g.tp_tm, hgN, g.ty_sub, ← K.subTy_comp, Hom.extInv_p]
    have eR : K.subTy (g.extInv2 (f.ty A)) (g.ty (N.subTy (f.extInv2 A) (f.ty R))) =
        K.subTy ((f.comp g).extInv2 A) (g.ty (f.ty R)) := by
      rw [g.ty_sub, ← K.subTy_comp, ← Hom.extInv2_comp]
    have eg : K.subTm (g.extInv (f.ty A)) (g.tm (N.subTm (f.extInv A) (f.tm g₀))) =
        K.subTm (E.comp (g.extInv (f.ty A)) (g.F.map (f.extInv A))) (g.tm (f.tm g₀)) := by
      rw [g.tm_sub, ← K.subTm_comp]
    have e₁ : QK.Quot (g.ty (f.ty A)) (K.subTy ((f.comp g).extInv2 A) (g.ty (f.ty R))) =
        QK.Quot (g.ty (f.ty A)) (K.subTy (g.extInv2 (f.ty A))
          (g.ty (N.subTy (f.extInv2 A) (f.ty R)))) :=
      congrArg _ eR.symm
    show K.subTm (E.comp (K.reext _) (E.comp (g.extInv (f.ty (QM.Quot A R)))
        (g.F.map (f.extInv (QM.Quot A R))))) (g.tm (f.tm (QM.lift A R X g₀ hg₀ hr))) = _
    conv => lhs; rw [← E.assoc, K.subTm_comp, ← g.tm_sub, hf.tm_lift A R X g₀ hg₀ hr hgN,
      g.tm_sub, ← K.subTm_comp, E.assoc, Hom.extInv_reext, ← E.assoc,
      reext_trans, ← reext_trans e₁ (hg.ty_Quot _ _).symm, E.assoc, K.subTm_comp,
      hg.map_lift (f.ty A) (N.subTy (f.extInv2 A) (f.ty R)) (f.ty X)
        (N.subTm (f.extInv A) (f.tm g₀)) hgN (f.resp_map A R g₀ hr) hgK]
    exact QK.lift_reext _ eR e₁ rfl eg _ _ _ _

end Comp

end Hom

end CwF

end Cwf
