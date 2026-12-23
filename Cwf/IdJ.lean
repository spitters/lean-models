/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Cwf.Formers2

/-!
# Identity types without reflection

`CwF.IntId` is the identity type of intensional type theory over a natural model, in the based form:
for a term `a : A` over `Γ`, the type `Id A a` over `ext Γ A` (the variable is the second
endpoint), reflexivity, and the eliminator `J` into types of every level, with `β` and naturality.
Nothing makes equal the two endpoints of an inhabited identity type (compare `ExtIdAll.eq_of_id`).

* `ExtId.toIntId`: an identity type with reflection has `J`, when the proofs of a proposition are equal
  (`OmegaF.prop_irrel`). `J` is then a substitution.
* Instances: the set model (`SetCwF.intId`, `Cwf/Instances/IdJ.lean`) and the model of containers
  (`ContF.intId`, `Cwf/Instances/Cont.lean`), which has no identity type with reflection
  (`ContF.no_extId`).

Counterpart: S. Awodey, *Natural models of homotopy type theory*, §2.4, with the based eliminator of
C. Paulin-Mohring (the form of Lean's `Eq.rec`).
-/

namespace Cwf

universe u v w

namespace CwF

variable {C : Cat.{u, v}} (M : CwF.{u, v, w} C)

/-- **Identity types with `J`**, of level `0`, for typed terms, natural in the context. -/
structure IntId where
  /-- `Id A a`: the identity type from `a` to the variable. -/
  Id : {ℓ : Nat} → {Γ : C.Obj} → (A : M.Ty ℓ Γ) → (a : M.Tm ℓ Γ) → M.tp a = A →
    M.Ty 0 (M.ext Γ A)
  subTy_Id : ∀ {ℓ : Nat} {Δ Γ : C.Obj} (σ : C.Hom Δ Γ) (A : M.Ty ℓ Γ) (a : M.Tm ℓ Γ)
    (ha : M.tp a = A) (ha' : M.tp (M.subTm σ a) = M.subTy σ A),
    M.subTy (M.wk σ A) (Id A a ha) = Id (M.subTy σ A) (M.subTm σ a) ha'
  /-- Reflexivity. -/
  refl : {ℓ : Nat} → {Γ : C.Obj} → (A : M.Ty ℓ Γ) → (a : M.Tm ℓ Γ) → M.tp a = A → M.Tm 0 Γ
  tp_refl : ∀ {ℓ : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ) (a : M.Tm ℓ Γ) (ha : M.tp a = A),
    M.tp (refl A a ha) = M.subTy (M.sec a ha) (Id A a ha)
  subTm_refl : ∀ {ℓ : Nat} {Δ Γ : C.Obj} (σ : C.Hom Δ Γ) (A : M.Ty ℓ Γ) (a : M.Tm ℓ Γ)
    (ha : M.tp a = A) (ha' : M.tp (M.subTm σ a) = M.subTy σ A),
    M.subTm σ (refl A a ha) = refl (M.subTy σ A) (M.subTm σ a) ha'
  /-- **The eliminator**, into a family of any level over the endpoint and the proof. -/
  J : {ℓ k : Nat} → {Γ : C.Obj} → (A : M.Ty ℓ Γ) → (a : M.Tm ℓ Γ) → (ha : M.tp a = A) →
    (P : M.Ty k (M.ext (M.ext Γ A) (Id A a ha))) → (d : M.Tm k Γ) →
    M.tp d = M.subTy (M.pair (M.sec a ha) (refl A a ha) (tp_refl A a ha)) P →
    M.Tm k (M.ext (M.ext Γ A) (Id A a ha))
  tp_J : ∀ {ℓ k : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ) (a : M.Tm ℓ Γ) (ha : M.tp a = A)
    (P : M.Ty k (M.ext (M.ext Γ A) (Id A a ha))) (d : M.Tm k Γ)
    (hd : M.tp d = M.subTy (M.pair (M.sec a ha) (refl A a ha) (tp_refl A a ha)) P),
    M.tp (J A a ha P d hd) = P
  /-- `β`: at the endpoint `a` and `refl`, the eliminator is the given term. -/
  J_refl : ∀ {ℓ k : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ) (a : M.Tm ℓ Γ) (ha : M.tp a = A)
    (P : M.Ty k (M.ext (M.ext Γ A) (Id A a ha))) (d : M.Tm k Γ)
    (hd : M.tp d = M.subTy (M.pair (M.sec a ha) (refl A a ha) (tp_refl A a ha)) P),
    M.subTm (M.pair (M.sec a ha) (refl A a ha) (tp_refl A a ha)) (J A a ha P d hd) = d
  /-- The eliminator is natural. -/
  subTm_J : ∀ {ℓ k : Nat} {Δ Γ : C.Obj} (σ : C.Hom Δ Γ) (A : M.Ty ℓ Γ) (a : M.Tm ℓ Γ)
    (ha : M.tp a = A) (ha' : M.tp (M.subTm σ a) = M.subTy σ A)
    (P : M.Ty k (M.ext (M.ext Γ A) (Id A a ha))) (d : M.Tm k Γ)
    (hd : M.tp d = M.subTy (M.pair (M.sec a ha) (refl A a ha) (tp_refl A a ha)) P)
    (hd' : M.tp (M.subTm σ d) =
      M.subTy (M.pair (M.sec (M.subTm σ a) ha') (refl _ _ ha') (tp_refl _ _ ha'))
        (M.subTy (C.comp (M.reext (subTy_Id σ A a ha ha').symm)
          (M.wk (M.wk σ A) (Id A a ha))) P)),
    M.subTm (C.comp (M.reext (subTy_Id σ A a ha ha').symm) (M.wk (M.wk σ A) (Id A a ha)))
        (J A a ha P d hd) =
      J (M.subTy σ A) (M.subTm σ a) ha' _ (M.subTm σ d) hd'

namespace IntId

variable {M} (I : M.IntId)

/-- The identity type of two terms. -/
def Id₂ {ℓ : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ) (a b : M.Tm ℓ Γ) (ha : M.tp a = A)
    (hb : M.tp b = A) : M.Ty 0 Γ :=
  M.subTy (M.sec b hb) (I.Id A a ha)

/-- The identity type of two terms is natural. -/
theorem subTy_Id₂ {ℓ : Nat} {Δ Γ : C.Obj} (σ : C.Hom Δ Γ) (A : M.Ty ℓ Γ) (a b : M.Tm ℓ Γ)
    (ha : M.tp a = A) (hb : M.tp b = A) (ha' : M.tp (M.subTm σ a) = M.subTy σ A)
    (hb' : M.tp (M.subTm σ b) = M.subTy σ A) :
    M.subTy σ (I.Id₂ A a b ha hb) = I.Id₂ (M.subTy σ A) (M.subTm σ a) (M.subTm σ b) ha' hb' := by
  rw [Id₂, Id₂, ← M.subTy_comp, ← M.sec_wk σ b hb hb', M.subTy_comp, I.subTy_Id σ A a ha ha']

/-- **Transport**: along a proof of the identity of `a` and `b`, a term of `P a` gives one of
`P b`. Without reflection it need not be the same term. -/
def transport {ℓ k : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ) (a b : M.Tm ℓ Γ) (ha : M.tp a = A)
    (hb : M.tp b = A) (e : M.Tm 0 Γ) (he : M.tp e = I.Id₂ A a b ha hb) (P : M.Ty k (M.ext Γ A))
    (d : M.Tm k Γ) (hd : M.tp d = M.subTy (M.sec a ha) P) : M.Tm k Γ :=
  M.subTm (M.pair (M.sec b hb) e he)
    (I.J A a ha (M.subTy (M.p (I.Id A a ha)) P) d (by rw [← M.subTy_comp, M.p_pair, hd]))

theorem tp_transport {ℓ k : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ) (a b : M.Tm ℓ Γ) (ha : M.tp a = A)
    (hb : M.tp b = A) (e : M.Tm 0 Γ) (he : M.tp e = I.Id₂ A a b ha hb) (P : M.Ty k (M.ext Γ A))
    (d : M.Tm k Γ) (hd : M.tp d = M.subTy (M.sec a ha) P) :
    M.tp (I.transport A a b ha hb e he P d hd) = M.subTy (M.sec b hb) P := by
  rw [transport, M.tp_subTm, I.tp_J, ← M.subTy_comp]
  exact congrArg (fun f => M.subTy f P) (M.p_pair (M.sec b hb) e he)

end IntId

/-! ## From an identity type with reflection -/

namespace ExtId

variable {M} (I : M.ExtId) (O : M.OmegaF)

/-- The identity type from `a` to the variable. -/
def idToVar {ℓ : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ) (a : M.Tm ℓ Γ) (ha : M.tp a = A) :
    M.Ty 0 (M.ext Γ A) :=
  I.Id (M.subTy (M.p A) A) (M.subTm (M.p A) a) (M.q A) (by rw [M.tp_subTm, ha]) (M.tp_q A)

theorem Id_congr {ℓ : Nat} {Γ : C.Obj} {A A' : M.Ty ℓ Γ} {a a' b b' : M.Tm ℓ Γ} (eA : A = A')
    (ea : a = a') (eb : b = b') (ha : M.tp a = A) (hb : M.tp b = A) (ha' : M.tp a' = A')
    (hb' : M.tp b' = A') : I.Id A a b ha hb = I.Id A' a' b' ha' hb' := by
  subst eA ea eb
  rfl

theorem subTy_idToVar {ℓ : Nat} {Δ Γ : C.Obj} (σ : C.Hom Δ Γ) (A : M.Ty ℓ Γ) (a : M.Tm ℓ Γ)
    (ha : M.tp a = A) (ha' : M.tp (M.subTm σ a) = M.subTy σ A) :
    M.subTy (M.wk σ A) (I.idToVar A a ha) = I.idToVar (M.subTy σ A) (M.subTm σ a) ha' := by
  rw [idToVar, I.subTy_Id _ _ _ _ _ _ (by rw [M.tp_subTm, M.tp_subTm, ha]) (by rw [M.tp_subTm, M.tp_q])]
  exact I.Id_congr (by rw [← M.subTy_comp, M.wk_p, M.subTy_comp])
    (by rw [← M.subTm_comp, M.wk_p, M.subTm_comp]) (M.wk_q σ A) _ _ _ _

theorem tp_refl_idToVar {ℓ : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ) (a : M.Tm ℓ Γ) (ha : M.tp a = A) :
    M.tp (I.refl A a ha) = M.subTy (M.sec a ha) (I.idToVar A a ha) := by
  rw [I.tp_refl, idToVar, I.subTy_Id _ _ _ _ _ _
    (by rw [← M.subTm_comp, M.sec_p, M.subTm_id, ← M.subTy_comp, M.sec_p, M.subTy_id, ha])
    (by rw [M.sec_q, ← M.subTy_comp, M.sec_p, M.subTy_id, ha])]
  exact I.Id_congr (by rw [← M.subTy_comp, M.sec_p, M.subTy_id])
    (by rw [← M.subTm_comp, M.sec_p, M.subTm_id]) (M.sec_q a ha).symm _ _ _ _

/-- The context of an endpoint and a proof projects to `Γ`. -/
abbrev projBase {ℓ : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ) (a : M.Tm ℓ Γ) (ha : M.tp a = A) :
    C.Hom (M.ext (M.ext Γ A) (I.idToVar A a ha)) Γ :=
  C.comp (M.p (I.idToVar A a ha)) (M.p A)

include O in
/-- **With reflection, the context of an endpoint and a proof is `Γ`**: the projection to `Γ`
followed by the reflexivity morphism is the identity. (The other composite is the identity by the
equations of `pair` and `sec`.) -/
theorem projBase_refl {ℓ : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ) (a : M.Tm ℓ Γ) (ha : M.tp a = A) :
    C.comp (I.projBase A a ha) (M.pair (M.sec a ha) (I.refl A a ha) (I.tp_refl_idToVar A a ha)) =
      C.id _ := by
  have e : M.subTm (M.p (I.idToVar A a ha)) (M.subTm (M.p A) a) =
      M.subTm (M.p (I.idToVar A a ha)) (M.q A) := by
    refine I.eq_of_id (M.subTy (M.p _) (M.subTy (M.p A) A)) _ _ (M.q (I.idToVar A a ha))
      (by rw [M.tp_subTm, M.tp_subTm, ha]) (by rw [M.tp_subTm, M.tp_q]) ?_
    rw [M.tp_q, idToVar, I.subTy_Id]
  have h₁ : C.comp (I.projBase A a ha) (M.sec a ha) = M.p (I.idToVar A a ha) := by
    apply M.hom_ext
    · rw [C.assoc, M.sec_p, C.comp_id]
    · rw [M.subTm_comp, M.sec_q, M.subTm_comp, e]
  apply M.hom_ext
  · rw [C.assoc, M.p_pair, h₁, C.id_comp]
  · rw [M.subTm_comp, M.q_pair, M.subTm_id]
    apply O.prop_irrel
    rw [M.tp_subTm, I.tp_refl_idToVar, ← M.subTy_comp, h₁, M.tp_q]

/-- **An identity type with reflection has `J`**, when proofs of a proposition are equal. -/
def toIntId : M.IntId where
  Id := I.idToVar
  subTy_Id := I.subTy_idToVar
  refl := I.refl
  tp_refl := I.tp_refl_idToVar
  subTm_refl σ A a ha ha' := O.prop_irrel _ _ (by
    rw [M.tp_subTm, I.tp_refl, I.tp_refl, I.subTy_Id])
  J A a ha _ d _ := M.subTm (I.projBase A a ha) d
  tp_J A a ha P d hd := by
    rw [M.tp_subTm, hd, ← M.subTy_comp, I.projBase_refl O, M.subTy_id]
  J_refl A a ha P d hd := by
    rw [← M.subTm_comp, ← C.assoc, M.p_pair, M.sec_p, M.subTm_id]
  subTm_J σ A a ha ha' P d hd hd' := by
    rw [← M.subTm_comp, ← M.subTm_comp]
    congr 1
    rw [C.assoc, ← C.assoc (M.wk _ _), M.wk_p, C.assoc, M.wk_p, ← C.assoc, ← C.assoc, M.reext_p]

end ExtId

end CwF

end Cwf
