/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.GlueStep
import SheafModel.GlueLiftNat

/-!
# The quotients of two consecutive levels of the sheaf model

The quotient of a code `A` of a level of the sheaf model by a relation `R` is the code `Cd.quot`, whose raw elements
are sections of local elements with gluing nodes (`Sheaf.Glue.LE`) over the raw elements of `A`. The code of the level
above of this quotient (`liftU`) has as raw elements the `ULift` of these sections. The quotient of the level above of
`liftU A` by the relation of the level above of `R` (`StepBase.relB`) has as raw elements the sections of local
elements over the `ULift` of the raw elements of `A`. This file compares the two, on raw elements, by the action of
`ULift.up` and `ULift.down` on the leaves (`LiftTree.liftTree`).

* `QuotLift.qrel_lift`: maps of local values that preserve the domains, the quotienting relations and the relation of
  the underlying types preserve the relation of the raw elements of two quotients (`Sheaf.Glue.QRel`).
* `QuotLift.upS_el`, `upS_rel`, `dnS_el`, `dnS_rel`, `dn_up_rel`, `up_dn_rel`: the two maps on the sections of local
  elements preserve the elements and the relation of the two quotient codes, and are inverse up to the relation, for
  two quotienting relations that hold together.
* `QuotLift.qR_relUp`: the quotienting relation of the relation of the level above holds exactly when the
  quotienting relation of the relation holds at the values.
* `QuotLift.toFun`, `QuotLift.fromFun`: the two Kripke functions; `toEl_hrel`, `fromEl_hrel`: their values at
  related elements of two quotients at two stages are related.
* `quotLift`: the isomorphism in the core of the level above; `quotLift_along`: it is stable along an arrow.
-/

set_option autoImplicit false

universe v u u₁ u₂

namespace SheafModel

open Sheaf Sheaf.Glue

namespace QuotLift

open LiftTree

/-! ## The relation of the raw elements of two quotients, along maps of local values -/

section Gen

variable {K : BasePreorder.{v}} [Topology K] {p p' : K.P} {L₁ : ∀ q, K.le q p → Type (max v u₁)}
  {M₁ : ∀ q, K.le q p → Type (max v u₂)} {L₂ : ∀ q, K.le q p' → Type (max v u₁)}
  {M₂ : ∀ q, K.le q p' → Type (max v u₂)} {φ₁ : ∀ s (k : K.le s p), L₁ s k → M₁ s k}
  {φ₂ : ∀ s (k : K.le s p'), L₂ s k → M₂ s k} {D₁ : QPred.{v, u₁} L₁} {E₁ : QPred.{v, u₂} M₁}
  {R₁ : QEqv.{v, u₁} L₁} {S₁ : QEqv.{v, u₂} M₁} {D₂ : QPred.{v, u₁} L₂} {E₂ : QPred.{v, u₂} M₂}
  {R₂ : QEqv.{v, u₁} L₂} {S₂ : QEqv.{v, u₂} M₂} {ra : QHet.{v, u₁} L₁ L₂} {rb : QHet.{v, u₂} M₁ M₂}

omit [Topology K] in
/-- A map of local values that preserves the domain preserves the hereditary domain. -/
theorem qher_lift (hD : ∀ t k x, D₁ t k x → E₁ t k (secLift φ₁ x)) {t : K.P} {k : K.le t p}
    {x : Sec.{v, u₁} L₁ t k} (d : QHer D₁ t k x) : QHer E₁ t k (secLift φ₁ x) :=
  fun u ku => hD u (K.trans ku k) (rs x ku) (d u ku)

omit [Topology K] in
/-- A map of local values that preserves the domain and the quotienting relation preserves the steps. -/
theorem qstep_lift (hD : ∀ t k x, D₁ t k x → E₁ t k (secLift φ₁ x))
    (hR : ∀ t k x y, R₁ t k x y → S₁ t k (secLift φ₁ x) (secLift φ₁ y)) {t : K.P} {k : K.le t p}
    {x y : Sec.{v, u₁} L₁ t k} (H : QStep D₁ R₁ t k x y) : QStep E₁ S₁ t k (secLift φ₁ x) (secLift φ₁ y) :=
  fun u ku => ⟨hD u (K.trans ku k) (rs x ku) (H u ku).1, hD u (K.trans ku k) (rs y ku) (H u ku).2.1,
    hR u (K.trans ku k) (rs x ku) (rs y ku) (H u ku).2.2⟩

omit [Topology K] in
/-- A map of local values that preserves the domain and the quotienting relation preserves the chains of steps. -/
theorem qcl_lift (hD : ∀ t k x, D₁ t k x → E₁ t k (secLift φ₁ x))
    (hR : ∀ t k x y, R₁ t k x y → S₁ t k (secLift φ₁ x) (secLift φ₁ y)) {t : K.P} {k : K.le t p}
    {x y : Sec.{v, u₁} L₁ t k} (c : QCl (QStep D₁ R₁ t k) x y) :
    QCl (QStep E₁ S₁ t k) (secLift φ₁ x) (secLift φ₁ y) := by
  induction c with
  | base H => exact .base (qstep_lift hD hR H)
  | refl x => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

omit [Topology K] in
/-- **Maps of local values that preserve the domains, the quotienting relations and the relation of the underlying
types preserve the relation of the raw elements of two quotients.** -/
theorem qrel_lift (hD₁ : ∀ t k x, D₁ t k x → E₁ t k (secLift φ₁ x))
    (hR₁ : ∀ t k x y, R₁ t k x y → S₁ t k (secLift φ₁ x) (secLift φ₁ y))
    (hD₂ : ∀ t k x, D₂ t k x → E₂ t k (secLift φ₂ x))
    (hR₂ : ∀ t k x y, R₂ t k x y → S₂ t k (secLift φ₂ x) (secLift φ₂ y))
    (hr : ∀ t k k' x y, ra t k k' x y → rb t k k' (secLift φ₁ x) (secLift φ₂ y)) (t : K.P) (k : K.le t p)
    (k' : K.le t p') (x : Sec.{v, u₁} L₁ t k) (y : Sec.{v, u₁} L₂ t k') (H : QRel D₁ D₂ R₁ R₂ ra t k k' x y) :
    QRel E₁ E₂ S₁ S₂ rb t k k' (secLift φ₁ x) (secLift φ₂ y) :=
  H.elim fun z H => H.elim fun z' H => ⟨secLift φ₁ z, secLift φ₂ z', qcl_lift hD₁ hR₁ H.1, qher_lift hD₁ H.2.1,
    qher_lift hD₂ H.2.2.1, hr t k k' z z' H.2.2.2.1, qcl_lift hD₂ hR₂ H.2.2.2.2⟩

end Gen

variable {K : BasePreorder.{v}} [Topology K] [XE : ExtraBase.{v, u} K]

/-! ## The two quotient codes over a code of the universe -/

section Raw

variable {p p' : K.P}

/-- The local values of the code of the level above of a code, from the local values of the code. -/
@[reducible] def upφ (c : UCode (modelBase.{v, u} K) p) : ∀ s (k : K.le s p), c.L s k → (liftUCode c).L s k :=
  fun _ _ a => ⟨a⟩

/-- The local values of a code, from the local values of its code of the level above. -/
@[reducible] def dnφ (c : UCode (modelBase.{v, u} K) p) : ∀ s (k : K.le s p), (liftUCode c).L s k → c.L s k :=
  fun _ _ a => a.down

/-- The raw element of the code of the level above of a raw element of a code. -/
@[reducible] def upSec (c : UCode (modelBase.{v, u} K) p) {q : K.P} {h : K.le q p} (x : Sec.{v, u} c.L q h) :
    Sec.{v, max v u + 1} (liftUCode c).L q h :=
  secLift.{v, u, max v u + 1} (upφ c) x

/-- The raw element of a code of a raw element of its code of the level above: the values. -/
@[reducible] def dnSec (c : UCode (modelBase.{v, u} K) p) {q : K.P} {h : K.le q p}
    (x : Sec.{v, max v u + 1} (liftUCode c).L q h) : Sec.{v, u} c.L q h :=
  secLift.{v, max v u + 1, u} (dnφ c) x

/-- The section of local elements over the code of the level above, of a section of local elements over a code. -/
@[reducible] def upS (c : UCode (modelBase.{v, u} K) p) {q : K.P} {h : K.le q p}
    (z : Sec.{v, u} (Glue.LE.{v, u} c.L) q h) :
    Sec.{v, max v u + 1} (Glue.LE.{v, max v u + 1} (liftUCode c).L) q h :=
  LiftTree.liftS.{v, u, max v u + 1} (upφ c) z

/-- The section of local elements over a code, of a section of local elements over its code of the level above. -/
@[reducible] def dnS (c : UCode (modelBase.{v, u} K) p) {q : K.P} {h : K.le q p}
    (z : Sec.{v, max v u + 1} (Glue.LE.{v, max v u + 1} (liftUCode c).L) q h) :
    Sec.{v, u} (Glue.LE.{v, u} c.L) q h :=
  LiftTree.liftS.{v, max v u + 1, u} (dnφ c) z

/-- The quotient of a code of the universe of the level by a relation of its raw elements. -/
abbrev QB (c : UCode (modelBase.{v, u} K) p) (Rb : QEqv.{v, u} c.L) :
    Cd (modelBase.{v, u} K) p (Glue.LE.{v, u} c.L) :=
  .quot (fun q h x => Cd.el c.code q h x) c.code Rb

/-- The quotient of the code of the level above of a code by a relation of its raw elements. -/
abbrev QA (c : UCode (modelBase.{v, u} K) p) (Ra : QEqv.{v, max v u + 1} (liftUCode c).L) :
    Cd (nextLevel.{v, u} K).Bs p (Glue.LE.{v, max v u + 1} (liftUCode c).L) :=
  .quot (fun q h x => Cd.el (liftUCode c).code q h x) (liftUCode c).code Ra

variable {c : UCode (modelBase.{v, u} K) p} {c₁ : UCode (modelBase.{v, u} K) p'} {Rb : QEqv.{v, u} c.L}
  {Ra : QEqv.{v, max v u + 1} (liftUCode c).L} {Rb₁ : QEqv.{v, u} c₁.L}
  {Ra₁ : QEqv.{v, max v u + 1} (liftUCode c₁).L}
  (hR : ∀ t k x y, Ra t k x y ↔ Rb t k (dnSec c x) (dnSec c y))
  (hR₁ : ∀ t k x y, Ra₁ t k x y ↔ Rb₁ t k (dnSec c₁ x) (dnSec c₁ y))

include hR hR₁ in
/-- The relation of the raw elements of the two quotients of the level, at the raw elements of the level above. -/
theorem up_qrel (t : K.P) (k : K.le t p) (k' : K.le t p') (x : Sec.{v, u} c.L t k) (y : Sec.{v, u} c₁.L t k')
    (H : QRel (fun q h x => Cd.el c.code q h x) (fun q h x => Cd.el c₁.code q h x) Rb Rb₁
      (fun t k k' => Cd.rel c.code c₁.code t k k') t k k' x y) :
    QRel (fun q h x => Cd.el (liftUCode c).code q h x) (fun q h x => Cd.el (liftUCode c₁).code q h x) Ra Ra₁
      (fun t k k' => Cd.rel (liftUCode c).code (liftUCode c₁).code t k k') t k k' (upSec c x) (upSec c₁ y) :=
  qrel_lift.{v, u, max v u + 1} (φ₁ := upφ c) (φ₂ := upφ c₁) (fun _ _ _ d => d)
    (fun t k x y r => (hR t k (upSec c x) (upSec c y)).2 r) (fun _ _ _ d => d)
    (fun t k x y r => (hR₁ t k (upSec c₁ x) (upSec c₁ y)).2 r) (fun _ _ _ _ _ r => r) t k k' x y H

include hR hR₁ in
/-- The relation of the raw elements of the two quotients of the level above, at the values. -/
theorem dn_qrel (t : K.P) (k : K.le t p) (k' : K.le t p') (x : Sec.{v, max v u + 1} (liftUCode c).L t k)
    (y : Sec.{v, max v u + 1} (liftUCode c₁).L t k')
    (H : QRel (fun q h x => Cd.el (liftUCode c).code q h x) (fun q h x => Cd.el (liftUCode c₁).code q h x) Ra Ra₁
      (fun t k k' => Cd.rel (liftUCode c).code (liftUCode c₁).code t k k') t k k' x y) :
    QRel (fun q h x => Cd.el c.code q h x) (fun q h x => Cd.el c₁.code q h x) Rb Rb₁
      (fun t k k' => Cd.rel c.code c₁.code t k k') t k k' (dnSec c x) (dnSec c₁ y) :=
  qrel_lift.{v, max v u + 1, u} (φ₁ := dnφ c) (φ₂ := dnφ c₁) (fun _ _ _ d => d)
    (fun t k x y r => (hR t k x y).1 r) (fun _ _ _ d => d) (fun t k x y r => (hR₁ t k x y).1 r)
    (fun _ _ _ _ _ r => r) t k k' x y H

variable {q : K.P} {h : K.le q p} {h' : K.le q p'}

include hR in
/-- The map to the level above sends the elements of the quotient to elements of the quotient. -/
theorem upS_el {z : Sec.{v, u} (Glue.LE.{v, u} c.L) q h} (H : Cd.el (QB c Rb) q h z) :
    Cd.el (QA c Ra) q h (upS c z) :=
  elS_liftTree.{v, u, max v u + 1} (φ := upφ c) (E := QHer (fun q h x => Cd.el c.code q h x))
    (E' := QHer (fun q h x => Cd.el (liftUCode c).code q h x))
    (fun _ _ _ d => qher_lift.{v, u, max v u + 1} (φ₁ := upφ c) (fun _ _ _ d => d) d) (up_qrel hR hR) H

include hR hR₁ in
/-- The map to the level above sends related elements of two quotients to related elements. -/
theorem upS_rel {z : Sec.{v, u} (Glue.LE.{v, u} c.L) q h} {z' : Sec.{v, u} (Glue.LE.{v, u} c₁.L) q h'}
    (H : Cd.rel (QB c Rb) (QB c₁ Rb₁) q h h' z z') :
    Cd.rel (QA c Ra) (QA c₁ Ra₁) q h h' (upS c z) (upS c₁ z') :=
  SR_liftTree.{v, u, max v u + 1} (φ₁ := upφ c) (φ₂ := upφ c₁) (up_qrel hR hR₁) H

include hR in
/-- The map from the level above sends the elements of the quotient to elements of the quotient. -/
theorem dnS_el {z : Sec.{v, max v u + 1} (Glue.LE.{v, max v u + 1} (liftUCode c).L) q h}
    (H : Cd.el (QA c Ra) q h z) : Cd.el (QB c Rb) q h (dnS c z) :=
  elS_liftTree.{v, max v u + 1, u} (φ := dnφ c) (E := QHer (fun q h x => Cd.el (liftUCode c).code q h x))
    (E' := QHer (fun q h x => Cd.el c.code q h x))
    (fun _ _ _ d => qher_lift.{v, max v u + 1, u} (φ₁ := dnφ c) (fun _ _ _ d => d) d) (dn_qrel hR hR) H

include hR hR₁ in
/-- The map from the level above sends related elements of two quotients to related elements. -/
theorem dnS_rel {z : Sec.{v, max v u + 1} (Glue.LE.{v, max v u + 1} (liftUCode c).L) q h}
    {z' : Sec.{v, max v u + 1} (Glue.LE.{v, max v u + 1} (liftUCode c₁).L) q h'}
    (H : Cd.rel (QA c Ra) (QA c₁ Ra₁) q h h' z z') :
    Cd.rel (QB c Rb) (QB c₁ Rb₁) q h h' (dnS c z) (dnS c₁ z') :=
  SR_liftTree.{v, max v u + 1, u} (φ₁ := dnφ c) (φ₂ := dnφ c₁) (dn_qrel hR hR₁) H

/-- The image of a section in the level above and back is related to every section the section is related to. -/
theorem dn_up_rel {z : Sec.{v, u} (Glue.LE.{v, u} c.L) q h} {z' : Sec.{v, u} (Glue.LE.{v, u} c₁.L) q h'}
    (H : Cd.rel (QB c Rb) (QB c₁ Rb₁) q h h' z z') :
    Cd.rel (QB c Rb) (QB c₁ Rb₁) q h h' (dnS c (upS c z)) z' :=
  Loc.mono (fun _ _ G t kt =>
    ⟨NR_liftTree_inv.{v, u, max v u + 1} (φ₁ := upφ c) (ψ₁ := dnφ c) (fun _ _ _ _ _ A => A) _ _ t _ _ (G t kt).1,
      NR_liftTree_inv.{v, u, max v u + 1} (φ₁ := upφ c) (ψ₁ := dnφ c) (fun _ _ _ _ _ A => A) _ _ t _ _
        (G t kt).2⟩) H

/-- The image of a section of the level above in the level and back is related to every section the section is
related to. -/
theorem up_dn_rel {z : Sec.{v, max v u + 1} (Glue.LE.{v, max v u + 1} (liftUCode c).L) q h}
    {z' : Sec.{v, max v u + 1} (Glue.LE.{v, max v u + 1} (liftUCode c₁).L) q h'}
    (H : Cd.rel (QA c Ra) (QA c₁ Ra₁) q h h' z z') :
    Cd.rel (QA c Ra) (QA c₁ Ra₁) q h h' (upS c (dnS c z)) z' :=
  Loc.mono (fun _ _ G t kt =>
    ⟨NR_liftTree_inv.{v, max v u + 1, u} (φ₁ := dnφ c) (ψ₁ := upφ c) (fun _ _ _ _ _ A => A) _ _ t _ _ (G t kt).1,
      NR_liftTree_inv.{v, max v u + 1, u} (φ₁ := dnφ c) (ψ₁ := upφ c) (fun _ _ _ _ _ A => A) _ _ t _ _
        (G t kt).2⟩) H

end Raw

/-! ## The quotienting relations of the two levels -/

section Model

variable (Goal : Prop) (hG : ∀ p : K.P, Bot p → Goal) {p : K.P} {ℓ : Nat}
  (A : GU (modelLevelE.{v, u} K) p (ℓ + 1)) (R : KripkeRelation (modelCoreE.{v, u} K) A)

/-- The relation of the level above of a relation of the level, on the code of the level above. -/
abbrev relUp : KripkeRelation (nextCore.{v, u} K) (liftU A) :=
  (rawStep.{v, u} K Goal hG).relB R

/-- The values of the cast of an element of the restriction of the code of the level above, to the code of the level
above of the restriction, are related to the values of the element. -/
theorem liftDownEl_cast_hrel {q : K.P} (h : K.le q p) (X : GEl ((liftU A).code.res h)) :
    HRel (A.code.res h).top (A.code.res h).top q (K.refl q) (K.refl q)
      (liftDownEl (A := A.res h) (((nextCore.{v, u} K).S q).cast (liftU_res h A) X)).val
      (dnSec (A.code.res h).top X.val) :=
  (hrel_liftUCode (A.code.res h).top (A.code.res h).top (K.refl q) (K.refl q) _ _).1
    (HRel.symm ((related_iff (A := (liftU A).res h) (B := liftU (A.res h)) X
      (((nextCore.{v, u} K).S q).cast (liftU_res h A) X)).1 (Related.cast (liftU_res h A) X)))

/-- The element of the level of the cast of a raw element of the code of the level above is related to the cast of
the values of the raw element. -/
theorem dn_ofRaw {q : K.P} (h : K.le q p) {t : K.P} (k : K.le t q)
    (x : Sec.{v, max v u + 1} (liftUCode (A.code.res h).top).L t k)
    (dx : Cd.el (liftUCode (A.code.res h).top).code t k x) :
    Related (glueSetoid (modelLevelE.{v, u} K) t) (A := A.res (K.trans k h)) (B := A.res (K.trans k h))
      (liftDownEl (A := A.res (K.trans k h)) (((nextCore.{v, u} K).S t).cast (liftU_res (K.trans k h) A)
        (GEl.ofRaw ((liftU A).res h).code k x dx)))
      (GEl.ofRaw (A.res h).code k (dnSec (A.code.res h).top x) dx) :=
  (related_iff (A := A.res (K.trans k h)) (B := A.res (K.trans k h)) _ _).2
    ((liftDownEl_cast_hrel A (K.trans k h) (GEl.ofRaw ((liftU A).res h).code k x dx)).trans
      (((hrel_liftUCode (A.code.res h).top ((A.code.res h).res k).top k (K.refl t) _ _).1
        (GEl.ofRaw_hrel ((liftU A).res h).code k x dx)).symm.trans
        (GEl.ofRaw_hrel (A.res h).code k (dnSec (A.code.res h).top x) dx)))

/-- **The quotienting relation of the relation of the level above holds exactly when the quotienting relation of the
relation holds at the values.** -/
theorem qR_relUp {q : K.P} (h : K.le q p) (t : K.P) (k : K.le t q)
    (x y : Sec.{v, max v u + 1} (liftUCode (A.code.res h).top).L t k) :
    qR ((relUp Goal hG A R).sub h) t k x y ↔
      qR (R.sub h) t k (dnSec (A.code.res h).top x) (dnSec (A.code.res h).top y) := by
  have key : ∀ (dx : Cd.el (liftUCode (A.code.res h).top).code t k x)
      (dy : Cd.el (liftUCode (A.code.res h).top).code t k y),
      (((relUp Goal hG A R).sub h).rel k (GEl.ofRaw ((liftU A).res h).code k x dx)
        (GEl.ofRaw ((liftU A).res h).code k y dy)).Holds t (K.refl t) ↔
      ((R.sub h).rel k (GEl.ofRaw (A.res h).code k (dnSec (A.code.res h).top x) dx)
        (GEl.ofRaw (A.res h).code k (dnSec (A.code.res h).top y) dy)).Holds t (K.refl t) :=
    fun dx dy => GU.holds_iff_of_eq
      (R.rel (K.trans k h) (liftDownEl (A := A.res (K.trans k h)) (((nextCore.{v, u} K).S t).cast
          (liftU_res (K.trans k h) A) (GEl.ofRaw ((liftU A).res h).code k x dx)))
        (liftDownEl (A := A.res (K.trans k h)) (((nextCore.{v, u} K).S t).cast (liftU_res (K.trans k h) A)
          (GEl.ofRaw ((liftU A).res h).code k y dy))))
      (R.rel (K.trans k h) (GEl.ofRaw (A.res h).code k (dnSec (A.code.res h).top x) dx)
        (GEl.ofRaw (A.res h).code k (dnSec (A.code.res h).top y) dy)) t (K.refl t) (K.refl t)
      (R.resp (K.trans k h) (K.trans k h) _ _ _ _ (dn_ofRaw A h k x dx) (dn_ofRaw A h k y dy))
  exact ⟨fun ⟨dx, dy, G⟩ => ⟨dx, dy, (key dx dy).1 G⟩, fun ⟨dx, dy, G⟩ => ⟨dx, dy, (key dx dy).2 G⟩⟩

/-! ## The two functions -/

/-- The code of the level above of the quotient of the level. -/
abbrev QL : GU (nextLevel.{v, u} K) p (ℓ + 1) :=
  liftU (quotG A R)

/-- The quotient of the level above. -/
abbrev QU : GU (nextLevel.{v, u} K) p (ℓ + 1) :=
  quotG (liftU A) (relUp Goal hG A R)

/-- An element of the code of the level above of the quotient, as an element of the quotient of the level above. -/
def toEl {q : K.P} (h : K.le q p) (y : GEl ((QL A R).code.res h)) : GEl ((QU Goal hG A R).code.res h) :=
  ⟨upS (A.code.res h).top (dnSec (quotU (R.sub h)) y.val), upS_el (qR_relUp Goal hG A R h) y.el⟩

/-- An element of the quotient of the level above, as an element of the code of the level above of the quotient. -/
def fromEl {q : K.P} (h : K.le q p) (y : GEl ((QU Goal hG A R).code.res h)) : GEl ((QL A R).code.res h) :=
  ⟨upSec (quotU (R.sub h)) (dnS (A.code.res h).top y.val), dnS_el (qR_relUp Goal hG A R h) y.el⟩

variable {A R} {p₁ : K.P} {A₁ : GU (modelLevelE.{v, u} K) p₁ (ℓ + 1)}
  {R₁ : KripkeRelation (modelCoreE.{v, u} K) A₁}

/-- **The values of the map to the quotient of the level above at related elements of two quotients, at two stages,
are related**, when the two quotients of the level above are equal there. -/
theorem toEl_hrel {q q₁ s : K.P} (h : K.le q p) (h₁ : K.le q₁ p₁) (k : K.le s q) (k₁ : K.le s q₁)
    (e : Cd.eq (quotCd ((relUp Goal hG A R).sub h)) (quotCd ((relUp Goal hG A₁ R₁).sub h₁)) s k k₁)
    (y : GEl ((QL A R).code.res h)) (y₁ : GEl ((QL A₁ R₁).code.res h₁))
    (r : HRel ((QL A R).code.res h).top ((QL A₁ R₁).code.res h₁).top s k k₁ (rs y.val k) (rs y₁.val k₁)) :
    HRel ((QU Goal hG A R).code.res h).top ((QU Goal hG A₁ R₁).code.res h₁).top s k k₁
      (rs (toEl Goal hG A R h y).val k) (rs (toEl Goal hG A₁ R₁ h₁ y₁).val k₁) :=
  ⟨e, upS_rel (qR_relUp Goal hG A R h) (qR_relUp Goal hG A₁ R₁ h₁)
    (z := dnSec (quotU (R.sub h)) (rs y.val k)) (z' := dnSec (quotU (R₁.sub h₁)) (rs y₁.val k₁))
    ((rel_liftUCode (quotU (R.sub h)) (quotU (R₁.sub h₁)) k k₁ _ _).1 r.2)⟩

/-- **The values of the map from the quotient of the level above at related elements of two quotients, at two stages,
are related**, when the two quotients of the level are equal there. -/
theorem fromEl_hrel {q q₁ s : K.P} (h : K.le q p) (h₁ : K.le q₁ p₁) (k : K.le s q) (k₁ : K.le s q₁)
    (e : Cd.eq (quotCd (R.sub h)) (quotCd (R₁.sub h₁)) s k k₁)
    (y : GEl ((QU Goal hG A R).code.res h)) (y₁ : GEl ((QU Goal hG A₁ R₁).code.res h₁))
    (r : HRel ((QU Goal hG A R).code.res h).top ((QU Goal hG A₁ R₁).code.res h₁).top s k k₁ (rs y.val k)
      (rs y₁.val k₁)) :
    HRel ((QL A R).code.res h).top ((QL A₁ R₁).code.res h₁).top s k k₁
      (rs (fromEl Goal hG A R h y).val k) (rs (fromEl Goal hG A₁ R₁ h₁ y₁).val k₁) :=
  ⟨e, (rel_liftUCode (quotU (R.sub h)) (quotU (R₁.sub h₁)) k k₁ _ _).2
    (dnS_rel (qR_relUp Goal hG A R h) (qR_relUp Goal hG A₁ R₁ h₁) (z := rs y.val k) (z' := rs y₁.val k₁) r.2)⟩

variable (A R)

/-- The function from the code of the level above of the quotient to the quotient of the level above. -/
def toFun : KripkeFunction (nextCore.{v, u} K) (QL A R)
    (constFamily (nextCore.{v, u} K) (QL A R) (QU Goal hG A R)) :=
  KripkeFunction.mkConst (fun {_} h y => toEl Goal hG A R h y)
    (fun {q} h {y y'} r => (related_iff (A := (QU Goal hG A R).res h) (B := (QU Goal hG A R).res h) _ _).2
      (toEl_hrel Goal hG h h (K.refl q) (K.refl q) (Cd.ok_refl _ ((QU Goal hG A R).code.res h).top.ok _ _) y y'
        ((related_iff (A := (QL A R).res h) (B := (QL A R).res h) y y').1 r)))
    (fun {q s} h h' y =>
      (related_iff (A := ((QU Goal hG A R).res h).res h') (B := (QU Goal hG A R).res (K.trans h' h)) _ _).2
        ((gResEl_hrel (A := (QU Goal hG A R).code.res h) h' (toEl Goal hG A R h y)).symm.trans
          (toEl_hrel Goal hG h (K.trans h' h) h' (K.refl s) ((QU Goal hG A R).code.coh q h s h') y
            (resR (nextCore.{v, u} K) h h' y)
            ((gResEl_hrel (A := (QL A R).code.res h) h' y).trans
              ((related_iff (A := ((QL A R).res h).res h') (B := (QL A R).res (K.trans h' h)) _ _).1
                (resR_related h h' y))))))

/-- The function from the quotient of the level above to the code of the level above of the quotient. -/
def fromFun : KripkeFunction (nextCore.{v, u} K) (QU Goal hG A R)
    (constFamily (nextCore.{v, u} K) (QU Goal hG A R) (QL A R)) :=
  KripkeFunction.mkConst (fun {_} h y => fromEl Goal hG A R h y)
    (fun {q} h {y y'} r => (related_iff (A := (QL A R).res h) (B := (QL A R).res h) _ _).2
      (fromEl_hrel Goal hG h h (K.refl q) (K.refl q) (Cd.ok_refl _ (quotCd_ok (R.sub h)) _ _) y y'
        ((related_iff (A := (QU Goal hG A R).res h) (B := (QU Goal hG A R).res h) y y').1 r)))
    (fun {q s} h h' y =>
      (related_iff (A := ((QL A R).res h).res h') (B := (QL A R).res (K.trans h' h)) _ _).2
        ((gResEl_hrel (A := (QL A R).code.res h) h' (fromEl Goal hG A R h y)).symm.trans
          (fromEl_hrel Goal hG h (K.trans h' h) h' (K.refl s) ((quotSec A R).coh q h s h') y
            (resR (nextCore.{v, u} K) h h' y)
            ((gResEl_hrel (A := (QU Goal hG A R).code.res h) h' y).trans
              ((related_iff (A := ((QU Goal hG A R).res h).res h') (B := (QU Goal hG A R).res (K.trans h' h))
                _ _).1 (resR_related h h' y))))))

end Model

end QuotLift

/-! ## The isomorphism -/

open QuotLift

variable {K : BasePreorder.{v}} [Topology K] [XE : ExtraBase.{v, u} K] (Goal : Prop) (hG : ∀ p : K.P, Bot p → Goal)

/-- **The code of the level above of a quotient of a level is isomorphic to the quotient of the level above.** -/
def quotLift {p : K.P} {ℓ : Nat} (A : GU (modelLevelE.{v, u} K) p (ℓ + 1))
    (R : KripkeRelation (modelCoreE.{v, u} K) A) :
    KIso (nextCore.{v, u} K) (liftU ((glueFullQuot (modelLevelE.{v, u} K)).quot A R))
      ((glueFullQuot (nextLevel.{v, u} K)).quot (liftU A) ((rawStep.{v, u} K Goal hG).relB R)) where
  to := toFun Goal hG A R
  inv := fromFun Goal hG A R
  inv_to := fun {q} h x => (related_iff (A := (QL A R).res h) (B := (QL A R).res h) _ _).2
    ⟨Cd.ok_refl _ ((QL A R).code.res h).top.ok _ _,
      (rel_liftUCode (quotU (R.sub h)) (quotU (R.sub h)) (K.refl q) (K.refl q) _ _).2
        (dn_up_rel (z := dnSec (quotU (R.sub h)) x.val) (z' := dnSec (quotU (R.sub h)) x.val)
          ((rel_liftUCode (quotU (R.sub h)) (quotU (R.sub h)) (K.refl q) (K.refl q) _ _).1 (GEl.hrel x).2))⟩
  to_inv := fun {_} h y => (related_iff (A := (QU Goal hG A R).res h) (B := (QU Goal hG A R).res h) _ _).2
    ⟨Cd.ok_refl _ ((QU Goal hG A R).code.res h).top.ok _ _, up_dn_rel (z := y.val) (z' := y.val) (GEl.hrel y).2⟩

/-- **The isomorphism at a later stage is the restriction of the isomorphism.** -/
theorem quotLift_along {p q : K.P} (h : K.le q p) {ℓ : Nat} {A : GU (modelLevelE.{v, u} K) p (ℓ + 1)}
    {A₁ : GU (modelLevelE.{v, u} K) q (ℓ + 1)} {R : KripkeRelation (modelCoreE.{v, u} K) A}
    {R₁ : KripkeRelation (modelCoreE.{v, u} K) A₁} (cA : CodeAlong (modelCoreE.{v, u} K) h A A₁)
    (cR : RelationAlong (modelCoreE.{v, u} K) h R R₁) :
    KIso.Along h (quotLift.{v, u} Goal hG A R) (quotLift.{v, u} Goal hG A₁ R₁) :=
  have E : Cd.eq A.code.top.code A₁.code.top.code q h (K.refl q) := (codeAlong_iff h A A₁).1 cA
  have cS : RelationAlong (nextCore.{v, u} K) h (relUp Goal hG A R) (relUp Goal hG A₁ R₁) :=
    (rawStep.{v, u} K Goal hG).relB_along h cR
  ⟨fun {s} h' y y₁ r =>
      (related_iff (A := (QU Goal hG A R).res (K.trans h' h)) (B := (QU Goal hG A₁ R₁).res h') _ _).2
        (toEl_hrel Goal hG (K.trans h' h) h' (K.refl s) (K.refl s)
          (quotCd_eq (A := (liftU A).res (K.trans h' h)) (A₁ := (liftU A₁).res h') (h := K.refl s)
            (res_eq_of_along (A := liftU A) (A₁ := liftU A₁) E h') (relationAlong_sub (h := h) cS h')) y y₁
          ((related_iff (A := (QL A R).res (K.trans h' h)) (B := (QL A₁ R₁).res h') y y₁).1 r)),
    fun {s} h' y y₁ r =>
      (related_iff (A := (QL A R).res (K.trans h' h)) (B := (QL A₁ R₁).res h') _ _).2
        (fromEl_hrel Goal hG (K.trans h' h) h' (K.refl s) (K.refl s)
          (quotCd_eq (A := A.res (K.trans h' h)) (A₁ := A₁.res h') (h := K.refl s)
            (res_eq_of_along E h') (relationAlong_sub (h := h) cR h')) y y₁
          ((related_iff (A := (QU Goal hG A R).res (K.trans h' h)) (B := (QU Goal hG A₁ R₁).res h') y y₁).1 r))⟩

end SheafModel
