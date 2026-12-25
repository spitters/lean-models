/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Sheaf.Glue.Local

/-!
# The quotient of a type of sheaves by a relation: relation of elements and equality of codes

Let `K` be a preorder with a topology. A quotient datum over a stage `p` is a family `L` of local values, a domain
predicate `D` on the raw elements and a relation `R` of raw elements at every stage. The quotient of a sheaf formed on
raw elements is not a sheaf, so the local values of the quotient are the local elements `LE L` and its relation of
elements is the relation `SR Q` of sections of local elements, for the relation `Q = QRel` of raw elements of this
file. Everything is abstract in the relation `ra` and the equality `e` of the underlying types of two data.

* `QHer D`: the raw elements all of whose restrictions are in `D`. `QStep D R`: a generating step, two raw elements
  whose restrictions are in `D` and related by `R`. `QCl`: the equivalence closure. Chains of steps restrict
  (`qcl_res`), with no hypothesis on `D` and `R`.
* `QRel D D' R R' ra`: two raw elements are related when chains of steps lead from them to two raw elements of the
  domains that are related by `ra`. It is symmetric by its form (`QRel.symm_iff`).
* `QTot`, `QCompat`, `QBody`, `EqBodyQ`: the body of the equality of two quotients: on a cover, the underlying types
  are equal, every element of each domain is related, on a cover, to an element of the other, and at related elements
  the two relations hold on a cover together (`EqBodyQ.mono`, `EqBodyQ.loc`, `EqBodyQ.symm`, `EqBodyQ.trans`,
  `EqBodyQ.euclid`).
* `qcl_transport`: a chain of steps is carried along `ra` to the other datum, on a cover. `QRel.comp`: the relations
  of raw elements compose on a cover.
* `NR_trans_loc`, `SR_trans_loc`: composition of the relations of local elements for relations of raw elements that
  compose on a cover.
* `QRel.SR_trans`, `QRel.SR_euclid` (below a stage `q₀`), `QRel.SR_trans_eq`, `QRel.SR_euclid_eq` (from `EqBodyQ`):
  the relation of the elements of quotients is transitive and Euclidean, for all raw data.
* `NPer`, `glS_el_of`, `glS_spec_of`: the amalgamation for a relation of trees that is symmetric and transitive below
  a stage; `QRel.nper`, `QRel.glS_el`, `QRel.glS_spec`: for one quotient datum.
* `QRel.elS_pure`, `QRel.SR_pure`, `QRel.SR_pure_of_step`, `QRel.SR_pure_of_ra`: the unit.
* `QRel.SR_pure_true`, `QRel.SR_pure_false`: the quotients by the total and by the empty relation.
-/

set_option autoImplicit false

universe w v u

namespace Sheaf.Glue

open Sheaf Sheaf.Glue.LE

variable {K : BasePreorder.{v}} [Topology K]

/-- The equivalence closure of a relation. -/
inductive QCl {A : Type w} (r : A → A → Prop) : A → A → Prop where
  /-- A generating step. -/
  | base {x y : A} : r x y → QCl r x y
  /-- Reflexivity. -/
  | refl (x : A) : QCl r x x
  /-- Symmetry. -/
  | symm {x y : A} : QCl r x y → QCl r y x
  /-- Transitivity. -/
  | trans {x y z : A} : QCl r x y → QCl r y z → QCl r x z

/-- The predicates on the raw elements of a family of local values. -/
abbrev QPred {p : K.P} (L : ∀ q, K.le q p → Type (max v u)) : Type _ :=
  ∀ q (h : K.le q p), Sec.{v, u} L q h → Prop

/-- The relations of the raw elements of a family of local values, at every stage. -/
abbrev QEqv {p : K.P} (L : ∀ q, K.le q p → Type (max v u)) : Type _ :=
  ∀ q (h : K.le q p), Sec.{v, u} L q h → Sec.{v, u} L q h → Prop

/-- The relations of the raw elements of two families of local values, at the stages below both. -/
abbrev QHet {p p' : K.P} (L : ∀ q, K.le q p → Type (max v u)) (L' : ∀ q, K.le q p' → Type (max v u)) : Type _ :=
  ∀ t (k : K.le t p) (k' : K.le t p'), Sec.{v, u} L t k → Sec.{v, u} L' t k' → Prop

/-- The converse of a relation of raw elements. -/
@[reducible] def QHet.conv {p p' : K.P} {L : ∀ q, K.le q p → Type (max v u)}
    {L' : ∀ q, K.le q p' → Type (max v u)} (r : QHet.{v, u} L L') : QHet.{v, u} L' L :=
  fun t k' k x' x => r t k k' x x'

/-! ## Steps and chains -/

section Step

variable {p : K.P} {L : ∀ q, K.le q p → Type (max v u)}

/-- The raw elements all of whose restrictions are in `D`. -/
def QHer (D : QPred.{v, u} L) : QPred.{v, u} L :=
  fun t k x => ∀ u (ku : K.le u t), D u (K.trans ku k) (rs x ku)

omit [Topology K] in
/-- The hereditary domain is stable under restriction. -/
theorem QHer.res {D : QPred.{v, u} L} {t : K.P} {k : K.le t p} {x : Sec.{v, u} L t k} (H : QHer D t k x)
    (u : K.P) (ku : K.le u t) : QHer D u (K.trans ku k) (rs x ku) :=
  fun w kw => H w (K.trans kw ku)

/-- A generating step of the relation of a quotient: two raw elements whose restrictions are in the domain and are
related by the quotienting relation, at every later stage. -/
def QStep (D : QPred.{v, u} L) (R : QEqv.{v, u} L) : QEqv.{v, u} L :=
  fun t k x y => ∀ u (ku : K.le u t),
    D u (K.trans ku k) (rs x ku) ∧ D u (K.trans ku k) (rs y ku) ∧ R u (K.trans ku k) (rs x ku) (rs y ku)

variable {D : QPred.{v, u} L} {R : QEqv.{v, u} L}

omit [Topology K] in
/-- A step restricts to the later stages. -/
theorem QStep.res {t : K.P} {k : K.le t p} {x y : Sec.{v, u} L t k} (H : QStep D R t k x y) (u : K.P)
    (ku : K.le u t) : QStep D R u (K.trans ku k) (rs x ku) (rs y ku) :=
  fun w kw => H w (K.trans kw ku)

omit [Topology K] in
/-- A chain of steps restricts to the later stages. -/
theorem qcl_res {t : K.P} {k : K.le t p} {x y : Sec.{v, u} L t k} (c : QCl (QStep D R t k) x y) (u : K.P)
    (ku : K.le u t) : QCl (QStep D R u (K.trans ku k)) (rs x ku) (rs y ku) := by
  induction c with
  | base h => exact .base (h.res u ku)
  | refl x => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

omit [Topology K] in
/-- The two ends of a chain of steps are in the hereditary domain together. -/
theorem qcl_her {t : K.P} {k : K.le t p} {x y : Sec.{v, u} L t k} (c : QCl (QStep D R t k) x y) :
    QHer D t k x ↔ QHer D t k y := by
  induction c with
  | base h => exact ⟨fun _ u ku => (h u ku).2.1, fun _ u ku => (h u ku).1⟩
  | refl x => exact ⟨fun a => a, fun a => a⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih₁ ih₂ => exact ⟨fun a => ih₂.1 (ih₁.1 a), fun a => ih₁.2 (ih₂.2 a)⟩

end Step

/-! ## The relation of raw elements and the equality of two quotients -/

section Def

variable {p p' : K.P} {L : ∀ q, K.le q p → Type (max v u)} {L' : ∀ q, K.le q p' → Type (max v u)}

/-- The relation of the raw elements of two quotients: chains of steps lead from the two raw elements to two raw
elements of the hereditary domains that are related by the relation of the underlying types. -/
def QRel (D : QPred.{v, u} L) (D' : QPred.{v, u} L') (R : QEqv.{v, u} L) (R' : QEqv.{v, u} L')
    (ra : QHet.{v, u} L L') : QHet.{v, u} L L' :=
  fun t k k' x x' => ∃ (y : Sec.{v, u} L t k) (y' : Sec.{v, u} L' t k'),
    QCl (QStep D R t k) x y ∧ QHer D t k y ∧ QHer D' t k' y' ∧ ra t k k' y y' ∧ QCl (QStep D' R' t k') x' y'

omit [Topology K] in
/-- The relation of the raw elements of two quotients is symmetric by its form. -/
theorem QRel.symm_iff (D : QPred.{v, u} L) (D' : QPred.{v, u} L') (R : QEqv.{v, u} L) (R' : QEqv.{v, u} L')
    (ra : QHet.{v, u} L L') (t : K.P) (k : K.le t p) (k' : K.le t p') (x : Sec.{v, u} L t k)
    (x' : Sec.{v, u} L' t k') : QRel D D' R R' ra t k k' x x' ↔ QRel D' D R' R ra.conv t k' k x' x :=
  ⟨fun ⟨y, y', c, d, d', r, c'⟩ => ⟨y', y, c', d', d, r, c⟩,
    fun ⟨y', y, c', d', d, r, c⟩ => ⟨y, y', c, d, d', r, c'⟩⟩

/-- Totality: every raw element of the hereditary domain of the first datum is related, on a cover, to a raw element
of the hereditary domain of the second. -/
def QTot (D : QPred.{v, u} L) (D' : QPred.{v, u} L') (r : QHet.{v, u} L L') (t : K.P) (k : K.le t p)
    (k' : K.le t p') : Prop :=
  ∀ x : Sec.{v, u} L t k, QHer D t k x → Loc t (fun w kw =>
    ∃ x' : Sec.{v, u} L' w (K.trans kw k'), QHer D' w (K.trans kw k') x' ∧
      r w (K.trans kw k) (K.trans kw k') (rs x kw) x')

/-- Compatibility of the quotienting relations: at related raw elements of the hereditary domains, the two
quotienting relations hold on a cover together. -/
def QCompat (D : QPred.{v, u} L) (D' : QPred.{v, u} L') (R : QEqv.{v, u} L) (R' : QEqv.{v, u} L')
    (r : QHet.{v, u} L L') (t : K.P) (k : K.le t p) (k' : K.le t p') : Prop :=
  ∀ (x y : Sec.{v, u} L t k) (x' y' : Sec.{v, u} L' t k'), QHer D t k x → QHer D t k y → QHer D' t k' x' →
    QHer D' t k' y' → r t k k' x x' → r t k k' y y' →
    (Loc t (fun w kw => R w (K.trans kw k) (rs x kw) (rs y kw)) ↔
      Loc t (fun w kw => R' w (K.trans kw k') (rs x' kw) (rs y' kw)))

/-- The part of the equality of two quotients at a stage that concerns the elements: totality in both directions and
compatibility of the quotienting relations. -/
def QBody (D : QPred.{v, u} L) (D' : QPred.{v, u} L') (R : QEqv.{v, u} L) (R' : QEqv.{v, u} L')
    (r : QHet.{v, u} L L') (t : K.P) (k : K.le t p) (k' : K.le t p') : Prop :=
  QTot D D' r t k k' ∧ QTot D' D r.conv t k' k ∧ QCompat D D' R R' r t k k'

/-- The body of the equality of two quotients at `q`, from the relation `r` and the equality `e` of the underlying
types: on a cover of `q`, the underlying types are equal, every element of each domain is related, on a cover, to an
element of the other, and at related elements the two quotienting relations hold on a cover together. -/
def EqBodyQ (D : QPred.{v, u} L) (D' : QPred.{v, u} L') (R : QEqv.{v, u} L) (R' : QEqv.{v, u} L')
    (r : QHet.{v, u} L L') (e : (q : K.P) → K.le q p → K.le q p' → Prop) (q : K.P) (h : K.le q p)
    (h' : K.le q p') : Prop :=
  Loc q (fun t k => e t (K.trans k h) (K.trans k h') ∧ QBody D D' R R' r t (K.trans k h) (K.trans k h'))

variable {D : QPred.{v, u} L} {D' : QPred.{v, u} L'} {R : QEqv.{v, u} L} {R' : QEqv.{v, u} L'}
  {r : QHet.{v, u} L L'} {e : (q : K.P) → K.le q p → K.le q p' → Prop}

/-- The equality of two quotients is stable under restriction. -/
theorem EqBodyQ.mono {q : K.P} {h : K.le q p} {h' : K.le q p'} (H : EqBodyQ D D' R R' r e q h h') (s : K.P)
    (k : K.le s q) : EqBodyQ D D' R R' r e s (K.trans k h) (K.trans k h') :=
  Loc.res H s k

/-- The equality of two quotients has local character. -/
theorem EqBodyQ.loc {q : K.P} {h : K.le q p} {h' : K.le q p'}
    (H : Loc q (fun s k => EqBodyQ D D' R R' r e s (K.trans k h) (K.trans k h'))) : EqBodyQ D D' R R' r e q h h' :=
  Loc.join H

/-- The part of the equality of two quotients that concerns the elements is symmetric when the relation of the
underlying types is. -/
theorem QBody.symm {r' : QHet.{v, u} L' L} (hr : ∀ q h h' x x', r q h h' x x' ↔ r' q h' h x' x) {t : K.P}
    {k : K.le t p} {k' : K.le t p'} (H : QBody D D' R R' r t k k') : QBody D' D R' R r' t k' k :=
  ⟨fun x' d' => Loc.mono (fun _ _ ⟨x, d, rr⟩ => ⟨x, d, (hr _ _ _ _ _).1 rr⟩) (H.2.1 x' d'),
    fun x d => Loc.mono (fun _ _ ⟨x', d', rr⟩ => ⟨x', d', (hr _ _ _ _ _).1 rr⟩) (H.1 x d),
    fun x' y' x y dx' dy' dx dy rx ry =>
      have A := H.2.2 x y x' y' dx dy dx' dy' ((hr _ _ _ _ _).2 rx) ((hr _ _ _ _ _).2 ry)
      ⟨A.2, A.1⟩⟩

/-- The body of the equality of two quotients is symmetric when its components are. -/
theorem EqBodyQ.symm {r' : QHet.{v, u} L' L} {e' : (q : K.P) → K.le q p' → K.le q p → Prop}
    (hr : ∀ q h h' x x', r q h h' x x' ↔ r' q h' h x' x) (he : ∀ q h h', e q h h' → e' q h' h) {q : K.P}
    {h : K.le q p} {h' : K.le q p'} (H : EqBodyQ D D' R R' r e q h h') : EqBodyQ D' D R' R r' e' q h' h :=
  Loc.mono (fun _ _ G => ⟨he _ _ _ G.1, QBody.symm hr G.2⟩) H

/-- The property of a pair of raw elements of the first datum that a chain is carried to the second: every partner of
the first raw element in the hereditary domain is joined, on a cover, by a chain of steps of the second datum to a
partner of the second raw element. -/
def QTr (D : QPred.{v, u} L) (D' : QPred.{v, u} L') (R' : QEqv.{v, u} L') (r : QHet.{v, u} L L') (t : K.P)
    (k : K.le t p) (k' : K.le t p') (x y : Sec.{v, u} L t k) : Prop :=
  QHer D t k x → ∀ x' : Sec.{v, u} L' t k', QHer D' t k' x' → r t k k' x x' → Loc t (fun w kw =>
    ∃ y' : Sec.{v, u} L' w (K.trans kw k'), QCl (QStep D' R' w (K.trans kw k')) (rs x' kw) y' ∧
      QHer D' w (K.trans kw k') y' ∧ r w (K.trans kw k) (K.trans kw k') (rs y kw) y')

/-- A chain of steps of the first datum is carried along the relation of the underlying types to a chain of steps of
the second, on a cover and in both directions, when below the stage of the chain the relation is stable under
restriction, total from the first datum to the second, and the quotienting relations are compatible. -/
theorem qcl_transport (hM : ∀ t k k' x x', r t k k' x x' → ∀ w (kw : K.le w t),
      r w (K.trans kw k) (K.trans kw k') (rs x kw) (rs x' kw))
    {t : K.P} {k : K.le t p} {k' : K.le t p'}
    (hT : ∀ u (ku : K.le u t), QTot D D' r u (K.trans ku k) (K.trans ku k'))
    (hC : ∀ u (ku : K.le u t), QCompat D D' R R' r u (K.trans ku k) (K.trans ku k'))
    {x y : Sec.{v, u} L t k} (c : QCl (QStep D R t k) x y) :
    ∀ s (ks : K.le s t), QTr D D' R' r s (K.trans ks k) (K.trans ks k') (rs x ks) (rs y ks) ∧
      QTr D D' R' r s (K.trans ks k) (K.trans ks k') (rs y ks) (rs x ks) := by
  induction c with
  | @base a b h =>
    intro s ks
    refine ⟨fun _ a' da' ra' => ?_, fun _ b' db' rb' => ?_⟩
    · refine Loc.bind (hT s ks (rs b ks) (fun u ku => (h u (K.trans ku ks)).2.1)) (fun w kw G => ?_)
      obtain ⟨b', db', rb'⟩ := G w (K.refl w)
      have X := (hC w (K.trans kw ks) (rs a (K.trans kw ks)) (rs b (K.trans kw ks)) (rs a' kw) b'
        (fun u ku => (h u (K.trans ku (K.trans kw ks))).1) (fun u ku => (h u (K.trans ku (K.trans kw ks))).2.1)
        (da'.res w kw) db' (hM _ _ _ _ _ ra' w kw) rb').1
        (Loc.unit fun u ku => (h u (K.trans ku (K.trans kw ks))).2.2)
      exact Loc.mono (fun v kv Gv => ⟨rs b' kv,
        .base (fun v' kv' => ⟨da' v' (K.trans kv' (K.trans kv kw)), db' v' (K.trans kv' kv), Gv v' kv'⟩),
        db'.res v kv, hM _ _ _ _ _ rb' v kv⟩) (Loc.her X)
    · refine Loc.bind (hT s ks (rs a ks) (fun u ku => (h u (K.trans ku ks)).1)) (fun w kw G => ?_)
      obtain ⟨a', da', ra'⟩ := G w (K.refl w)
      have X := (hC w (K.trans kw ks) (rs a (K.trans kw ks)) (rs b (K.trans kw ks)) a' (rs b' kw)
        (fun u ku => (h u (K.trans ku (K.trans kw ks))).1) (fun u ku => (h u (K.trans ku (K.trans kw ks))).2.1)
        da' (db'.res w kw) ra' (hM _ _ _ _ _ rb' w kw)).1
        (Loc.unit fun u ku => (h u (K.trans ku (K.trans kw ks))).2.2)
      exact Loc.mono (fun v kv Gv => ⟨rs a' kv,
        .symm (.base (fun v' kv' => ⟨da' v' (K.trans kv' kv), db' v' (K.trans kv' (K.trans kv kw)), Gv v' kv'⟩)),
        da'.res v kv, hM _ _ _ _ _ ra' v kv⟩) (Loc.her X)
  | refl a =>
    intro s ks
    exact ⟨fun _ x' dx' rx => Loc.unit fun w kw => ⟨rs x' kw, .refl _, dx'.res w kw, hM _ _ _ _ _ rx w kw⟩,
      fun _ x' dx' rx => Loc.unit fun w kw => ⟨rs x' kw, .refl _, dx'.res w kw, hM _ _ _ _ _ rx w kw⟩⟩
  | symm _ ih => exact fun s ks => ⟨(ih s ks).2, (ih s ks).1⟩
  | @trans a m b c₁ c₂ ih₁ ih₂ =>
    intro s ks
    refine ⟨fun da a' da' ra' => ?_, fun db b' db' rb' => ?_⟩
    · refine Loc.bind ((ih₁ s ks).1 da a' da' ra') (fun w kw G => ?_)
      obtain ⟨m', cm, dm', rm⟩ := G w (K.refl w)
      have dm : QHer D w (K.trans (K.trans kw ks) k) (rs m (K.trans kw ks)) :=
        (qcl_her (qcl_res c₁ w (K.trans kw ks))).1 (da.res w kw)
      exact Loc.mono (fun v kv ⟨y', cy, dy', ry⟩ => ⟨y', .trans (qcl_res cm v kv) cy, dy', ry⟩)
        ((ih₂ w (K.trans kw ks)).1 dm m' dm' rm)
    · refine Loc.bind ((ih₂ s ks).2 db b' db' rb') (fun w kw G => ?_)
      obtain ⟨m', cm, dm', rm⟩ := G w (K.refl w)
      have dm : QHer D w (K.trans (K.trans kw ks) k) (rs m (K.trans kw ks)) :=
        (qcl_her (qcl_res c₂ w (K.trans kw ks))).2 (db.res w kw)
      exact Loc.mono (fun v kv ⟨y', cy, dy', ry⟩ => ⟨y', .trans (qcl_res cm v kv) cy, dy', ry⟩)
        ((ih₁ w (K.trans kw ks)).2 dm m' dm' rm)

end Def

/-! ## Composition of the relations of raw elements, and of the equalities -/

section Trans

variable {p₁ p₂ p₃ : K.P} {L₁ : ∀ q, K.le q p₁ → Type (max v u)} {L₂ : ∀ q, K.le q p₂ → Type (max v u)}
  {L₃ : ∀ q, K.le q p₃ → Type (max v u)}

/-- Composition of the relations of trees, for relations of raw elements that compose on a cover, under a side
condition `E` of the stage that is stable under restriction. -/
theorem NR_trans_loc {Q₁₂ : QHet.{v, u} L₁ L₂} {Q₂₃ : QHet.{v, u} L₂ L₃} {Q₁₃ : QHet.{v, u} L₁ L₃}
    {E : ∀ t, K.le t p₁ → K.le t p₂ → K.le t p₃ → Prop}
    (hE : ∀ t k k' k'', E t k k' k'' → ∀ u (ku : K.le u t), E u (K.trans ku k) (K.trans ku k') (K.trans ku k''))
    (H : ∀ t k k' k'' x y z, E t k k' k'' → Q₁₂ t k k' x y → Q₂₃ t k' k'' y z →
      Loc t (fun u ku => Q₁₃ u (K.trans ku k) (K.trans ku k'') (rs x ku) (rs z ku)))
    {s₂ : K.P} {hs₂ : K.le s₂ p₂} (τ₂ : LE.{v, u} L₂ s₂ hs₂) :
    ∀ {s₁ : K.P} {hs₁ : K.le s₁ p₁} (τ₁ : LE.{v, u} L₁ s₁ hs₁) {s₃ : K.P} {hs₃ : K.le s₃ p₃}
      (τ₃ : LE.{v, u} L₃ s₃ hs₃) (t : K.P) (k₁ : K.le t s₁) (k₂ : K.le t s₂) (k₃ : K.le t s₃),
      E t (K.trans k₁ hs₁) (K.trans k₂ hs₂) (K.trans k₃ hs₃) →
      NR Q₁₂ τ₁ τ₂ t k₁ k₂ → NR Q₂₃ τ₂ τ₃ t k₂ k₃ → NR Q₁₃ τ₁ τ₃ t k₁ k₃ := by
  induction τ₂ with
  | ret y =>
    intro s₁ hs₁ τ₁
    induction τ₁ with
    | ret x =>
      intro s₃ hs₃ τ₃
      induction τ₃ with
      | ret z =>
        exact fun t k₁ k₂ k₃ e A B => Loc.bind (Loc.and A B) (fun u ku G =>
          H u _ _ _ _ _ _ (hE _ _ _ _ e u ku) (G u (K.refl u)).1 (G u (K.refl u)).2)
      | gn C₃ c₃ ih =>
        exact fun t k₁ k₂ k₃ e A B => Loc.mono (fun u ku G m₃ =>
          ih u _ m₃ u _ _ _ (hE _ _ _ _ e u ku) (NR_mono (.ret _) (.ret _) A u ku) (G m₃)) B
    | gn C₁ c₁ ih₁ =>
      intro s₃ hs₃ τ₃
      cases τ₃ with
      | ret z =>
        exact fun t k₁ k₂ k₃ e A B => Loc.mono (fun u ku G m₁ =>
          ih₁ u _ m₁ (.ret z) u _ _ _ (hE _ _ _ _ e u ku) (G m₁) (NR_mono (.ret _) (.ret _) B u ku)) A
      | gn C₃ c₃ =>
        exact fun t k₁ k₂ k₃ e A B => Loc.mono (fun u ku G w kw =>
          ⟨fun m₁ m₃ => ih₁ u _ m₁ (c₃ w _ m₃) w _ _ _ (hE _ _ _ _ e w (K.trans kw ku))
              (NR_mono _ (.ret _) ((G u (K.refl u)).1 m₁) w kw) ((G w kw).2 m₃),
            fun m₁ m₃ => ih₁ w _ m₁ (c₃ u _ m₃) w _ _ _ (hE _ _ _ _ e w (K.trans kw ku))
              ((G w kw).1 m₁) (NR_mono (.ret _) _ ((G u (K.refl u)).2 m₃) w kw)⟩) (Loc.her (Loc.and A B))
  | gn C₂ c₂ ih =>
    intro s₁ hs₁ τ₁ s₃ hs₃ τ₃
    cases τ₁ with
    | ret x =>
      cases τ₃ with
      | ret z =>
        exact fun t k₁ k₂ k₃ e A B => NR_loc (.ret _) (.ret _) (Loc.of_cover_all (Cover.res k₂ C₂)
          (Loc.mono (fun u ku G m₂ => ih u _ m₂ (.ret x) (.ret z) u _ _ _ (hE _ _ _ _ e u ku) (G.1 m₂) (G.2 m₂))
            (Loc.and A B)))
      | gn C₃ c₃ =>
        exact fun t k₁ k₂ k₃ e A B => Loc.mono (fun u ku G m₃ =>
          NR_loc (.ret _) _ (Loc.of_cover_all (Cover.res (K.trans ku k₂) C₂) (Loc.unit fun w kw m₂ =>
            ih w _ m₂ (.ret x) (c₃ u _ m₃) w _ _ _ (hE _ _ _ _ e w (K.trans kw ku)) ((G w kw).1 m₂)
              ((((G u (K.refl u)).2 w kw).2 m₂ m₃))))) (Loc.her (Loc.and A B))
    | gn C₁ c₁ =>
      cases τ₃ with
      | ret z =>
        exact fun t k₁ k₂ k₃ e A B => Loc.mono (fun u ku G m₁ =>
          NR_loc _ (.ret _) (Loc.of_cover_all (Cover.res (K.trans ku k₂) C₂) (Loc.unit fun w kw m₂ =>
            ih w _ m₂ (c₁ u _ m₁) (.ret z) w _ _ _ (hE _ _ _ _ e w (K.trans kw ku))
              ((((G u (K.refl u)).1 w kw).1 m₁ m₂)) ((G w kw).2 m₂)))) (Loc.her (Loc.and A B))
      | gn C₃ c₃ =>
        exact fun t k₁ k₂ k₃ e A B => Loc.mono (fun u ku G w kw =>
          ⟨fun m₁ m₃ => NR_loc _ _ (Loc.of_cover_all (Cover.res (K.trans kw (K.trans ku k₂)) C₂)
              (Loc.unit fun a ka m₂ => ih a _ m₂ (c₁ u _ m₁) (c₃ w _ m₃) a _ _ _
                (hE _ _ _ _ e a (K.trans ka (K.trans kw ku)))
                ((((G u (K.refl u)).1 a (K.trans ka kw)).1 m₁ m₂)) ((((G w kw).2 a ka).2 m₂ m₃)))),
            fun m₁ m₃ => NR_loc _ _ (Loc.of_cover_all (Cover.res (K.trans kw (K.trans ku k₂)) C₂)
              (Loc.unit fun a ka m₂ => ih a _ m₂ (c₁ w _ m₁) (c₃ u _ m₃) a _ _ _
                (hE _ _ _ _ e a (K.trans ka (K.trans kw ku)))
                ((((G w kw).1 a ka).1 m₁ m₂)) ((((G u (K.refl u)).2 a (K.trans ka kw)).2 m₂ m₃))))⟩)
          (Loc.her (Loc.and A B))

/-- Composition of the relations of sections of trees, for relations of raw elements that compose on a cover. -/
theorem SR_trans_loc {Q₁₂ : QHet.{v, u} L₁ L₂} {Q₂₃ : QHet.{v, u} L₂ L₃} {Q₁₃ : QHet.{v, u} L₁ L₃}
    {E : ∀ t, K.le t p₁ → K.le t p₂ → K.le t p₃ → Prop}
    (hE : ∀ t k k' k'', E t k k' k'' → ∀ u (ku : K.le u t), E u (K.trans ku k) (K.trans ku k') (K.trans ku k''))
    (H : ∀ t k k' k'' x y z, E t k k' k'' → Q₁₂ t k k' x y → Q₂₃ t k' k'' y z →
      Loc t (fun u ku => Q₁₃ u (K.trans ku k) (K.trans ku k'') (rs x ku) (rs z ku)))
    {q : K.P} {h₁ : K.le q p₁} {h₂ : K.le q p₂} {h₃ : K.le q p₃} {z₁ : Sec.{v, u} (LE.{v, u} L₁) q h₁}
    {z₂ : Sec.{v, u} (LE.{v, u} L₂) q h₂} {z₃ : Sec.{v, u} (LE.{v, u} L₃) q h₃} (e : E q h₁ h₂ h₃)
    (A : SR Q₁₂ z₁ z₂) (B : SR Q₂₃ z₂ z₃) : SR Q₁₃ z₁ z₃ :=
  Loc.mono (fun s k G t kt =>
    ⟨NR_trans_loc hE H _ _ _ t _ _ _ (hE _ _ _ _ e t (K.trans kt k)) ((G s (K.refl s)).1 t kt).1
        ((G t kt).2 t (K.refl t)).1,
      NR_trans_loc hE H _ _ _ t _ _ _ (hE _ _ _ _ e t (K.trans kt k)) ((G t kt).1 t (K.refl t)).1
        ((G s (K.refl s)).2 t kt).2⟩) (Loc.her (Loc.and A B))

variable {D₁ : QPred.{v, u} L₁} {D₂ : QPred.{v, u} L₂} {D₃ : QPred.{v, u} L₃} {R₁ : QEqv.{v, u} L₁}
  {R₂ : QEqv.{v, u} L₂} {R₃ : QEqv.{v, u} L₃}

/-- The relations of the raw elements of quotients compose on a cover, when below the stage the relations of the
underlying types compose (`hT`) and are stable under restriction (`hM₁₂`, `hM₂₃`), the relation of the second and
the third is total from the second to the third (`hTot`) and their quotienting relations are compatible (`hC`). -/
theorem QRel.comp {ra₁₂ : QHet.{v, u} L₁ L₂} {ra₂₃ : QHet.{v, u} L₂ L₃} {ra₁₃ : QHet.{v, u} L₁ L₃} {t : K.P}
    {k₁ : K.le t p₁} {k₂ : K.le t p₂} {k₃ : K.le t p₃}
    (hT : ∀ u (ku : K.le u t) x y z, ra₁₂ u (K.trans ku k₁) (K.trans ku k₂) x y →
      ra₂₃ u (K.trans ku k₂) (K.trans ku k₃) y z → ra₁₃ u (K.trans ku k₁) (K.trans ku k₃) x z)
    (hM₁₂ : ∀ t k k' x x', ra₁₂ t k k' x x' → ∀ w (kw : K.le w t),
      ra₁₂ w (K.trans kw k) (K.trans kw k') (rs x kw) (rs x' kw))
    (hM₂₃ : ∀ t k k' x x', ra₂₃ t k k' x x' → ∀ w (kw : K.le w t),
      ra₂₃ w (K.trans kw k) (K.trans kw k') (rs x kw) (rs x' kw))
    (hTot : ∀ u (ku : K.le u t), QTot D₂ D₃ ra₂₃ u (K.trans ku k₂) (K.trans ku k₃))
    (hC : ∀ u (ku : K.le u t), QCompat D₂ D₃ R₂ R₃ ra₂₃ u (K.trans ku k₂) (K.trans ku k₃))
    {x₁ : Sec.{v, u} L₁ t k₁} {x₂ : Sec.{v, u} L₂ t k₂} {x₃ : Sec.{v, u} L₃ t k₃}
    (A : QRel D₁ D₂ R₁ R₂ ra₁₂ t k₁ k₂ x₁ x₂) (B : QRel D₂ D₃ R₂ R₃ ra₂₃ t k₂ k₃ x₂ x₃) :
    Loc t (fun u ku => QRel D₁ D₃ R₁ R₃ ra₁₃ u (K.trans ku k₁) (K.trans ku k₃) (rs x₁ ku) (rs x₃ ku)) := by
  obtain ⟨y₁, y₂, c₁, d₁, d₂, r₁₂, c₂⟩ := A
  obtain ⟨y₂', y₃, c₂', d₂', d₃, r₂₃, c₃⟩ := B
  have X := (qcl_transport (k' := k₃) hM₂₃ hTot hC (.trans (.symm c₂') c₂) t (K.refl t)).1 d₂' y₃ d₃ r₂₃
  exact Loc.mono (fun w kw ⟨v₃, cv, dv, rv⟩ => ⟨rs y₁ kw, v₃, qcl_res c₁ w kw, d₁.res w kw, dv,
    hT w kw _ _ _ (hM₁₂ _ _ _ _ _ r₁₂ w kw) rv, .trans (qcl_res c₃ w kw) cv⟩) X

/-- The relation of sections of trees for a larger relation of raw elements. -/
theorem SR_mono_rel {Q Q' : QHet.{v, u} L₁ L₂} (HQ : ∀ t k k' x y, Q t k k' x y → Q' t k k' x y) {q : K.P}
    {h₁ : K.le q p₁} {h₂ : K.le q p₂} {z₁ : Sec.{v, u} (LE.{v, u} L₁) q h₁} {z₂ : Sec.{v, u} (LE.{v, u} L₂) q h₂}
    (H : SR Q z₁ z₂) : SR Q' z₁ z₂ :=
  Loc.mono (fun _ _ G t kt => ⟨NR_mono_rel HQ _ _ t _ _ (G t kt).1, NR_mono_rel HQ _ _ t _ _ (G t kt).2⟩) H

/-- The relation of the elements of quotients is transitive at the stages below `q₀`, for all raw data, when at
these stages the relations of the underlying types compose (`hT`), the relation of the second and the third is total
from the second to the third (`hTot`) and their quotienting relations are compatible (`hC`); the relations of the
underlying types are stable under restriction (`hM₁₂`, `hM₂₃`). -/
theorem QRel.SR_trans {ra₁₂ : QHet.{v, u} L₁ L₂} {ra₂₃ : QHet.{v, u} L₂ L₃} {ra₁₃ : QHet.{v, u} L₁ L₃} (q₀ : K.P)
    (hT : ∀ t (k₁ : K.le t p₁) (k₂ : K.le t p₂) (k₃ : K.le t p₃) x y z, K.le t q₀ →
      ra₁₂ t k₁ k₂ x y → ra₂₃ t k₂ k₃ y z → ra₁₃ t k₁ k₃ x z)
    (hM₁₂ : ∀ t k k' x x', ra₁₂ t k k' x x' → ∀ w (kw : K.le w t),
      ra₁₂ w (K.trans kw k) (K.trans kw k') (rs x kw) (rs x' kw))
    (hM₂₃ : ∀ t k k' x x', ra₂₃ t k k' x x' → ∀ w (kw : K.le w t),
      ra₂₃ w (K.trans kw k) (K.trans kw k') (rs x kw) (rs x' kw))
    (hTot : ∀ t (k₂ : K.le t p₂) (k₃ : K.le t p₃), K.le t q₀ → QTot D₂ D₃ ra₂₃ t k₂ k₃)
    (hC : ∀ t (k₂ : K.le t p₂) (k₃ : K.le t p₃), K.le t q₀ → QCompat D₂ D₃ R₂ R₃ ra₂₃ t k₂ k₃)
    {q : K.P} {h₁ : K.le q p₁} {h₂ : K.le q p₂} {h₃ : K.le q p₃} {z₁ : Sec.{v, u} (LE.{v, u} L₁) q h₁}
    {z₂ : Sec.{v, u} (LE.{v, u} L₂) q h₂} {z₃ : Sec.{v, u} (LE.{v, u} L₃) q h₃} (hq : K.le q q₀)
    (A : SR (QRel D₁ D₂ R₁ R₂ ra₁₂) z₁ z₂) (B : SR (QRel D₂ D₃ R₂ R₃ ra₂₃) z₂ z₃) :
    SR (QRel D₁ D₃ R₁ R₃ ra₁₃) z₁ z₃ :=
  SR_trans_loc (E := fun t _ _ _ => K.le t q₀) (fun _ _ _ _ e _ ku => K.trans ku e)
    (fun _ _ _ _ _ _ _ e a b => QRel.comp (fun u ku x y z => hT u _ _ _ x y z (K.trans ku e)) hM₁₂ hM₂₃
      (fun u ku => hTot u _ _ (K.trans ku e)) (fun u ku => hC u _ _ (K.trans ku e)) a b) hq A B

/-- The relation of the elements of quotients is Euclidean at the stages below `q₀`, for all raw data, when at
these stages the relations of the underlying types are Euclidean (`hE`), the relation of the first and the third is
total from the first to the third (`hTot`) and their quotienting relations are compatible (`hC`); the relations of
the underlying types are stable under restriction (`hM₁₂`, `hM₁₃`). -/
theorem QRel.SR_euclid {ra₁₂ : QHet.{v, u} L₁ L₂} {ra₂₃ : QHet.{v, u} L₂ L₃} {ra₁₃ : QHet.{v, u} L₁ L₃} (q₀ : K.P)
    (hE : ∀ t (k₁ : K.le t p₁) (k₂ : K.le t p₂) (k₃ : K.le t p₃) x y z, K.le t q₀ →
      ra₁₂ t k₁ k₂ x y → ra₁₃ t k₁ k₃ x z → ra₂₃ t k₂ k₃ y z)
    (hM₁₂ : ∀ t k k' x x', ra₁₂ t k k' x x' → ∀ w (kw : K.le w t),
      ra₁₂ w (K.trans kw k) (K.trans kw k') (rs x kw) (rs x' kw))
    (hM₁₃ : ∀ t k k' x x', ra₁₃ t k k' x x' → ∀ w (kw : K.le w t),
      ra₁₃ w (K.trans kw k) (K.trans kw k') (rs x kw) (rs x' kw))
    (hTot : ∀ t (k₁ : K.le t p₁) (k₃ : K.le t p₃), K.le t q₀ → QTot D₁ D₃ ra₁₃ t k₁ k₃)
    (hC : ∀ t (k₁ : K.le t p₁) (k₃ : K.le t p₃), K.le t q₀ → QCompat D₁ D₃ R₁ R₃ ra₁₃ t k₁ k₃)
    {q : K.P} {h₁ : K.le q p₁} {h₂ : K.le q p₂} {h₃ : K.le q p₃} {z₁ : Sec.{v, u} (LE.{v, u} L₁) q h₁}
    {z₂ : Sec.{v, u} (LE.{v, u} L₂) q h₂} {z₃ : Sec.{v, u} (LE.{v, u} L₃) q h₃} (hq : K.le q q₀)
    (A : SR (QRel D₁ D₂ R₁ R₂ ra₁₂) z₁ z₂) (B : SR (QRel D₁ D₃ R₁ R₃ ra₁₃) z₁ z₃) :
    SR (QRel D₂ D₃ R₂ R₃ ra₂₃) z₂ z₃ :=
  QRel.SR_trans (ra₁₂ := ra₁₂.conv) (ra₂₃ := ra₁₃) (ra₁₃ := ra₂₃) q₀
    (fun t k₂ k₁ k₃ y x z ht a b => hE t k₁ k₂ k₃ x y z ht a b)
    (fun t k₂ k₁ y x a w kw => hM₁₂ t k₁ k₂ x y a w kw) hM₁₃ hTot hC hq
    (SR_mono_rel (fun t k₂ k₁ y x a => (QRel.symm_iff D₁ D₂ R₁ R₂ ra₁₂ t k₁ k₂ x y).1 a) ((SR_symm z₁ z₂).1 A)) B

variable {e₁₂ : (q : K.P) → K.le q p₁ → K.le q p₂ → Prop} {e₂₃ : (q : K.P) → K.le q p₂ → K.le q p₃ → Prop}
  {e₁₃ : (q : K.P) → K.le q p₁ → K.le q p₃ → Prop}

/-- The relation of the elements of quotients is transitive where the quotients are equal: the relations of the
underlying types compose where the underlying types are equal (`hT`) and are stable under restriction. -/
theorem QRel.SR_trans_eq {ra₁₂ : QHet.{v, u} L₁ L₂} {ra₂₃ : QHet.{v, u} L₂ L₃} {ra₁₃ : QHet.{v, u} L₁ L₃}
    (hT : ∀ t (k₁ : K.le t p₁) (k₂ : K.le t p₂) (k₃ : K.le t p₃) x y z, e₁₂ t k₁ k₂ → e₂₃ t k₂ k₃ →
      ra₁₂ t k₁ k₂ x y → ra₂₃ t k₂ k₃ y z → ra₁₃ t k₁ k₃ x z)
    (hM₁₂ : ∀ t k k' x x', ra₁₂ t k k' x x' → ∀ w (kw : K.le w t),
      ra₁₂ w (K.trans kw k) (K.trans kw k') (rs x kw) (rs x' kw))
    (hM₂₃ : ∀ t k k' x x', ra₂₃ t k k' x x' → ∀ w (kw : K.le w t),
      ra₂₃ w (K.trans kw k) (K.trans kw k') (rs x kw) (rs x' kw))
    {q : K.P} {h₁ : K.le q p₁} {h₂ : K.le q p₂} {h₃ : K.le q p₃} {z₁ : Sec.{v, u} (LE.{v, u} L₁) q h₁}
    {z₂ : Sec.{v, u} (LE.{v, u} L₂) q h₂} {z₃ : Sec.{v, u} (LE.{v, u} L₃) q h₃}
    (E12 : EqBodyQ D₁ D₂ R₁ R₂ ra₁₂ e₁₂ q h₁ h₂) (E23 : EqBodyQ D₂ D₃ R₂ R₃ ra₂₃ e₂₃ q h₂ h₃)
    (A : SR (QRel D₁ D₂ R₁ R₂ ra₁₂) z₁ z₂) (B : SR (QRel D₂ D₃ R₂ R₃ ra₂₃) z₂ z₃) :
    SR (QRel D₁ D₃ R₁ R₃ ra₁₃) z₁ z₃ :=
  SR_loc (Loc.mono (fun s k G => QRel.SR_trans s
    (fun t k₁ k₂ k₃ x y z ht a b => hT t k₁ k₂ k₃ x y z (G.1 t ht).1 (G.2 t ht).1 a b) hM₁₂ hM₂₃
    (fun t _ _ ht => (G.2 t ht).2.1) (fun t _ _ ht => (G.2 t ht).2.2.2) (K.refl s) (SR_mono A s k) (SR_mono B s k))
    (Loc.and (Loc.her E12) (Loc.her E23)))

/-- The relation of the elements of quotients is Euclidean where the quotients are equal: the relations of the
underlying types are Euclidean where the underlying types are equal (`hE`) and are stable under restriction. -/
theorem QRel.SR_euclid_eq {ra₁₂ : QHet.{v, u} L₁ L₂} {ra₂₃ : QHet.{v, u} L₂ L₃} {ra₁₃ : QHet.{v, u} L₁ L₃}
    (hE : ∀ t (k₁ : K.le t p₁) (k₂ : K.le t p₂) (k₃ : K.le t p₃) x y z, e₁₂ t k₁ k₂ → e₁₃ t k₁ k₃ →
      ra₁₂ t k₁ k₂ x y → ra₁₃ t k₁ k₃ x z → ra₂₃ t k₂ k₃ y z)
    (hM₁₂ : ∀ t k k' x x', ra₁₂ t k k' x x' → ∀ w (kw : K.le w t),
      ra₁₂ w (K.trans kw k) (K.trans kw k') (rs x kw) (rs x' kw))
    (hM₁₃ : ∀ t k k' x x', ra₁₃ t k k' x x' → ∀ w (kw : K.le w t),
      ra₁₃ w (K.trans kw k) (K.trans kw k') (rs x kw) (rs x' kw))
    {q : K.P} {h₁ : K.le q p₁} {h₂ : K.le q p₂} {h₃ : K.le q p₃} {z₁ : Sec.{v, u} (LE.{v, u} L₁) q h₁}
    {z₂ : Sec.{v, u} (LE.{v, u} L₂) q h₂} {z₃ : Sec.{v, u} (LE.{v, u} L₃) q h₃}
    (E12 : EqBodyQ D₁ D₂ R₁ R₂ ra₁₂ e₁₂ q h₁ h₂) (E13 : EqBodyQ D₁ D₃ R₁ R₃ ra₁₃ e₁₃ q h₁ h₃)
    (A : SR (QRel D₁ D₂ R₁ R₂ ra₁₂) z₁ z₂) (B : SR (QRel D₁ D₃ R₁ R₃ ra₁₃) z₁ z₃) :
    SR (QRel D₂ D₃ R₂ R₃ ra₂₃) z₂ z₃ :=
  SR_loc (Loc.mono (fun s k G => QRel.SR_euclid s
    (fun t k₁ k₂ k₃ x y z ht a b => hE t k₁ k₂ k₃ x y z (G.1 t ht).1 (G.2 t ht).1 a b) hM₁₂ hM₁₃
    (fun t _ _ ht => (G.2 t ht).2.1) (fun t _ _ ht => (G.2 t ht).2.2.2) (K.refl s) (SR_mono A s k) (SR_mono B s k))
    (Loc.and (Loc.her E12) (Loc.her E13)))

/-- The body of the equality of quotients is transitive, when its components are: where the underlying types are
equal, their equalities compose (`he`) and their relations compose (`hrT`) and are Euclidean (`hrE`); the relations
are stable under restriction. -/
theorem EqBodyQ.trans {r₁₂ : QHet.{v, u} L₁ L₂} {r₂₃ : QHet.{v, u} L₂ L₃} {r₁₃ : QHet.{v, u} L₁ L₃}
    (he : ∀ t k₁ k₂ k₃, e₁₂ t k₁ k₂ → e₂₃ t k₂ k₃ → e₁₃ t k₁ k₃)
    (hrT : ∀ t k₁ k₂ k₃ x y z, e₁₂ t k₁ k₂ → e₂₃ t k₂ k₃ → r₁₂ t k₁ k₂ x y → r₂₃ t k₂ k₃ y z → r₁₃ t k₁ k₃ x z)
    (hrE : ∀ t k₁ k₂ k₃ x y z, e₁₂ t k₁ k₂ → e₁₃ t k₁ k₃ → r₁₂ t k₁ k₂ x y → r₁₃ t k₁ k₃ x z → r₂₃ t k₂ k₃ y z)
    (hM₁₂ : ∀ t k₁ k₂ x y, r₁₂ t k₁ k₂ x y → ∀ w (kw : K.le w t),
      r₁₂ w (K.trans kw k₁) (K.trans kw k₂) (rs x kw) (rs y kw))
    (hM₂₃ : ∀ t k₂ k₃ y z, r₂₃ t k₂ k₃ y z → ∀ w (kw : K.le w t),
      r₂₃ w (K.trans kw k₂) (K.trans kw k₃) (rs y kw) (rs z kw))
    (hM₁₃ : ∀ t k₁ k₃ x z, r₁₃ t k₁ k₃ x z → ∀ w (kw : K.le w t),
      r₁₃ w (K.trans kw k₁) (K.trans kw k₃) (rs x kw) (rs z kw))
    {q : K.P} {h₁ : K.le q p₁} {h₂ : K.le q p₂} {h₃ : K.le q p₃}
    (H1 : EqBodyQ D₁ D₂ R₁ R₂ r₁₂ e₁₂ q h₁ h₂) (H2 : EqBodyQ D₂ D₃ R₂ R₃ r₂₃ e₂₃ q h₂ h₃) :
    EqBodyQ D₁ D₃ R₁ R₃ r₁₃ e₁₃ q h₁ h₃ := by
  refine Loc.mono (fun t k ⟨G1, G2⟩ => ?_) (Loc.and (Loc.her H1) (Loc.her H2))
  have A1 := G1 t (K.refl t)
  have A2 := G2 t (K.refl t)
  refine ⟨he t _ _ _ A1.1 A2.1, fun x d => ?_, fun x'' d'' => ?_, fun x y x'' y'' dx dy dx'' dy'' rx ry => ?_⟩
  · refine Loc.bind (A1.2.1 x d) (fun w kw G => ?_)
    obtain ⟨x', d', r'⟩ := G w (K.refl w)
    exact Loc.mono (fun w' kw' ⟨x'', d'', r''⟩ => ⟨x'', d'',
      hrT w' _ _ _ _ _ _ (G1 w' (K.trans kw' kw)).1 (G2 w' (K.trans kw' kw)).1 (hM₁₂ w _ _ _ _ r' w' kw') r''⟩)
      ((G2 w kw).2.1 x' d')
  · refine Loc.bind (A2.2.2.1 x'' d'') (fun w kw G => ?_)
    obtain ⟨x', d', r'⟩ := G w (K.refl w)
    exact Loc.mono (fun w' kw' ⟨x, d, r''⟩ => ⟨x, d,
      hrT w' _ _ _ _ _ _ (G1 w' (K.trans kw' kw)).1 (G2 w' (K.trans kw' kw)).1 r'' (hM₂₃ w _ _ _ _ r' w' kw')⟩)
      ((G1 w kw).2.2.1 x' d')
  · have P : Loc t (fun w kw => ∃ x₂ y₂ : Sec.{v, u} L₂ w (K.trans kw (K.trans k h₂)),
        QHer D₂ w (K.trans kw (K.trans k h₂)) x₂ ∧ QHer D₂ w (K.trans kw (K.trans k h₂)) y₂ ∧
        r₁₂ w (K.trans kw (K.trans k h₁)) (K.trans kw (K.trans k h₂)) (rs x kw) x₂ ∧
        r₁₂ w (K.trans kw (K.trans k h₁)) (K.trans kw (K.trans k h₂)) (rs y kw) y₂) := by
      refine Loc.bind (A1.2.1 x dx) (fun w kw G => ?_)
      obtain ⟨x₂, dx₂, rx₂⟩ := G w (K.refl w)
      exact Loc.mono (fun w' kw' ⟨y₂, dy₂, ry₂⟩ => ⟨rs x₂ kw', y₂, dx₂.res w' kw', dy₂,
        hM₁₂ w _ _ _ _ rx₂ w' kw', ry₂⟩) ((G1 w kw).2.1 (rs y kw) (dy.res w kw))
    have key : ∀ w (kw : K.le w t) (x₂ y₂ : Sec.{v, u} L₂ w (K.trans kw (K.trans k h₂))),
        QHer D₂ w (K.trans kw (K.trans k h₂)) x₂ → QHer D₂ w (K.trans kw (K.trans k h₂)) y₂ →
        r₁₂ w (K.trans kw (K.trans k h₁)) (K.trans kw (K.trans k h₂)) (rs x kw) x₂ →
        r₁₂ w (K.trans kw (K.trans k h₁)) (K.trans kw (K.trans k h₂)) (rs y kw) y₂ →
        (Loc w (fun a ka => R₁ a (K.trans (K.trans ka kw) (K.trans k h₁)) (rs x (K.trans ka kw))
            (rs y (K.trans ka kw))) ↔
          Loc w (fun a ka => R₃ a (K.trans (K.trans ka kw) (K.trans k h₃)) (rs x'' (K.trans ka kw))
            (rs y'' (K.trans ka kw)))) := by
      intro w kw x₂ y₂ dx₂ dy₂ rx₂ ry₂
      have e12 := (G1 w kw).1
      have e13 := he w _ _ _ e12 (G2 w kw).1
      have i1 := (G1 w kw).2.2.2 (rs x kw) (rs y kw) x₂ y₂ (dx.res w kw) (dy.res w kw) dx₂ dy₂ rx₂ ry₂
      have i2 := (G2 w kw).2.2.2 x₂ y₂ (rs x'' kw) (rs y'' kw) dx₂ dy₂ (dx''.res w kw) (dy''.res w kw)
        (hrE w _ _ _ _ _ _ e12 e13 rx₂ (hM₁₃ t _ _ _ _ rx w kw))
        (hrE w _ _ _ _ _ _ e12 e13 ry₂ (hM₁₃ t _ _ _ _ ry w kw))
      exact ⟨fun a => i2.1 (i1.1 a), fun b => i1.2 (i2.2 b)⟩
    refine ⟨fun H => Loc.bind P (fun w kw G => ?_), fun H => Loc.bind P (fun w kw G => ?_)⟩
    · obtain ⟨x₂, y₂, dx₂, dy₂, rx₂, ry₂⟩ := G w (K.refl w)
      exact (key w kw x₂ y₂ dx₂ dy₂ rx₂ ry₂).1 (Loc.res H w kw)
    · obtain ⟨x₂, y₂, dx₂, dy₂, rx₂, ry₂⟩ := G w (K.refl w)
      exact (key w kw x₂ y₂ dx₂ dy₂ rx₂ ry₂).2 (Loc.res H w kw)

/-- The body of the equality of quotients is Euclidean, when its components are: where the underlying types are
equal, their equalities are Euclidean (`he`) and their relations are Euclidean (`hrE`) and compose (`hrT`); the
relations are stable under restriction. -/
theorem EqBodyQ.euclid {r₁₂ : QHet.{v, u} L₁ L₂} {r₂₃ : QHet.{v, u} L₂ L₃} {r₁₃ : QHet.{v, u} L₁ L₃}
    (he : ∀ t k₁ k₂ k₃, e₁₂ t k₁ k₂ → e₁₃ t k₁ k₃ → e₂₃ t k₂ k₃)
    (hrE : ∀ t k₁ k₂ k₃ x y z, e₁₂ t k₁ k₂ → e₁₃ t k₁ k₃ → r₁₂ t k₁ k₂ x y → r₁₃ t k₁ k₃ x z → r₂₃ t k₂ k₃ y z)
    (hrT : ∀ t k₁ k₂ k₃ x y z, e₁₂ t k₁ k₂ → e₂₃ t k₂ k₃ → r₁₂ t k₁ k₂ x y → r₂₃ t k₂ k₃ y z → r₁₃ t k₁ k₃ x z)
    (hM₁₂ : ∀ t k₁ k₂ x y, r₁₂ t k₁ k₂ x y → ∀ w (kw : K.le w t),
      r₁₂ w (K.trans kw k₁) (K.trans kw k₂) (rs x kw) (rs y kw))
    (hM₂₃ : ∀ t k₂ k₃ y z, r₂₃ t k₂ k₃ y z → ∀ w (kw : K.le w t),
      r₂₃ w (K.trans kw k₂) (K.trans kw k₃) (rs y kw) (rs z kw))
    (hM₁₃ : ∀ t k₁ k₃ x z, r₁₃ t k₁ k₃ x z → ∀ w (kw : K.le w t),
      r₁₃ w (K.trans kw k₁) (K.trans kw k₃) (rs x kw) (rs z kw))
    {q : K.P} {h₁ : K.le q p₁} {h₂ : K.le q p₂} {h₃ : K.le q p₃}
    (H1 : EqBodyQ D₁ D₂ R₁ R₂ r₁₂ e₁₂ q h₁ h₂) (H2 : EqBodyQ D₁ D₃ R₁ R₃ r₁₃ e₁₃ q h₁ h₃) :
    EqBodyQ D₂ D₃ R₂ R₃ r₂₃ e₂₃ q h₂ h₃ :=
  EqBodyQ.trans (r₁₂ := r₁₂.conv) (r₂₃ := r₁₃) (r₁₃ := r₂₃) (e₁₂ := fun t k₂ k₁ => e₁₂ t k₁ k₂) (e₂₃ := e₁₃)
    (e₁₃ := e₂₃) (fun t k₂ k₁ k₃ a b => he t k₁ k₂ k₃ a b)
    (fun t k₂ k₁ k₃ y x z a b ra rb => hrE t k₁ k₂ k₃ x y z a b ra rb)
    (fun t k₂ k₁ k₃ y x z a b ra rb => hrT t k₁ k₂ k₃ x y z a b ra rb)
    (fun t k₂ k₁ y x a w kw => hM₁₂ t k₁ k₂ x y a w kw) hM₁₃ hM₂₃
    (EqBodyQ.symm (r' := r₁₂.conv) (e' := fun t k₂ k₁ => e₁₂ t k₁ k₂) (fun _ _ _ _ _ => ⟨fun a => a, fun a => a⟩)
      (fun _ _ _ a => a) H1) H2

end Trans

/-! ## Amalgamation for a relation of trees that is a partial equivalence relation below a stage -/

section Glue

variable {p : K.P} {L : ∀ q, K.le q p → Type (max v u)}

/-- The relation of the trees is symmetric and transitive at the stages below `q₀`. -/
structure NPer (Q : QHet.{v, u} L L) (q₀ : K.P) : Prop where
  /-- Symmetry. -/
  symm : ∀ {s : K.P} {hs : K.le s p} (τ : LE.{v, u} L s hs) {s' : K.P} {hs' : K.le s' p} (τ' : LE.{v, u} L s' hs')
    (t : K.P) (kt : K.le t s) (kt' : K.le t s'), K.le t q₀ → NR Q τ τ' t kt kt' → NR Q τ' τ t kt' kt
  /-- Transitivity. -/
  trans : ∀ {s₁ : K.P} {hs₁ : K.le s₁ p} (τ₁ : LE.{v, u} L s₁ hs₁) {s₂ : K.P} {hs₂ : K.le s₂ p}
    (τ₂ : LE.{v, u} L s₂ hs₂) {s₃ : K.P} {hs₃ : K.le s₃ p} (τ₃ : LE.{v, u} L s₃ hs₃) (t : K.P) (k₁ : K.le t s₁)
    (k₂ : K.le t s₂) (k₃ : K.le t s₃), K.le t q₀ → NR Q τ₁ τ₂ t k₁ k₂ → NR Q τ₂ τ₃ t k₂ k₃ → NR Q τ₁ τ₃ t k₁ k₃

variable {E : QPred.{v, u} L} {Q : QHet.{v, u} L L} {q₀ : K.P}

/-- A tree that is an element and is related to every component of a family over a cover is related to the gluing
of the family, at the stages below `q₀`. -/
theorem NR_gn_right_of (P : NPer Q q₀) {s : K.P} {hs : K.le s p} (τ : LE.{v, u} L s hs) :
    elN E Q τ → ∀ {s' : K.P} {hs' : K.le s' p} (C' : Cover K s')
      (c' : ∀ u (k : K.le u s'), C'.C u k → LE.{v, u} L u (K.trans k hs')) (t : K.P) (kt : K.le t s)
      (kt' : K.le t s'), K.le t q₀ →
      (∀ u (ku : K.le u t) (m' : C'.C u (K.trans ku kt')), NR Q τ (c' u _ m') u (K.trans ku kt) (K.refl u)) →
      NR Q τ (.gn C' c' : LE.{v, u} L s' hs') t kt kt' := by
  induction τ with
  | ret x => exact fun _ s' hs' C' c' t kt kt' _ P' => Loc.unit fun u ku m' => P' u ku m'
  | @gn s₀ h₀ C c ih =>
    intro e s' hs' C' c' t kt kt' hq P'
    have elim : ∀ {s'' : K.P} {hs'' : K.le s'' p} (τ' : LE.{v, u} L s'' hs'') (w : K.P) (k1 : K.le w s₀)
        (k2 : K.le w s''), K.le w q₀ → NR Q (.gn C c : LE.{v, u} L s₀ h₀) τ' w k1 k2 →
        Loc w (fun a ka => ∀ m : C.C a (K.trans ka k1), NR Q (c a _ m) τ' a (K.refl a) (K.trans ka k2)) := by
      intro s'' hs'' τ'
      cases τ' with
      | ret x' => exact fun w k1 k2 _ A => A
      | gn C'' c'' =>
        exact fun w k1 k2 hw A => Loc.mono (fun a ka G m =>
          ih a _ m (e.1 a _ m) C'' c'' a _ _ (K.trans ka hw) (fun b kb m'' => ((G b kb).1 m m''))) A
    refine Loc.unit fun u ku w kw => ⟨fun m m' => ?_, fun m m' => ?_⟩
    · exact NR_loc _ _ (Loc.mono (fun a ka G =>
        P.trans _ _ _ a _ _ _ (K.trans ka (K.trans kw (K.trans ku hq)))
          (e.2 u _ m a (K.trans ka kw) (C.mono u a _ (K.trans ka kw) m))
          (G (C.mono u a _ (K.trans ka kw) m)))
        (elim _ w _ _ (K.trans kw (K.trans ku hq)) (P' w (K.trans kw ku) m')))
    · exact NR_loc _ _ (Loc.mono (fun a ka G =>
        P.trans _ _ _ a _ _ _ (K.trans ka (K.trans kw (K.trans ku hq)))
          (e.2 w _ m a ka (C.mono w a _ ka m)) (G (C.mono w a _ ka m)))
        (Loc.res (elim _ u _ _ (K.trans ku hq) (P' u ku m')) w kw))

variable {q : K.P} {h : K.le q p} {V : Cover K q}
  {g : ∀ s (k : K.le s q), V.C s k → Sec.{v, u} (LE.{v, u} L) s (K.trans k h)}

/-- In a compatible family of elements, a tree of a member is related to the trees of the later members. -/
theorem glS_aux_of (P : NPer Q q₀) (hq : K.le q q₀) (hel : ∀ s k m, elS E Q (g s k m))
    (hc : ∀ s (k : K.le s q) (m : V.C s k) t (kt : K.le t s) (m' : V.C t (K.trans kt k)),
      SR Q (rs (g s k m) kt) (g t (K.trans kt k) m'))
    (s : K.P) (k : K.le s q) (m : V.C s k) (b : K.P) (kb : K.le b s) (u : K.P) (ku : K.le u b)
    (m' : V.C u (K.trans (K.trans ku kb) k)) :
    NR Q (g s k m b kb) (g u _ m' u (K.refl u)) u ku (K.refl u) :=
  NR_loc _ _ (Loc.mono (fun a ka G =>
    have ha : K.le a q₀ := K.trans ka (K.trans ku (K.trans kb (K.trans k hq)))
    P.trans _ _ _ a _ _ _ ha (P.trans _ _ _ a _ _ _ ha ((hel s k m b kb).2 a (K.trans ka ku)) (G a (K.refl a)).1)
      (P.symm _ _ a _ _ ha ((hel u _ m' u (K.refl u)).2 a ka))) (hc s k m u (K.trans ku kb) m'))

/-- The amalgamation of a compatible family of elements at a stage below `q₀` is an element. -/
theorem glS_el_of (P : NPer Q q₀) (hq : K.le q q₀) (hel : ∀ s k m, elS E Q (g s k m))
    (hc : ∀ s (k : K.le s q) (m : V.C s k) t (kt : K.le t s) (m' : V.C t (K.trans kt k)),
      SR Q (rs (g s k m) kt) (g t (K.trans kt k) m')) : elS E Q (glS (h := h) V g) :=
  fun _ k => ⟨(⟨fun u _ m => (hel u _ m u (K.refl u)).1,
      fun u _ m w kw m' => glS_aux_of (h := h) P hq hel hc u _ m u (K.refl u) w kw m'⟩ : _ ∧ _),
    fun _ kt => Loc.unit fun u ku w kw =>
      ⟨fun m m' => glS_aux_of (h := h) P hq hel hc u _ m u (K.refl u) w kw m',
        fun m m' => P.symm _ _ w _ _ (K.trans kw (K.trans ku (K.trans kt (K.trans k hq))))
          (glS_aux_of (h := h) P hq hel hc u _ m' u (K.refl u) w kw m)⟩⟩

/-- Every member of a compatible family of elements at a stage below `q₀` is related to the restriction of the
amalgamation. -/
theorem glS_spec_of (P : NPer Q q₀) (hq : K.le q q₀) (hel : ∀ s k m, elS E Q (g s k m))
    (hc : ∀ s (k : K.le s q) (m : V.C s k) t (kt : K.le t s) (m' : V.C t (K.trans kt k)),
      SR Q (rs (g s k m) kt) (g t (K.trans kt k) m'))
    (s : K.P) (k : K.le s q) (m : V.C s k) : SR Q (g s k m) (rs (glS (h := h) V g) k) :=
  Loc.unit fun a ka b kb =>
    ⟨NR_gn_right_of P _ (hel s k m a ka).1 _ _ b kb (K.refl b) (K.trans kb (K.trans ka (K.trans k hq)))
        (fun u ku m' => glS_aux_of (h := h) P hq hel hc s k m a ka u (K.trans ku kb) m'),
      NR_gn_right_of P _ (hel s k m b (K.trans kb ka)).1 _ _ b (K.refl b) kb
        (K.trans kb (K.trans ka (K.trans k hq)))
        (fun u ku m' => glS_aux_of (h := h) P hq hel hc s k m b (K.trans kb ka) u ku m')⟩

end Glue

/-! ## One quotient -/

section One

variable {p : K.P} {L : ∀ q, K.le q p → Type (max v u)} {D : QPred.{v, u} L} {R : QEqv.{v, u} L}
  {ra : QHet.{v, u} L L}

omit [Topology K] in
/-- The relation of the raw elements of a quotient is symmetric when the relation of the underlying type is. -/
theorem QRel.symm_self (hs : ∀ t k k' x y, ra t k k' x y → ra t k' k y x) (t : K.P) (k k' : K.le t p)
    (x : Sec.{v, u} L t k) (y : Sec.{v, u} L t k') (H : QRel D D R R ra t k k' x y) : QRel D D R R ra t k' k y x :=
  H.elim fun a H => H.elim fun b H => ⟨b, a, H.2.2.2.2, H.2.2.1, H.2.1, hs _ _ _ _ _ H.2.2.2.1, H.1⟩

/-- The relation of the trees of a quotient is symmetric and transitive at the stages below `q₀`, when the relation
of the underlying type is symmetric (`hs`), stable under restriction (`hM`) and, below `q₀`, transitive (`ht`) and
total on the hereditary domain (`hTot`), and the quotienting relation is compatible with it (`hC`). -/
theorem QRel.nper (q₀ : K.P) (hs : ∀ t k k' x y, ra t k k' x y → ra t k' k y x)
    (ht : ∀ t (k₁ k₂ k₃ : K.le t p) x y z, K.le t q₀ → ra t k₁ k₂ x y → ra t k₂ k₃ y z → ra t k₁ k₃ x z)
    (hM : ∀ t k k' x x', ra t k k' x x' → ∀ w (kw : K.le w t),
      ra w (K.trans kw k) (K.trans kw k') (rs x kw) (rs x' kw))
    (hTot : ∀ t (k k' : K.le t p), K.le t q₀ → QTot D D ra t k k')
    (hC : ∀ t (k k' : K.le t p), K.le t q₀ → QCompat D D R R ra t k k') : NPer (QRel D D R R ra) q₀ :=
  ⟨fun τ _ _ τ' t kt kt' _ A =>
      NR_mono_rel (fun t k k' x y a => QRel.symm_self hs t k' k y x a) τ' τ t kt' kt (NR_symm_mp τ τ' t kt kt' A),
    fun τ₁ _ _ τ₂ _ _ τ₃ t k₁ k₂ k₃ hq A B =>
      NR_trans_loc (E := fun t _ _ _ => K.le t q₀) (fun _ _ _ _ e _ ku => K.trans ku e)
        (fun _ _ _ _ _ _ _ e a b => QRel.comp (fun u ku x y z => ht u _ _ _ x y z (K.trans ku e)) hM hM
          (fun u ku => hTot u _ _ (K.trans ku e)) (fun u ku => hC u _ _ (K.trans ku e)) a b)
        τ₂ τ₁ τ₃ t k₁ k₂ k₃ hq A B⟩

variable {q : K.P} {h : K.le q p}

/-- The amalgamation of a compatible family of elements of a quotient is an element, at a stage below `q₀`. The
elements are the hereditarily compatible sections of local elements with leaves in the hereditary domain. -/
theorem QRel.glS_el {q₀ : K.P} (P : NPer (QRel D D R R ra) q₀) (hq : K.le q q₀) {V : Cover K q}
    {g : ∀ s (k : K.le s q), V.C s k → Sec.{v, u} (LE.{v, u} L) s (K.trans k h)}
    (hel : ∀ s k m, elS (QHer D) (QRel D D R R ra) (g s k m))
    (hc : ∀ s (k : K.le s q) (m : V.C s k) t (kt : K.le t s) (m' : V.C t (K.trans kt k)),
      SR (QRel D D R R ra) (rs (g s k m) kt) (g t (K.trans kt k) m')) :
    elS (QHer D) (QRel D D R R ra) (glS (h := h) V g) :=
  glS_el_of P hq hel hc

/-- Every member of a compatible family of elements of a quotient is related to the restriction of the
amalgamation, at a stage below `q₀`. -/
theorem QRel.glS_spec {q₀ : K.P} (P : NPer (QRel D D R R ra) q₀) (hq : K.le q q₀) {V : Cover K q}
    {g : ∀ s (k : K.le s q), V.C s k → Sec.{v, u} (LE.{v, u} L) s (K.trans k h)}
    (hel : ∀ s k m, elS (QHer D) (QRel D D R R ra) (g s k m))
    (hc : ∀ s (k : K.le s q) (m : V.C s k) t (kt : K.le t s) (m' : V.C t (K.trans kt k)),
      SR (QRel D D R R ra) (rs (g s k m) kt) (g t (K.trans kt k) m'))
    (s : K.P) (k : K.le s q) (m : V.C s k) : SR (QRel D D R R ra) (g s k m) (rs (glS (h := h) V g) k) :=
  glS_spec_of P hq hel hc s k m

/-- The relation of the underlying type is reflexive on the hereditary domain at the stages below `q₀`, when it is
symmetric, local and, below `q₀`, transitive and total on the hereditary domain. -/
theorem QTot.refl {q₀ : K.P} (hs : ∀ t k k' x y, ra t k k' x y → ra t k' k y x)
    (ht : ∀ t (k₁ k₂ k₃ : K.le t p) x y z, K.le t q₀ → ra t k₁ k₂ x y → ra t k₂ k₃ y z → ra t k₁ k₃ x z)
    (hL : ∀ t (k k' : K.le t p) x y, Loc t (fun w kw => ra w (K.trans kw k) (K.trans kw k') (rs x kw) (rs y kw)) →
      ra t k k' x y)
    (hTot : ∀ t (k k' : K.le t p), K.le t q₀ → QTot D D ra t k k')
    (t : K.P) (k : K.le t p) (hq : K.le t q₀) (x : Sec.{v, u} L t k) (d : QHer D t k x) : ra t k k x x :=
  hL t k k x x (Loc.mono (fun w kw ⟨_, _, r⟩ => ht w _ _ _ _ _ _ (K.trans kw hq) r (hs _ _ _ _ _ r))
    (hTot t k k hq x d))

/-- The unit of a raw element of the hereditary domain is an element of the quotient, when the relation of the
underlying type is reflexive on the hereditary domain. -/
theorem QRel.elS_pure (hr : ∀ t k x, QHer D t k x → ra t k k x x) {x : Sec.{v, u} L q h} (d : QHer D q h x) :
    elS (QHer D) (QRel D D R R ra) (LE.pure x) :=
  Sheaf.Glue.LE.elS_pure (fun _ _ _ e u ku => e.res u ku)
    (fun t k x e => ⟨x, x, .refl x, e, e, hr t k x e, .refl x⟩) d

/-- Two units are related in the quotient exactly when, on a cover, chains of steps lead from the restrictions of
the two raw elements to two raw elements of the hereditary domain related by the relation of the underlying type.
No hypothesis is needed. -/
theorem QRel.SR_pure {p' : K.P} {L' : ∀ q, K.le q p' → Type (max v u)} {D' : QPred.{v, u} L'} {R' : QEqv.{v, u} L'}
    {r : QHet.{v, u} L L'} {h' : K.le q p'} (x : Sec.{v, u} L q h) (x' : Sec.{v, u} L' q h') :
    SR (QRel D D' R R' r) (LE.pure x) (LE.pure x') ↔
      Loc q (fun s k => QRel D D' R R' r s (K.trans k h) (K.trans k h') (rs x k) (rs x' k)) :=
  Sheaf.Glue.LE.SR_pure x x'

/-- The units of two raw elements joined by a step are related in the quotient, when the relation of the underlying
type is reflexive on the hereditary domain. -/
theorem QRel.SR_pure_of_step (hr : ∀ t k x, QHer D t k x → ra t k k x x) {x y : Sec.{v, u} L q h}
    (H : QStep D R q h x y) : SR (QRel D D R R ra) (LE.pure x) (LE.pure y) :=
  (QRel.SR_pure x y).2 (Loc.unit fun s k =>
    have dy : QHer D s (K.trans k h) (rs y k) := fun u ku => (H u (K.trans ku k)).2.1
    ⟨rs y k, rs y k, .base (H.res s k), dy, dy, hr _ _ _ dy, .refl _⟩)

/-- The units of two raw elements of the hereditary domain that are related, on a cover, by the relation of the
underlying type are related in the quotient. -/
theorem QRel.SR_pure_of_ra {x y : Sec.{v, u} L q h} (dx : QHer D q h x) (dy : QHer D q h y)
    (H : Loc q (fun s k => ra s (K.trans k h) (K.trans k h) (rs x k) (rs y k))) :
    SR (QRel D D R R ra) (LE.pure x) (LE.pure y) :=
  (QRel.SR_pure x y).2 (Loc.mono (fun s k G => ⟨rs x k, rs y k, .refl _, dx.res s k, dy.res s k, G, .refl _⟩) H)

/-! ## Two tests: the total and the empty relation -/

/-- In the quotient by the total relation the units of all raw elements of the hereditary domain are related. -/
theorem QRel.SR_pure_true (hr : ∀ t k x, QHer D t k x → ra t k k x x) {x y : Sec.{v, u} L q h}
    (dx : QHer D q h x) (dy : QHer D q h y) :
    SR (QRel D D (fun _ _ _ _ => True) (fun _ _ _ _ => True) ra) (LE.pure x) (LE.pure y) :=
  QRel.SR_pure_of_step hr (fun u ku => ⟨dx u ku, dy u ku, trivial⟩)

omit [Topology K] in
/-- A chain of steps of the empty relation is an equality. -/
theorem qcl_false {t : K.P} {k : K.le t p} {x y : Sec.{v, u} L t k}
    (c : QCl (QStep D (fun _ _ _ _ => False) t k) x y) : x = y := by
  induction c with
  | base h => exact (h t (K.refl t)).2.2.elim
  | refl x => exact rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- In the quotient by the empty relation two units are related exactly when, on a cover, the restrictions of the two
raw elements are in the hereditary domain and are related by the relation of the underlying type. No hypothesis is
needed. -/
theorem QRel.SR_pure_false (x y : Sec.{v, u} L q h) :
    SR (QRel D D (fun _ _ _ _ => False) (fun _ _ _ _ => False) ra) (LE.pure x) (LE.pure y) ↔
      Loc q (fun s k => QHer D s (K.trans k h) (rs x k) ∧ QHer D s (K.trans k h) (rs y k) ∧
        ra s (K.trans k h) (K.trans k h) (rs x k) (rs y k)) :=
  ⟨fun H => Loc.mono (fun s k ⟨a, b, c, da, db, r, c'⟩ => by
      cases qcl_false c
      cases qcl_false c'
      exact ⟨da, db, r⟩) ((QRel.SR_pure x y).1 H),
    fun H => (QRel.SR_pure x y).2 (Loc.mono (fun s k G => ⟨rs x k, rs y k, .refl _, G.1, G.2.1, G.2.2, .refl _⟩) H)⟩

/-- In the quotient by the empty relation the units of two raw elements of the hereditary domain are related exactly
when the two raw elements are related, on a cover, by the relation of the underlying type. -/
theorem QRel.SR_pure_false_el {x y : Sec.{v, u} L q h} (dx : QHer D q h x) (dy : QHer D q h y) :
    SR (QRel D D (fun _ _ _ _ => False) (fun _ _ _ _ => False) ra) (LE.pure x) (LE.pure y) ↔
      Loc q (fun s k => ra s (K.trans k h) (K.trans k h) (rs x k) (rs y k)) :=
  ⟨fun H => Loc.mono (fun _ _ G => G.2.2) ((QRel.SR_pure_false x y).1 H),
    fun H => (QRel.SR_pure_false x y).2 (Loc.mono (fun s k G => ⟨dx.res s k, dy.res s k, G⟩) H)⟩

end One

end Sheaf.Glue
