/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Sheaf.Glue.SheafBase
import Sheaf.Glue.BaseFamilies
import Sheaf.Glue.Constant
import Sheaf.Glue.Quot
import Sheaf.Glue.Tree

/-!
# Non-degeneracy of the base families, the local elements, the trees and the quotient

Every relation of this directory is a property that holds on a cover, and where the empty sieve covers a stage every
such property holds. This file checks, on the definitions themselves, that nothing else collapses.

* `triv K`: the trivial topology of a preorder, where a property holds on a cover exactly when it holds at every
  stage below (`loc_iff`) and the empty sieve covers no stage (`not_bot`). Over it:
  the booleans have exactly two elements up to the relation, and they are not related (`bool_ne`, `bool_refl`,
  `bool_two`); the elements are not all raw elements (`const_pure_not_el`); the propositions "true" and "the empty
  sieve covers" are not related (`omega_top_ne_bot`); the summands of a sum are apart (`sum_r_apart`,
  `sum_e_apart`); two codes of constant sheaves with different indices are not equal (`const_e_apart`); the relation
  of two units of local elements is the relation of the raw elements at every stage (`sr_pure_iff`); two nodes with
  different shapes, and two nodes with the same shape and different subtrees, are not related (`tr_shape_apart`,
  `tr_subtree_apart`).
* The quotient, for every topology: a chain of steps preserves every invariant of the quotienting relation
  (`qcl_inv`, `qrel_inv`), so the quotient identifies no more than the relation asks; the quotient by the identity
  relation is the underlying relation on the domain (`qrel_eq_iff`); a quotient that identifies two of three values
  (`quot_step`, `quot_apart`).
* `botTop`: the topology of the chain of two stages in which the empty sieve covers the later stage. All relations
  are total at the later stage and only there (`bot_true`, `not_bot_false`, `loc_false_iff`, `botTop_bool_true`,
  `botTop_bool_false`, `botTop_omega_false`, `botTop_sum_false`).
* The family of a type over a context, at two elements of the context with no edge between their restrictions: the
  relation along the edges alone is total there (`crel_of_no_edge`), while the codes are not equal (`ctx_e_apart`).
  The relation of the base family contains the equality of the codes, so there it holds only where the empty sieve
  covers (`ctx_r_bot_of_no_edge`, `ctx_r_bot`) and, for the trivial topology, nowhere (`ctx_r_apart`); where the
  empty sieve covers it holds (`ctx_r_of_bot`). As for the constant sheaves and for the sum, related elements have
  equal codes (`Base.ofSheafCtx_r_e`).
* `targetOfBase`: a base code that is equal to itself, of a base family with amalgamation, is a target of the
  elimination of local elements; `boolNot`, `boolNot_true`: the negation of the booleans by case analysis, and its
  value at `true`.
-/

set_option autoImplicit false

universe v u

namespace Sheaf.Glue.Checks

open Sheaf Sheaf.Glue Sheaf.Glue.LE

/-- The trivial topology: the closure of a sieve is the sieve. -/
@[reducible] def triv (K : BasePreorder.{v}) : Topology K where
  j := fun S => S
  j_res := fun _ _ _ => Iff.rfl
  mono := fun _ _ H q h x => H q h x
  unit := fun _ _ _ x => x
  idem := fun _ _ _ x => x
  meet := fun _ _ _ _ x y => ⟨x, y⟩

/-- The chain of two stages: `true` is later than `false`. -/
@[reducible] def K2 : BasePreorder.{0} where
  P := Bool
  le := fun q p => p = true → q = true
  refl := fun _ h => h
  trans := fun h h' e => h (h' e)

/-- The later stage is below every stage. -/
theorem K2.bot (q : Bool) : K2.le true q := fun _ => rfl

/-! ## The trivial topology -/

section Triv

attribute [local instance] triv

variable {K : BasePreorder.{v}}

/-- For the trivial topology, a property holds on a cover exactly when it holds at every stage below. -/
theorem loc_iff {q : K.P} (G : ∀ s, K.le s q → Prop) : Loc q G ↔ ∀ s k, G s k :=
  ⟨fun H s k => H s k, fun H s _ => H s _⟩

/-- For the trivial topology the empty sieve covers no stage. -/
theorem not_bot (q : K.P) : ¬ Bot q :=
  fun H => H q (K.refl q)

/-! ### The booleans -/

/-- The booleans `true` and `false` are not related, at any stage. -/
theorem bool_ne {p p' : K.P} (q : K.P) (h : K.le q p) (h' : K.le q p') :
    ¬ (Base.bool.{v, u} (K := K)).r PUnit.unit PUnit.unit q h h' (Base.boolEl.{v, u} true q h)
      (Base.boolEl.{v, u} false q h') :=
  fun H => not_bot q ((Base.bool_true_false q h h').1 H)

/-- A boolean is related to itself: the relation of the booleans is not empty. -/
theorem bool_refl {p : K.P} (b : Bool) (q : K.P) (h : K.le q p) :
    (Base.bool.{v, u} (K := K)).r PUnit.unit PUnit.unit q h h (Base.boolEl.{v, u} b q h)
      (Base.boolEl.{v, u} b q h) :=
  Base.Strict.el_rel (Bs := Base.bool.{v, u} (K := K))
    (Base.constEl_el (X := fun _ : PUnit.{max v u + 1} => ULift.{max v u} Bool) (i := PUnit.unit) ⟨b⟩ q h)

/-- Every element of the booleans is related to `true` or to `false`: there are exactly two elements. -/
theorem bool_two {p : K.P} (q : K.P) (h : K.le q p) (z : Sec.{v, u} ((Base.bool.{v, u} (K := K)).L PUnit.unit) q h)
    (hz : Base.Strict.el (Bs := Base.bool.{v, u} (K := K)) PUnit.unit q h z) :
    (Base.bool.{v, u} (K := K)).r PUnit.unit PUnit.unit q h h z (Base.boolEl.{v, u} true q h) ∨
      (Base.bool.{v, u} (K := K)).r PUnit.unit PUnit.unit q h h z (Base.boolEl.{v, u} false q h) :=
  ((Base.const_locally_const (X := fun _ : PUnit.{max v u + 1} => ULift.{max v u} Bool) (i := PUnit.unit) q h z
    hz) q (K.refl q)).elim fun a A =>
      match a, A with
      | ⟨true⟩, A => Or.inl A
      | ⟨false⟩, A => Or.inr A

/-- Two codes of constant sheaves with different indices are not equal. -/
theorem const_e_apart {ι : Type (max v u)} (X : ι → Type (max v u)) {i j : ι} (ne : i = j → False) {p p' : K.P}
    (q : K.P) (h : K.le q p) (h' : K.le q p') : ¬ (Base.const.{v, u} X (K := K)).e i j q h h' :=
  fun H => ne (H q (K.refl q))

/-! ### The propositions and the sum -/

/-- The propositions "true" and "the empty sieve covers" are not related. -/
theorem omega_top_ne_bot {p p' : K.P} (t : (Base.omega.{v, u} (K := K)).T p)
    (t' : (Base.omega.{v, u} (K := K)).T p') (q : K.P) (h : K.le q p) (h' : K.le q p') :
    ¬ Base.omega.r t t' q h h' (oTop.{v, u} q) (oBot.{v, u} q) :=
  fun H => not_bot q ((Base.omega_r_top_bot t t' q h h').1 H)

/-- No element of one summand is related to an element of the other. -/
theorem sum_r_apart {B₁ B₂ : Base.{v, u} K} {p p' : K.P} (a : B₁.T p) (b : B₂.T p') (q : K.P) (h : K.le q p)
    (h' : K.le q p') (x : Sec.{v, u} (B₁.L a) q h) (y : Sec.{v, u} (B₂.L b) q h') :
    ¬ (Base.sum B₁ B₂).r (.inl a) (.inr b) q h h' x y :=
  fun H => not_bot q H

/-- A code of one summand is not equal to a code of the other. -/
theorem sum_e_apart {B₁ B₂ : Base.{v, u} K} {p p' : K.P} (a : B₁.T p) (b : B₂.T p') (q : K.P) (h : K.le q p)
    (h' : K.le q p') : ¬ (Base.sum B₁ B₂).e (.inl a) (.inr b) q h h' :=
  fun H => not_bot q H

/-! ### Local elements -/

/-- The relation of two units is the relation of the raw elements at every stage below: not more. -/
theorem sr_pure_iff {p p' : K.P} {L : ∀ q, K.le q p → Type (max v u)} {L' : ∀ q, K.le q p' → Type (max v u)}
    {Q : ∀ t (k : K.le t p) (k' : K.le t p'), Sec.{v, u} L t k → Sec.{v, u} L' t k' → Prop} {q : K.P}
    {h : K.le q p} {h' : K.le q p'} (x : Sec.{v, u} L q h) (x' : Sec.{v, u} L' q h') :
    LE.SR Q (LE.pure x) (LE.pure x') ↔ ∀ s (k : K.le s q), Q s _ _ (rs x k) (rs x' k) :=
  (SR_pure x x').trans (loc_iff _)

/-- The unit of a raw element of the constant family that is not constant is not an element: the elements are not
all sections of local elements. -/
theorem const_pure_not_el {ι : Type (max v u)} {X : ι → Type (max v u)} {i : ι} {p q s : K.P} {h : K.le q p}
    (k : K.le s q) (x : Sec.{v, u} (ConstL.{v, u} X i p) q h) (ne : x s k = x q (K.refl q) → False) :
    ¬ Base.Strict.el (Bs := Base.const.{v, u} X (K := K)) i q h (LE.pure x) :=
  fun H => ne ((H q (K.refl q)).1 s k)

end Triv

/-! ## Trees -/

section Trees

attribute [local instance] triv

variable {K : BasePreorder.{0}} {p : K.P}

/-- The shapes: a boolean at every stage. -/
abbrev TL (p : K.P) : ∀ q, K.le q p → Type := fun _ _ => Bool

/-- Every raw shape is in the domain. -/
abbrev TD (p : K.P) : ∀ q (h : K.le q p), Sec.{0, 0} (TL p) q h → Prop := fun _ _ _ => True

/-- The positions: one local value. -/
abbrev TM (p : K.P) : ∀ q (h : K.le q p) (x : Sec.{0, 0} (TL p) q h), TD p q h x → ∀ s, K.le s q → Type :=
  fun _ _ _ _ _ _ => PUnit

/-- The shape whose value at its stage is `true` has positions, the other has none. -/
abbrev TE (p : K.P) : ∀ q (h : K.le q p) (x : Sec.{0, 0} (TL p) q h) (d : TD p q h x) s (k : K.le s q),
    Sec.{0, 0} (TM p q h x d) s k → Prop :=
  fun q _ x _ _ _ _ => x q (K.refl q) = true

/-- Two shapes are related at a stage when their values there are equal. -/
abbrev TRA (p p' : K.P) : ShapeRel.{0, 0} (TL p) (TL p') := fun t _ _ x x' => x t (K.refl t) = x' t (K.refl t)

/-- All positions are related. -/
abbrev TRB (p p' : K.P) : PosRel.{0, 0} (TM p) (TM p') := fun _ _ _ _ _ _ _ _ _ _ _ _ _ => True

/-- The node with the shape `false`, which has no positions. -/
def leaf (s : K.P) (hs : K.le s p) : Tr (TL p) (TD p) (TM p) (TE p) s hs :=
  .sup (fun _ _ => false) trivial (fun _ _ _ e => Bool.noConfusion e)

/-- The node with the shape `true` and the given subtrees. -/
def node (s : K.P) (hs : K.le s p) (τ : ∀ u (k : K.le u s), Tr (TL p) (TD p) (TM p) (TE p) u (K.trans k hs)) :
    Tr (TL p) (TD p) (TM p) (TE p) s hs :=
  .sup (fun _ _ => true) trivial (fun u k _ _ => τ u k)

variable {p' : K.P}

/-- Two nodes with different shapes are not related. -/
theorem tr_shape_apart {s s' : K.P} (hs : K.le s p) (hs' : K.le s' p')
    (τ : ∀ u (k : K.le u s), Tr (TL p) (TD p) (TM p) (TE p) u (K.trans k hs)) (t : K.P) (kt : K.le t s)
    (kt' : K.le t s') : ¬ NR (TRA p p') (TRB p p') (node s hs τ) (leaf s' hs') t kt kt' :=
  fun H => Bool.noConfusion (((NR_sup_sup _ _ _ _ _ _ _ _ _ _ _).1 H) t (K.refl t)).1

/-- Two nodes without positions and with the same shape are related: the relation of trees is not empty. -/
theorem tr_leaf_refl {s s' : K.P} (hs : K.le s p) (hs' : K.le s' p') (t : K.P) (kt : K.le t s) (kt' : K.le t s') :
    NR (TRA p p') (TRB p p') (leaf s hs) (leaf s' hs') t kt kt' :=
  (NR_sup_sup _ _ _ _ _ _ _ _ _ _ _).2 (Loc.unit fun _ _ =>
    ⟨rfl, fun _ _ => ⟨fun _ _ e => Bool.noConfusion e, fun _ _ e => Bool.noConfusion e⟩⟩)

/-- Two nodes with the same shape and different subtrees are not related: the relation of trees compares the
subtrees at related positions. -/
theorem tr_subtree_apart {s s' : K.P} (hs : K.le s p) (hs' : K.le s' p') (t : K.P) (kt : K.le t s)
    (kt' : K.le t s') :
    ¬ NR (TRA p p') (TRB p p') (node s hs fun u k => leaf u (K.trans k hs))
      (node s' hs' fun u k => node u (K.trans k hs') fun w kw => leaf w (K.trans kw (K.trans k hs'))) t kt kt' :=
  fun H =>
    have H1 := (((NR_sup_sup _ _ _ _ _ _ _ _ _ _ _).1 H) t (K.refl t)).2 t (K.refl t)
    have H2 := H1.1 (fun _ _ => PUnit.unit) (fun _ _ => PUnit.unit) rfl rfl trivial
    Bool.noConfusion (((NR_sup_sup _ _ _ _ _ _ _ _ _ _ _).1 H2) t (K.refl t)).1

end Trees

/-! ## The quotient -/

section Quot

variable {K : BasePreorder.{v}} {p : K.P} {L : ∀ q, K.le q p → Type (max v u)}
  {D : QPred.{v, u} L} {R : QEqv.{v, u} L}

/-- A chain of steps preserves every invariant of the quotienting relation. -/
theorem qcl_inv {α : Type u} {t : K.P} {k : K.le t p} (inv : Sec.{v, u} L t k → α)
    (hR : ∀ x y, R t k x y → inv x = inv y) {x y : Sec.{v, u} L t k} (c : QCl (QStep D R t k) x y) :
    inv x = inv y := by
  induction c with
  | base h => exact hR _ _ (h t (K.refl t)).2.2
  | refl x => exact rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The relation of the raw elements of a quotient preserves every invariant of the quotienting relation and of the
relation of the underlying type: the quotient identifies no more than the two relations ask. -/
theorem qrel_inv {α : Type u} {ra : QHet.{v, u} L L} (inv : ∀ t (k : K.le t p), Sec.{v, u} L t k → α)
    (hR : ∀ t k x y, R t k x y → inv t k x = inv t k y)
    (hra : ∀ t k k' x y, ra t k k' x y → inv t k x = inv t k' y) {t : K.P} {k k' : K.le t p}
    {x : Sec.{v, u} L t k} {x' : Sec.{v, u} L t k'} (H : QRel D D R R ra t k k' x x') :
    inv t k x = inv t k' x' :=
  H.elim fun _ H => H.elim fun _ H =>
    (qcl_inv (inv t k) (hR t k) H.1).trans
      ((hra t k k' _ _ H.2.2.2.1).trans (qcl_inv (inv t k') (hR t k') H.2.2.2.2).symm)

/-- A chain of steps of the identity relation is an equality. -/
theorem qcl_eq {t : K.P} {k : K.le t p} {x y : Sec.{v, u} L t k}
    (c : QCl (QStep D (fun _ _ a b => a = b) t k) x y) : x = y := by
  induction c with
  | base h => exact (h t (K.refl t)).2.2
  | refl x => exact rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The quotient by the identity relation is the relation of the underlying type on the hereditary domain. -/
theorem qrel_eq_iff {ra : QHet.{v, u} L L} {t : K.P} {k k' : K.le t p} (x : Sec.{v, u} L t k)
    (x' : Sec.{v, u} L t k') :
    QRel D D (fun _ _ a b => a = b) (fun _ _ a b => a = b) ra t k k' x x' ↔
      QHer D t k x ∧ QHer D t k' x' ∧ ra t k k' x x' :=
  ⟨fun ⟨y, y', c, d, d', r, c'⟩ => by
      cases qcl_eq c
      cases qcl_eq c'
      exact ⟨d, d', r⟩,
    fun H => ⟨x, x', .refl x, H.1, H.2.1, H.2.2, .refl x'⟩⟩

end Quot

section QuotExample

attribute [local instance] triv

variable {K : BasePreorder.{0}} {p : K.P}

/-- The local values: a pair of booleans. -/
abbrev QL (p : K.P) : ∀ q, K.le q p → Type := fun _ _ => Bool × Bool

/-- The quotienting relation: the first components at the stage are equal. -/
abbrev QR (p : K.P) : QEqv.{0, 0} (QL p) := fun t _ x y => (x t (K.refl t)).1 = (y t (K.refl t)).1

/-- The relation of the underlying type: the values at the stage are equal. -/
abbrev Qra (p : K.P) : QHet.{0, 0} (QL p) (QL p) := fun t _ _ x y => x t (K.refl t) = y t (K.refl t)

/-- The units of two values with the same first component are related in the quotient. -/
theorem quot_step {q : K.P} {h : K.le q p} (a b c : Bool) :
    LE.SR (QRel (fun _ _ _ => True) (fun _ _ _ => True) (QR p) (QR p) (Qra p))
      (LE.pure (h := h) (L := QL p) fun _ _ => (a, b)) (LE.pure (h := h) (L := QL p) fun _ _ => (a, c)) :=
  QRel.SR_pure_of_step (fun _ _ _ _ => rfl) (fun _ _ => ⟨trivial, trivial, rfl⟩)

/-- The units of two values with different first components are not related in the quotient: the quotient is
effective for this relation. -/
theorem quot_apart {q : K.P} {h : K.le q p} (b c : Bool) :
    ¬ LE.SR (QRel (fun _ _ _ => True) (fun _ _ _ => True) (QR p) (QR p) (Qra p))
      (LE.pure (h := h) (L := QL p) fun _ _ => (true, b)) (LE.pure (h := h) (L := QL p) fun _ _ => (false, c)) :=
  fun H => Bool.noConfusion
    (qrel_inv (L := QL p) (inv := fun t _ x => (x t (K.refl t)).1) (fun _ _ _ _ r => r)
      (fun _ _ _ _ _ r => congrArg Prod.fst r) (((QRel.SR_pure _ _).1 H) q (K.refl q)))

end QuotExample

/-! ## A topology in which the empty sieve covers a stage -/

/-- The topology of the chain of two stages whose closure adds the later stage to every sieve: the empty sieve
covers the later stage. -/
@[reducible] def botTop : Topology K2 where
  j := fun S => ⟨fun q h => q = true ∨ S.1 q h,
    fun q s h h' x => x.elim (fun e => Or.inl (h' e)) (fun m => Or.inr (S.2 q s h h' m))⟩
  j_res := fun _ _ _ => Iff.rfl
  mono := fun _ _ H q h x => x.elim Or.inl (fun m => Or.inr (H q h m))
  unit := fun _ _ _ x => Or.inr x
  idem := fun _ _ _ x => x.elim Or.inl (fun m => m)
  meet := fun _ _ _ _ x y => x.elim Or.inl (fun a => y.elim Or.inl (fun b => Or.inr ⟨a, b⟩))

section BotTop

attribute [local instance] botTop

/-- The empty sieve covers the later stage. -/
theorem bot_true : Bot (K := K2) true :=
  Or.inl rfl

/-- The empty sieve does not cover the earlier stage. -/
theorem not_bot_false : ¬ Bot (K := K2) false :=
  fun H => H.elim (fun e => Bool.noConfusion e) (fun m => m false (K2.refl false))

/-- At the earlier stage a property holds on a cover exactly when it holds at every stage below: the only stage
with another cover is the later one. -/
theorem loc_false_iff (G : ∀ s, K2.le s false → Prop) : Loc (K := K2) false G ↔ ∀ s k, G s k :=
  ⟨fun H => H.elim (fun e => Bool.noConfusion e) (fun m s k => m s k), fun H => Or.inr fun s _ => H s _⟩

/-- At the later stage `true` and `false` are related: the sheaf of booleans is a point there. -/
theorem botTop_bool_true {p p' : Bool} (h : K2.le true p) (h' : K2.le true p') :
    (Base.bool.{0, 0} (K := K2)).r PUnit.unit PUnit.unit true h h' (Base.boolEl.{0, 0} (K := K2) true true h)
      (Base.boolEl.{0, 0} (K := K2) false true h') :=
  (Base.bool_true_false (K := K2) true h h').2 bot_true

/-- At the earlier stage `true` and `false` are not related. -/
theorem botTop_bool_false {p p' : Bool} (h : K2.le false p) (h' : K2.le false p') :
    ¬ (Base.bool.{0, 0} (K := K2)).r PUnit.unit PUnit.unit false h h'
      (Base.boolEl.{0, 0} (K := K2) true false h) (Base.boolEl.{0, 0} (K := K2) false false h') :=
  fun H => not_bot_false ((Base.bool_true_false (K := K2) false h h').1 H)

/-- At the earlier stage the propositions "true" and "the empty sieve covers" are not related. -/
theorem botTop_omega_false {p p' : Bool} (t : (Base.omega.{0, 0} (K := K2)).T p)
    (t' : (Base.omega.{0, 0} (K := K2)).T p') (h : K2.le false p) (h' : K2.le false p') :
    ¬ Base.omega.r t t' false h h' (oTop.{0, 0} (K := K2) false)
      (oBot.{0, 0} (K := K2) false) :=
  fun H => not_bot_false ((Base.omega_r_top_bot t t' false h h').1 H)

/-- The proposition "the empty sieve covers" holds at the later stage and not at the earlier one. -/
theorem botTop_oBot : (oBot.{0, 0} (K := K2) false true (K2.bot false)).down ∧
    ¬ (oBot.{0, 0} (K := K2) false false (K2.refl false)).down :=
  ⟨bot_true, not_bot_false⟩

/-- At the earlier stage the summands of a sum are apart; at the later stage they are not. -/
theorem botTop_sum_false {B₁ B₂ : Base.{0, 0} K2} {p p' : Bool} (a : B₁.T p) (b : B₂.T p') :
    (∀ (h : K2.le false p) (h' : K2.le false p') x y, ¬ (Base.sum B₁ B₂).r (.inl a) (.inr b) false h h' x y) ∧
      (∀ (h : K2.le true p) (h' : K2.le true p') x y, (Base.sum B₁ B₂).r (.inl a) (.inr b) true h h' x y) :=
  ⟨fun _ _ _ _ H => not_bot_false H, fun _ _ _ _ => bot_true⟩

end BotTop

/-! ## The family of a type over a context: two elements of the context with no edge -/

section Ctx

variable {K : BasePreorder.{v}} [Topology K]

/-- For a type over a context, the relation along the edges alone holds for all raw elements of two elements of the
context when no restriction of the one has an edge to a restriction of the other. This is why the relation of the
base family `Base.ofSheafCtx` contains the equality of the base codes. -/
theorem crel_of_no_edge {Γ : Ctx K} (A : Ty Γ) {p p' : K.P} (γ : Γ.V p) (γ' : Γ.V p') {q : K.P} (h : K.le q p)
    (h' : K.le q p')
    (N : ∀ s t (ks : K.le s p) (kt : K.le t s) (kt' : K.le t p'), ¬ Γ.R kt (Γ.res ks γ) (Γ.res kt' γ'))
    (N' : ∀ s t (ks : K.le s p') (kt : K.le t s) (kt' : K.le t p), ¬ Γ.R kt (Γ.res ks γ') (Γ.res kt' γ))
    (x : Sec.{v, v} ((Base.ofSheafCtx A).L γ) q h) (y : Sec.{v, v} ((Base.ofSheafCtx A).L γ') q h') :
    CRel A γ γ' h h' x y :=
  Loc.unit fun _ _ _ _ => ⟨fun E => (N _ _ _ _ _ E).elim, fun E => (N' _ _ _ _ _ E).elim⟩

/-- In the base family of a type over a context, two raw elements of two elements of the context are related only
where the empty sieve covers, when no restriction of the one has an edge to a restriction of the other. -/
theorem ctx_r_bot_of_no_edge {Γ : Ctx K} (A : Ty Γ) {p p' : K.P} (γ : Γ.V p) (γ' : Γ.V p') {q : K.P}
    (h : K.le q p) (h' : K.le q p')
    (N : ∀ s (ks : K.le s p) (ks' : K.le s p'), ¬ Γ.R (K.refl s) (Γ.res ks γ) (Γ.res ks' γ'))
    (x : Sec.{v, v} ((Base.ofSheafCtx A).L γ) q h) (y : Sec.{v, v} ((Base.ofSheafCtx A).L γ') q h')
    (H : (Base.ofSheafCtx A).r γ γ' q h h' x y) : Bot q :=
  Loc.mono (fun _ _ E => N _ _ _ E) (Base.ofSheafCtx_r_e γ γ' q h h' x y H)

/-- In the base family of a type over a context, all raw elements of all elements of the context are related where
the empty sieve covers. -/
theorem ctx_r_of_bot {Γ : Ctx K} (A : Ty Γ) {p p' : K.P} (γ : Γ.V p) (γ' : Γ.V p') {q : K.P} (h : K.le q p)
    (h' : K.le q p') (x : Sec.{v, v} ((Base.ofSheafCtx A).L γ) q h) (y : Sec.{v, v} ((Base.ofSheafCtx A).L γ') q h')
    (H : Bot q) : (Base.ofSheafCtx A).r γ γ' q h h' x y :=
  ⟨Loc.mono (fun _ _ F => F.elim) H, Loc.mono (fun _ _ F => F.elim) H⟩

end Ctx

section CtxExample

variable (K : BasePreorder.{0})

/-- The constant context of the booleans, with the equality. -/
def boolCtx : Ctx K where
  V := fun _ => Bool
  R := fun _ x y => x = y
  R_refl := fun _ _ => rfl
  R_symm := fun e => e.symm
  R_trans := fun e e' => e.trans e'
  res := fun _ x => x
  res_R := fun _ _ => rfl
  R_func := fun e e' => e.symm.trans e'

/-- The constant type of the booleans over a context, with the equality. -/
def boolTy (Γ : Ctx K) : Ty Γ where
  V := fun _ _ => Bool
  R := fun _ a b => a = b
  R_refl := fun _ _ _ => rfl
  R_symm := fun e => e.symm
  R_trans := fun e e' => e.trans e'
  res := fun _ a => a
  res_R := fun _ _ => rfl
  R_func := fun e e' => e.symm.trans e'

variable {K}

/-- Over the context of the booleans, two raw elements of the codes `true` and `false` are related exactly where the
empty sieve covers, for every topology. -/
theorem ctx_r_bot [Topology K] {p p' : K.P} {q : K.P} (h : K.le q p) (h' : K.le q p')
    (x : Sec.{0, 0} ((Base.ofSheafCtx (boolTy K (boolCtx K))).L (p := p) true) q h)
    (y : Sec.{0, 0} ((Base.ofSheafCtx (boolTy K (boolCtx K))).L (p := p') false) q h') :
    (Base.ofSheafCtx (boolTy K (boolCtx K))).r (p := p) (p' := p') true false q h h' x y ↔ Bot q :=
  ⟨ctx_r_bot_of_no_edge (boolTy K (boolCtx K)) (p := p) (p' := p') true false h h'
      (fun _ _ _ e => Bool.noConfusion e) x y,
    ctx_r_of_bot (boolTy K (boolCtx K)) (p := p) (p' := p') true false h h' x y⟩

attribute [local instance] triv in
/-- For the trivial topology no raw elements of the codes `true` and `false` are related: the relation between two
elements of the context with no edge is not total. -/
theorem ctx_r_apart {p p' : K.P} {q : K.P} (h : K.le q p) (h' : K.le q p')
    (x : Sec.{0, 0} ((Base.ofSheafCtx (boolTy K (boolCtx K))).L (p := p) true) q h)
    (y : Sec.{0, 0} ((Base.ofSheafCtx (boolTy K (boolCtx K))).L (p := p') false) q h') :
    ¬ (Base.ofSheafCtx (boolTy K (boolCtx K))).r (p := p) (p' := p') true false q h h' x y :=
  fun H => Bool.noConfusion (H.1 q (K.refl q))

attribute [local instance] triv in
/-- For the trivial topology the codes `true` and `false` are not equal. -/
theorem ctx_e_apart {p p' : K.P} {q : K.P} (h : K.le q p) (h' : K.le q p') :
    ¬ (Base.ofSheafCtx (boolTy K (boolCtx K))).e (p := p) (p' := p') true false q h h' :=
  fun H => Bool.noConfusion (H q (K.refl q))

attribute [local instance] triv in
/-- For the trivial topology and a type over the terminal context, two related raw elements have equal values at
the stage: the relation of the base family of a type is not total. -/
theorem ofSheaf_r_stage (A : Ty (unit K)) {p p' : K.P} (t : (Base.ofSheaf A).T p) (t' : (Base.ofSheaf A).T p')
    (q : K.P) (h : K.le q p) (h' : K.le q p') (x : Sec.{0, 0} ((Base.ofSheaf A).L t) q h)
    (y : Sec.{0, 0} ((Base.ofSheaf A).L t') q h') (H : (Base.ofSheaf A).r t t' q h h' x y) :
    pR A (K.refl q) (x q (K.refl q)) (y q (K.refl q)) :=
  (H q (K.refl q) q (K.refl q)).1

attribute [local instance] triv in
/-- For the constant type of the booleans, the constant raw elements `true` and `false` are not related. -/
theorem ofSheaf_bool_apart {p p' : K.P} (q : K.P) (h : K.le q p) (h' : K.le q p') :
    ¬ (Base.ofSheaf (boolTy K (unit K))).r (p := p) (p' := p') PUnit.unit PUnit.unit q h h' (fun _ _ => true)
      (fun _ _ => false) :=
  fun H => Bool.noConfusion (ofSheaf_r_stage (boolTy K (unit K)) PUnit.unit PUnit.unit q h h' _ _ H)

end CtxExample

/-! ## A target of the elimination: a base code that is equal to itself -/

section Target

variable {K : BasePreorder.{v}} [Topology K]

/-- A base code that is equal to itself at every stage, of a base family with amalgamation, is a target of the
elimination of local elements. -/
def targetOfBase (Bs : Base.{v, u} K) [Base.Strict Bs] (A : Base.Amalg Bs) {p : K.P} (t : Bs.T p)
    (ht : ∀ q (h : K.le q p), Bs.e t t q h h) : Target.{v, u} (Bs.L t) where
  el := fun q h x => Base.Strict.el t q h x
  r := fun q h x y => Bs.r t t q h h x y
  r_mono := fun H u ku => Bs.r_mono H u ku
  r_loc := fun H => Bs.r_loc H
  r_symm := fun H => Bs.r_symm H
  r_trans := @fun q h _ _ _ H H' => Bs.rT (ht q h) (ht q h) H H'
  gl := fun q h V g he hc => A.gl t q h V g he hc
  gl_el := fun q h V g he hc => A.gl_el t q h V g he hc
  gl_spec := fun q h V g he hc s k m => A.gl_spec t q h V g he hc s k m

/-- The sheaf of booleans as a target of the elimination. -/
def boolTarget (p : K.P) :
    Target.{v, u} (p := p) ((Base.bool.{v, u} (K := K)).L PUnit.unit) :=
  targetOfBase Base.bool.{v, u} (Base.Amalg.const.{v, u} (fun _ : PUnit.{max v u + 1} => ULift.{max v u} Bool))
    PUnit.unit (fun _ _ => Loc.unit fun _ _ => rfl)

/-- The branches of the negation of the booleans. -/
def boolNot (p : K.P) :
    ConstCases.{v, u} (boolTarget.{v, u} p) (fun _ : PUnit.{max v u + 1} => ULift.{max v u} Bool) PUnit.unit where
  f := fun a t k => Base.boolEl.{v, u} (!a.down) t k
  f_el := fun a t k => Base.constEl_el (X := fun _ : PUnit.{max v u + 1} => ULift.{max v u} Bool)
    (i := PUnit.unit) ⟨!a.down⟩ t k
  f_res := fun a _ k u ku => Base.Strict.el_rel (Bs := Base.bool.{v, u} (K := K))
    (Base.constEl_el (X := fun _ : PUnit.{max v u + 1} => ULift.{max v u} Bool) (i := PUnit.unit) ⟨!a.down⟩ u
      (K.trans ku k))

/-- The negation of `true`, by the case analysis of the constant sheaves into the sheaf of booleans, is `false`:
the elimination of local elements has a target and computes. -/
theorem boolNot_true {p : K.P} (q : K.P) (h : K.le q p) :
    (Base.bool.{v, u} (K := K)).r PUnit.unit PUnit.unit q h h
      (constCase (boolNot.{v, u} p) (Base.boolEl.{v, u} true q h)
        (Base.constEl_el (X := fun _ : PUnit.{max v u + 1} => ULift.{max v u} Bool) (i := PUnit.unit) ⟨true⟩ q h))
      (Base.boolEl.{v, u} false q h) :=
  constCase_constEl (boolNot.{v, u} p) (q := q) (h := h) ⟨true⟩

end Target

/-! ## The chain of two stages with the trivial topology -/

section Two

attribute [local instance] triv

/-- On the chain of two stages, at the earlier stage, the booleans `true` and `false` are not related. -/
example : ¬ (Base.bool.{0, 0} (K := K2)).r PUnit.unit PUnit.unit false (K2.refl false) (K2.refl false)
    (Base.boolEl.{0, 0} (K := K2) true false (K2.refl false))
    (Base.boolEl.{0, 0} (K := K2) false false (K2.refl false)) :=
  bool_ne (K := K2) false _ _

/-- On the chain of two stages, at the later stage, the booleans `true` and `false` are not related either. -/
example : ¬ (Base.bool.{0, 0} (K := K2)).r PUnit.unit PUnit.unit true (K2.bot false) (K2.bot false)
    (Base.boolEl.{0, 0} (K := K2) true true (K2.bot false))
    (Base.boolEl.{0, 0} (K := K2) false true (K2.bot false)) :=
  bool_ne (K := K2) true _ _

/-- A raw element of the propositions that holds at the earlier stage only is not an element. -/
theorem omega_not_el : ¬ OEl.{0, 0} (K := K2) (q := false) (fun s _ => ⟨s = false⟩) :=
  fun H => Bool.noConfusion (H.1 false (K2.refl false) true (K2.bot false) rfl)

/-- A family of propositions that holds at a stage when it holds on a cover of it need not be monotone: the family
that holds at the earlier stage only is closed in this sense and is not a sieve. A code of proofs of the universe is
asked for this closure only; its elements are the stages below which the family holds everywhere. -/
theorem closed_not_sieve :
    (∀ q (_ : K2.le q false), Loc (K := K2) q (fun s (_ : K2.le s q) => s = false) → q = false) ∧
      ¬ (∀ q s (_ : K2.le s q), q = false → s = false) :=
  ⟨fun q _ H => H q (K2.refl q), fun M => Bool.noConfusion (M false true (K2.bot false) rfl)⟩

end Two

end Sheaf.Glue.Checks
