/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Sheaf.Glue.Cast

/-!
# The universe of sheaves with gluing: the operations of the quotient type

The code `Cd.quot D a R` of `Sheaf/Glue/Code.lean` is the quotient of the code `a` by a relation `R` of raw elements
given at every stage. Its local values are the local elements of `Sheaf/Glue/Local.lean`, its elements are the
hereditarily compatible sections of local elements with leaves in the domain, and its relation of elements is the
relation of `Sheaf/Glue/Quot.lean`. This file has the operations of the type.

* `Cd.quot_ok`: the quotient is a code of the universe when `a` is, `D` is the elements of `a` and `R`, on a cover,
  is preserved along the relation of `a`.
* `Cd.quot_congr`: the former respects the equality of codes.
* `Cd.qmk`: the class of an element, the unit of the local elements. It is an element (`Cd.qmk_el`), it respects the
  relation of `a` (`Cd.qmk_rel`), and two elements that are related by `R` on a cover have related classes
  (`Cd.qmk_sound`).
* `Cd.qmk_effective`: when `R` is, on the elements, symmetric, transitive and local and contains the relation of `a`,
  two elements with related classes are related by `R`.
* `Cd.qlift`: the map out of the quotient into a code of the universe, for a map of the elements of `a` that respects
  the relation of `a` and `R` and commutes with restriction. It sends elements to elements (`Cd.qlift_el`), respects
  the relation (`Cd.qlift_rel`), computes on classes (`Cd.qlift_mk`) and commutes with restriction (`Cd.qlift_res`).
* `Cd.quot_locally_mk`: every element of the quotient is, on a cover, related to the class of an element of `a`.
-/

set_option autoImplicit false

universe v u

namespace Sheaf.Glue

open Sheaf

variable {K : BasePreorder.{v}} [Topology K] {Bs : Base.{v, u} K} [Base.Strict Bs]

namespace Cd

/-! ## The former -/

section Former

variable {p p' : K.P} {L : ∀ q, K.le q p → Type (max v u)} {L' : ∀ q, K.le q p' → Type (max v u)}
  {D : ∀ q (h : K.le q p), Sec.{v, u} L q h → Prop}
  {R : ∀ q (h : K.le q p), Sec.{v, u} L q h → Sec.{v, u} L q h → Prop}
  {D' : ∀ q (h : K.le q p'), Sec.{v, u} L' q h → Prop}
  {R' : ∀ q (h : K.le q p'), Sec.{v, u} L' q h → Sec.{v, u} L' q h → Prop}
  {a : Cd Bs p L} {a' : Cd Bs p' L'}

/-- A quotient is a code of the universe when the underlying code is, the predicate `D` is its elements, and the
quotienting relation, on a cover, is preserved along the relation of the underlying code: if `R` holds on a cover at
two elements, it holds on a cover at two elements related to them. -/
theorem quot_ok (oa : Ok a) (hD : ∀ q h x, D q h x ↔ el a q h x)
    (hR : ∀ t (k : K.le t p) (x y x' y' : Sec.{v, u} L t k), el a t k x → el a t k y → el a t k x' →
      el a t k y' → rel a a t k k x x' → rel a a t k k y y' →
      Loc t (fun w kw => R w (K.trans kw k) (rs x kw) (rs y kw)) →
      Loc t (fun w kw => R w (K.trans kw k) (rs x' kw) (rs y' kw))) : Ok (.quot D a R) :=
  ⟨oa, hD, fun t k _ x y x' y' dx dy dx' dy' rx ry =>
    ⟨hR t k x y x' y' ((hD _ _ _).1 (dx t (K.refl t))) ((hD _ _ _).1 (dy t (K.refl t)))
        ((hD _ _ _).1 (dx' t (K.refl t))) ((hD _ _ _).1 (dy' t (K.refl t))) rx ry,
      hR t k x' y' x y ((hD _ _ _).1 (dx' t (K.refl t))) ((hD _ _ _).1 (dy' t (K.refl t)))
        ((hD _ _ _).1 (dx t (K.refl t))) ((hD _ _ _).1 (dy t (K.refl t))) (rel_symm a a rx) (rel_symm a a ry)⟩⟩

variable {q : K.P} {h : K.le q p} {h' : K.le q p'} (S : Base.Amalg Bs)

include S in
/-- The quotient former respects the equality of codes: two quotients of the universe are equal at a stage when the
underlying codes are and, at related elements at the stages below, the two quotienting relations hold on a cover
together. The clauses that every element of each domain is related to one of the other are proved by the cast. -/
theorem quot_congr (o : Ok (.quot D a R)) (o' : Ok (.quot D' a' R')) (E : eq a a' q h h')
    (hR : ∀ s (k : K.le s q) (x y : Sec.{v, u} L s (K.trans k h)) (x' y' : Sec.{v, u} L' s (K.trans k h')),
      el a s (K.trans k h) x → el a s (K.trans k h) y → el a' s (K.trans k h') x' → el a' s (K.trans k h') y' →
      rel a a' s (K.trans k h) (K.trans k h') x x' → rel a a' s (K.trans k h) (K.trans k h') y y' →
      (Loc s (fun w kw => R w (K.trans kw (K.trans k h)) (rs x kw) (rs y kw)) ↔
        Loc s (fun w kw => R' w (K.trans kw (K.trans k h')) (rs x' kw) (rs y' kw)))) :
    eq (.quot D a R) (.quot D' a' R') q h h' :=
  Loc.unit fun t k => ⟨eq_mono a a' q h h' E t k,
    fun x d => Loc.unit fun w kw =>
      have hx := el_mono a ((o.2.1 _ _ _).1 (d t (K.refl t))) w kw
      ⟨(castSpec S o.1 o'.1 E).1.1 w (K.trans kw k) (rs x kw) hx,
        fun u ku => (o'.2.1 _ _ _).2
          (el_mono a' ((castSpec S o.1 o'.1 E).1.2 w (K.trans kw k) (rs x kw) hx).1 u ku),
        ((castSpec S o.1 o'.1 E).1.2 w (K.trans kw k) (rs x kw) hx).2⟩,
    fun x' d' => Loc.unit fun w kw =>
      have hx := el_mono a' ((o'.2.1 _ _ _).1 (d' t (K.refl t))) w kw
      ⟨(castSpec S o.1 o'.1 E).2.1 w (K.trans kw k) (rs x' kw) hx,
        fun u ku => (o.2.1 _ _ _).2
          (el_mono a ((castSpec S o.1 o'.1 E).2.2 w (K.trans kw k) (rs x' kw) hx).1 u ku),
        rel_symm _ _ ((castSpec S o.1 o'.1 E).2.2 w (K.trans kw k) (rs x' kw) hx).2⟩,
    fun x y x' y' dx dy dx' dy' rx ry =>
      hR t k x y x' y' ((o.2.1 _ _ _).1 (dx t (K.refl t))) ((o.2.1 _ _ _).1 (dy t (K.refl t)))
        ((o'.2.1 _ _ _).1 (dx' t (K.refl t))) ((o'.2.1 _ _ _).1 (dy' t (K.refl t))) rx ry⟩

end Former

/-! ## The class map -/

section Mk

variable {p : K.P} {L : ∀ q, K.le q p → Type (max v u)} {D : ∀ q (h : K.le q p), Sec.{v, u} L q h → Prop}
  {R : ∀ q (h : K.le q p), Sec.{v, u} L q h → Sec.{v, u} L q h → Prop} {a : Cd Bs p L} {q : K.P} {h : K.le q p}

/-- The class of a raw element in the quotient: the unit of the local elements. -/
abbrev qmk (x : Sec.{v, u} L q h) : Sec.{v, u} (LE.{v, u} L) q h :=
  LE.pure x

/-- An element of the underlying code of a quotient of the universe is in the domain, hereditarily. -/
theorem quot_her (o : Ok (.quot D a R)) {x : Sec.{v, u} L q h} (hx : el a q h x) : QHer D q h x :=
  fun u ku => (o.2.1 _ _ _).2 (el_mono a hx u ku)

/-- A raw element in the domain of a quotient of the universe is an element of the underlying code. -/
theorem quot_her_el (o : Ok (.quot D a R)) {x : Sec.{v, u} L q h} (d : QHer D q h x) : el a q h x :=
  (o.2.1 _ _ _).1 (d q (K.refl q))

/-- The relation of the raw elements of a quotient of the universe is reflexive on the domain. -/
theorem qq_refl (o : Ok (.quot D a R)) (t : K.P) (k k' : K.le t p) (x : Sec.{v, u} L t k) (d : QHer D t k x) :
    QQ D a R D a R t k k' x x :=
  ⟨x, x, .refl x, d, d, el_rel a (quot_her_el o d), .refl x⟩

/-- The class of an element of the underlying code is an element of the quotient. -/
theorem qmk_el (o : Ok (.quot D a R)) {x : Sec.{v, u} L q h} (hx : el a q h x) :
    el (.quot D a R) q h (qmk x) :=
  QRel.elS_pure (ra := fun t k k' => rel a a t k k') (fun _ _ _ d => el_rel a (quot_her_el o d)) (quot_her o hx)

/-- The class map respects the relation of the underlying code. -/
theorem qmk_rel (o : Ok (.quot D a R)) {x y : Sec.{v, u} L q h} (hx : el a q h x) (hy : el a q h y)
    (r : rel a a q h h x y) : rel (.quot D a R) (.quot D a R) q h h (qmk x) (qmk y) :=
  QRel.SR_pure_of_ra (ra := fun t k k' => rel a a t k k') (quot_her o hx) (quot_her o hy)
    (Loc.unit fun s k => rel_mono a a q h h x y r s k)

/-- Soundness: two elements of the underlying code that are related by the quotienting relation on a cover have
related classes. -/
theorem qmk_sound (o : Ok (.quot D a R)) {x y : Sec.{v, u} L q h} (hx : el a q h x) (hy : el a q h y)
    (r : Loc q (fun s k => R s (K.trans k h) (rs x k) (rs y k))) :
    rel (.quot D a R) (.quot D a R) q h h (qmk x) (qmk y) :=
  LE.SR_loc (Q := QQ D a R D a R) (z := qmk x) (z' := qmk y) (Loc.mono (fun _ k G =>
    QRel.SR_pure_of_step (ra := fun t k k' => rel a a t k k') (fun _ _ _ d => el_rel a (quot_her_el o d))
      (x := rs x k) (y := rs y k)
      (fun u ku => ⟨quot_her o hx u (K.trans ku k), quot_her o hy u (K.trans ku k), G u ku⟩)) (Loc.her r))

section Effective

variable (o : Ok (.quot D a R))
  (hRrel : ∀ t (k : K.le t p) (x y : Sec.{v, u} L t k), el a t k x → el a t k y → rel a a t k k x y → R t k x y)
  (hRsymm : ∀ t (k : K.le t p) (x y : Sec.{v, u} L t k), el a t k x → el a t k y → R t k x y → R t k y x)
  (hRtrans : ∀ t (k : K.le t p) (x y z : Sec.{v, u} L t k), el a t k x → el a t k y → el a t k z →
    R t k x y → R t k y z → R t k x z)

include o hRrel hRsymm hRtrans in
/-- A chain of steps from a raw element of the domain is contained in a quotienting relation that is, on the
elements, symmetric and transitive and contains the relation of the underlying code. -/
theorem qcl_R {t : K.P} {k : K.le t p} {x y : Sec.{v, u} L t k} (c : QCl (QStep D R t k) x y) :
    QHer D t k x → R t k x y := by
  induction c with
  | base s => exact fun _ => (s t (K.refl t)).2.2
  | refl x => exact fun d => hRrel t k x x (quot_her_el o d) (quot_her_el o d) (el_rel a (quot_her_el o d))
  | @symm x y c ih =>
    exact fun d =>
      have dx := (qcl_her c).2 d
      hRsymm t k x y (quot_her_el o dx) (quot_her_el o d) (ih dx)
  | @trans x m y c₁ c₂ ih₁ ih₂ =>
    exact fun d =>
      have dm := (qcl_her c₁).1 d
      have dy := (qcl_her c₂).1 dm
      hRtrans t k x m y (quot_her_el o d) (quot_her_el o dm) (quot_her_el o dy) (ih₁ d) (ih₂ dm)

include o hRrel hRsymm hRtrans in
/-- Effectiveness: when the quotienting relation is, on the elements of the underlying code, symmetric, transitive
and local and contains the relation of the underlying code, two elements with related classes are related by it. -/
theorem qmk_effective
    (hRloc : ∀ t (k : K.le t p) (x y : Sec.{v, u} L t k), el a t k x → el a t k y →
      Loc t (fun w kw => R w (K.trans kw k) (rs x kw) (rs y kw)) → R t k x y)
    {x y : Sec.{v, u} L q h} (hx : el a q h x) (hy : el a q h y)
    (H : rel (.quot D a R) (.quot D a R) q h h (qmk x) (qmk y)) : R q h x y :=
  hRloc q h x y hx hy (Loc.mono (fun s k ⟨v, v', c, d, d', r, c'⟩ =>
      have hxs := el_mono a hx s k
      have hys := el_mono a hy s k
      hRtrans s _ (rs x k) v (rs y k) hxs (quot_her_el o d) hys
        (qcl_R o hRrel hRsymm hRtrans c (quot_her o hxs))
        (hRtrans s _ v v' (rs y k) (quot_her_el o d) (quot_her_el o d') hys
          (hRrel s _ v v' (quot_her_el o d) (quot_her_el o d') r)
          (hRsymm s _ (rs y k) v' hys (quot_her_el o d')
            (qcl_R o hRrel hRsymm hRtrans c' (quot_her o hys)))))
    ((QRel.SR_pure (D := D) (D' := D) (R := R) (R' := R) (r := fun t k k' => rel a a t k k') x y).1 H))

end Effective

end Mk

/-! ## The lifting property -/

section Lift

variable {p : K.P} {L M : ∀ q, K.le q p → Type (max v u)} {D : ∀ q (h : K.le q p), Sec.{v, u} L q h → Prop}
  {R : ∀ q (h : K.le q p), Sec.{v, u} L q h → Sec.{v, u} L q h → Prop} {a : Cd Bs p L} {c : Cd Bs p M}
  (S : Base.Amalg Bs) (o : Ok (.quot D a R)) (oc : Ok c)

/-- A code of the universe as a target of the elimination of local elements: its elements, its relation of elements
and its amalgamation. -/
def qTarget : LE.Target.{v, u} M where
  el := fun t k y => el c t k y
  r := fun t k y y' => rel c c t k k y y'
  r_mono := fun r u ku => rel_mono c c _ _ _ _ _ r u ku
  r_loc := fun H => rel_loc c c _ _ _ _ _ H
  r_symm := fun r => rel_symm c c r
  r_trans := fun {t k _ _ _} r r' => rel_trans c c c (ok_refl c oc t k) (ok_refl c oc t k) r r'
  gl := fun q h V g he hc => (elGl S oc q h V g he hc).1
  gl_el := fun q h V g he hc => (elGl S oc q h V g he hc).2.1
  gl_spec := fun q h V g he hc s k m => (elGl S oc q h V g he hc).2.2 s k m

variable (f : ∀ t (k : K.le t p) (x : Sec.{v, u} L t k), el a t k x → Sec.{v, u} M t k)
  (hf_el : ∀ t k x hx, el c t k (f t k x hx))
  (hf_rel : ∀ t k x y hx hy, rel a a t k k x y → rel c c t k k (f t k x hx) (f t k y hy))
  (hf_res : ∀ t k x hx u (ku : K.le u t), rel c c u (K.trans ku k) (K.trans ku k)
    (f u (K.trans ku k) (rs x ku) (el_mono a hx u ku)) (rs (f t k x hx) ku))
  (hf_R : ∀ t k x y hx hy, R t k x y → rel c c t k k (f t k x hx) (f t k y hy))

include oc hf_rel hf_R in
/-- A map of the elements of the underlying code that respects its relation and the quotienting relation sends the
two ends of a chain of steps to related elements. -/
theorem qcl_lift {t : K.P} {k : K.le t p} {x y : Sec.{v, u} L t k} (ch : QCl (QStep D R t k) x y) :
    ∀ (dx : QHer D t k x) (dy : QHer D t k y),
      rel c c t k k (f t k x (quot_her_el o dx)) (f t k y (quot_her_el o dy)) := by
  induction ch with
  | base s => exact fun dx dy => hf_R t k _ _ _ _ (s t (K.refl t)).2.2
  | refl x => exact fun dx dy => hf_rel t k x x _ _ (el_rel a (quot_her_el o dx))
  | symm _ ih => exact fun dx dy => rel_symm c c (ih dy dx)
  | @trans x m y c₁ c₂ ih₁ ih₂ =>
    exact fun dx dy =>
      have dm := (qcl_her c₁).1 dx
      rel_trans c c c (ok_refl c oc t k) (ok_refl c oc t k) (ih₁ dx dm) (ih₂ dm dy)

/-- The map of the elimination: on the raw elements of the domain, the given map of elements. -/
def qElim : LE.ElimMap (qTarget S oc) (QHer D) (QQ D a R D a R) where
  f := fun t k x d => f t k x (quot_her_el o d)
  el_mono := fun _ _ _ d u ku => d.res u ku
  f_el := fun t k x d => hf_el t k x (quot_her_el o d)
  f_rel := fun t k _ _ _ e e' ⟨y, y', ch, d, d', r, ch'⟩ =>
    rel_trans c c c (ok_refl c oc t k) (ok_refl c oc t k) (qcl_lift o oc f hf_rel hf_R ch e d)
      (rel_trans c c c (ok_refl c oc t k) (ok_refl c oc t k)
        (hf_rel t k y y' (quot_her_el o d) (quot_her_el o d') r)
        (rel_symm c c (qcl_lift o oc f hf_rel hf_R ch' e' d')))
  f_res := fun t k x e u ku _ => hf_res t k x (quot_her_el o e) u ku

variable {q : K.P} {h : K.le q p}

/-- The lifting of a map of the elements of the underlying code to the quotient, into a code of the universe: the
elimination of local elements, with the amalgamation of the target at the gluing nodes. -/
def qlift (z : Sec.{v, u} (LE.{v, u} L) q h) (hz : el (.quot D a R) q h z) : Sec.{v, u} M q h :=
  LE.foldS (qElim S o oc f hf_el hf_rel hf_res hf_R) z hz

/-- The lifting of an element of the quotient is an element of the target. -/
theorem qlift_el {z : Sec.{v, u} (LE.{v, u} L) q h} (hz : el (.quot D a R) q h z) :
    el c q h (qlift S o oc f hf_el hf_rel hf_res hf_R z hz) :=
  LE.foldS_el (qElim S o oc f hf_el hf_rel hf_res hf_R) hz

/-- The lifting respects the relation of the quotient. -/
theorem qlift_rel {z z' : Sec.{v, u} (LE.{v, u} L) q h} (hz : el (.quot D a R) q h z)
    (hz' : el (.quot D a R) q h z') (H : rel (.quot D a R) (.quot D a R) q h h z z') :
    rel c c q h h (qlift S o oc f hf_el hf_rel hf_res hf_R z hz) (qlift S o oc f hf_el hf_rel hf_res hf_R z' hz') :=
  LE.foldS_resp (qElim S o oc f hf_el hf_rel hf_res hf_R) hz hz' H

/-- The lifting computes on classes, up to the relation of the target. -/
theorem qlift_mk {x : Sec.{v, u} L q h} (hx : el a q h x) :
    rel c c q h h (qlift S o oc f hf_el hf_rel hf_res hf_R (qmk x) (qmk_el o hx)) (f q h x hx) :=
  LE.foldS_pure (qElim S o oc f hf_el hf_rel hf_res hf_R) (quot_her o hx) (qmk_el o hx)

/-- The lifting commutes with restriction, up to the relation of the target. -/
theorem qlift_res {z : Sec.{v, u} (LE.{v, u} L) q h} (hz : el (.quot D a R) q h z) (s : K.P) (k : K.le s q) :
    rel c c s (K.trans k h) (K.trans k h) (rs (qlift S o oc f hf_el hf_rel hf_res hf_R z hz) k)
      (qlift S o oc f hf_el hf_rel hf_res hf_R (rs z k) (el_mono (.quot D a R) hz s k)) :=
  LE.foldS_res (qElim S o oc f hf_el hf_rel hf_res hf_R) hz s k

end Lift

/-! ## Every element of the quotient is locally a class -/

section Local

variable {p : K.P} {L : ∀ q, K.le q p → Type (max v u)} {D : ∀ q (h : K.le q p), Sec.{v, u} L q h → Prop}
  {R : ∀ q (h : K.le q p), Sec.{v, u} L q h → Sec.{v, u} L q h → Prop} {a : Cd Bs p L}

/-- A tree that is an element is, on a cover, related to a raw element of the domain. -/
theorem quot_tree_locally (o : Ok (.quot D a R)) : ∀ {s : K.P} {hs : K.le s p} (τ : LE.{v, u} L s hs),
    LE.elN (QHer D) (QQ D a R D a R) τ → Loc s (fun t kt => ∃ x : Sec.{v, u} L t (K.trans kt hs),
      QHer D t (K.trans kt hs) x ∧ LE.NR (QQ D a R D a R) τ (LE.ret x) t kt (K.refl t)) := by
  intro s hs τ
  induction τ with
  | @ret s hs x =>
    intro e
    have e' : QHer D s hs x := e
    exact Loc.unit fun t kt => ⟨rs x kt, e'.res t kt, Loc.unit fun u ku => qq_refl o u _ _ _ (e'.res u _)⟩
  | @gn s hs C c ih =>
    intro e
    refine Loc.of_cover C fun u ku m => Loc.mono (fun t kt ⟨x, d, n⟩ => ⟨x, d, Loc.unit fun w kw m' =>
      (quot_per o w).trans _ _ _ w _ _ _ (K.refl w)
        ((quot_per o w).symm _ _ w _ _ (K.refl w) (e.2 u ku m w (K.trans kw kt) m'))
        (LE.NR_mono _ _ n w kw)⟩) (ih u ku m (e.1 u ku m))

/-- Every element of a quotient of the universe is, on a cover, related to the class of an element of the underlying
code. -/
theorem quot_locally_mk (o : Ok (.quot D a R)) {q : K.P} {h : K.le q p} {z : Sec.{v, u} (LE.{v, u} L) q h}
    (hz : el (.quot D a R) q h z) :
    Loc q (fun s k => ∃ x : Sec.{v, u} L s (K.trans k h), el a s (K.trans k h) x ∧
      rel (.quot D a R) (.quot D a R) s (K.trans k h) (K.trans k h) (rs z k) (qmk x)) := by
  have hz' : LE.elS (QHer D) (QQ D a R D a R) z := hz
  refine Loc.mono (fun t kt ⟨x, d, n⟩ => ⟨x, quot_her_el o d, ?_⟩)
    (quot_tree_locally o (z q (K.refl q)) (hz' q (K.refl q)).1)
  have rr : ∀ {s : K.P} (k : K.le s t) (u : K.P) (k₁ : K.le u t) (k₂ : K.le u s),
      LE.NR (QQ D a R D a R) (LE.ret x) (LE.ret (rs x k)) u k₁ k₂ :=
    fun _ u _ _ => Loc.unit fun w _ => qq_refl o w _ _ _ (d.res w _)
  refine Loc.unit fun s k u ku => ⟨?_, ?_⟩
  · exact (quot_per o u).trans _ _ _ u _ _ _ (K.refl u)
      ((quot_per o u).trans _ _ _ u _ _ _ (K.refl u)
        (LE.NR_mono _ _ ((quot_per o s).symm _ _ s _ _ (K.refl s) ((hz' q (K.refl q)).2 s (K.trans k kt))) u ku)
        (LE.NR_mono _ _ n u (K.trans ku k)))
      (rr (K.trans ku k) u (K.trans ku k) (K.refl u))
  · exact (quot_per o u).trans _ _ _ u _ _ _ (K.refl u)
      ((quot_per o u).trans _ _ _ u _ _ _ (K.refl u)
        ((quot_per o u).symm _ _ u _ _ (K.refl u) ((hz' q (K.refl q)).2 u (K.trans ku (K.trans k kt))))
        (LE.NR_mono _ _ n u (K.trans ku k)))
      (rr k u (K.trans ku k) ku)

end Local

end Cd

end Sheaf.Glue
