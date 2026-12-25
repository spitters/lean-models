/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Sheaf.Glue.IndexedW
import Sheaf.Glue.WElim
import Sheaf.Glue.PiOps

/-!
# The universe of sheaves with gluing: the dependent eliminator of the indexed W-type

Let `w D a b E` be a W-type of the universe with an indexing `X` by a code `ι` (`Sheaf/Glue/IndexedW.lean`). This
file has the eliminator of the indexed W-type with a motive that is a family of codes over the pairs of an element
of the W-type and an index at which it is well-indexed.

* `Cd.WDPAlg`, `Cd.welimP`: the eliminator of the W-type (`Sheaf/Glue/WElim.lean`) for the dependent algebras
  whose step is defined at the good families of induction hypotheses only: the step takes the proof that the
  family is good. The cast of the universe is defined on elements, so a step that casts its induction hypotheses
  is of this form.
* `Cd.widx`: the index of an element of the W-type, the recursor into the code of indices with the output index as
  step. `Cd.widx_of_WIS`, `Cd.WIS_unique`: an element is well-indexed only at the indices that are related to its
  index, so the index of a well-indexed element is unique up to the relation.
* `Cd.IWD`, `Cd.IWMot`: the domain of the motive and the hypotheses on a motive, a family of codes of the universe
  that is coherent at related trees and related indices. `Cd.ceq`: it is then coherent at related trees.
* `Cd.piC`: the motive over the W-type, at an element the product, over the proofs that the element is
  well-indexed at its index, of the motive at the element and its index.
* `Cd.IWAlg`: an algebra. The step takes a node on elements whose sections of subtrees are well-indexed at the
  input indices of their positions and a good family of induction hypotheses, an element of the motive at every
  section of subtrees and the input index of its position; its value is an element of the motive at the node and
  the output index of its shape (`step_el`), it respects the relations (`step_rel`) and commutes with restriction
  (`step_res`).
* `Cd.iwelim`: the eliminator, at an element and an index at which it is well-indexed, with `Cd.iwelim_el`,
  `Cd.iwelim_rel`, `Cd.iwelim_rel_res`, `Cd.iwelim_res` and the computation rule `Cd.iwelim_sup`.

The construction is the eliminator of the W-type at the motive `Cd.piC`. Its step at a node is the function that
takes a proof that the node is well-indexed at its index to the cast, from the output index of the shape, of the
step of the algebra at the casts of the values of the induction hypotheses to the input indices. The eliminator of
the indexed W-type is the cast of the value of that eliminator to the index.
-/

set_option autoImplicit false

universe v u

namespace Sheaf.Glue

open Sheaf

variable {K : BasePreorder.{v}} [Topology K] {Bs : Base.{v, u} K} [Base.Strict Bs]

namespace Cd

variable {p : K.P} {L : ∀ q, K.le q p → Type (max v u)} {D : ∀ q (h : K.le q p), Sec.{v, u} L q h → Prop}
  {M : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h), D q h x → ∀ s, K.le s q → Type (max v u)}
  {E : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h) (d : D q h x) s (k : K.le s q),
    Sec.{v, u} (M q h x d) s k → Prop}
  {a : Cd Bs p L} {b : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h) (d : D q h x), Cd Bs q (M q h x d)}

/-! ## The eliminator of the W-type for the algebras with a partial step -/

section Partial

variable {DW : ∀ q (h : K.le q p), Sec.{v, u} (Tr L D M E) q h → Prop}
  {N : ∀ q (h : K.le q p) (z : Sec.{v, u} (Tr L D M E) q h), DW q h z → ∀ s, K.le s q → Type (max v u)}
  {c : ∀ q (h : K.le q p) (z : Sec.{v, u} (Tr L D M E) q h) (dz : DW q h z), Cd Bs q (N q h z dz)}

/-- A dependent algebra with a partial step for the W-type `w D a b E` in the family of codes `c` over its
elements. The step takes a node on elements, a family of induction hypotheses and the proof that the family is
good. -/
structure WDPAlg (os : Ok (.sigma DW (.w D a b E) c)) where
  /-- The step at a good family of induction hypotheses: a raw element of the motive at the node. -/
  step : ∀ s (hs : K.le s p) (x : Sec.{v, u} L s hs) (hx : el a s hs x) (F : WFam os.1 x hx)
    (C : WCoh os.1 x hx F) (ψ : WHyp os x hx F C), WDGood os x hx F C ψ →
    Sec.{v, u} (N s hs (wsup os.1 x hx F) (sdom os (wsup_el os.1 x hx F C.1 C.2))) s (K.refl s)
  /-- The step is an element of the motive at the node. -/
  step_el : ∀ s hs x hx F C ψ (g : WDGood os x hx F C ψ),
    el (c s hs (wsup os.1 x hx F) (sdom os (wsup_el os.1 x hx F C.1 C.2))) s (K.refl s) (step s hs x hx F C ψ g)
  /-- The steps at two nodes are related, between the codes of the motive at the two nodes, when the shapes are
  related and, at related positions, the sections of subtrees are related and the induction hypotheses are
  related. -/
  step_rel : ∀ s hs x hx F C ψ x' hx' F' C' ψ' (g : WDGood os x hx F C ψ) (g' : WDGood os x' hx' F' C' ψ'),
    rel a a s hs hs x x' →
    (∀ s₁ (k₁ : K.le s₁ s) u (ku : K.le u s₁) y e s₂ (k₂ : K.le s₂ s) u' (ku' : K.le u' s₂) y' e' w
        (kw : K.le w u) (kw' : K.le w u'),
      rel (b s₁ (K.trans k₁ hs) (rs x k₁) (wdom os.1 hx s₁ k₁))
        (b s₂ (K.trans k₂ hs) (rs x' k₂) (wdom os.1 hx' s₂ k₂)) w (K.trans kw ku) (K.trans kw' ku') (rs y kw)
        (rs y' kw') →
      rel (.w D a b E) (.w D a b E) w (K.trans kw (K.trans ku (K.trans k₁ hs)))
        (K.trans kw' (K.trans ku' (K.trans k₂ hs))) (rs (F s₁ k₁ u ku y e) kw) (rs (F' s₂ k₂ u' ku' y' e') kw') ∧
      rel (c u (K.trans ku (K.trans k₁ hs)) (F s₁ k₁ u ku y e) (sdom os (C.1 s₁ k₁ u ku y e)))
        (c u' (K.trans ku' (K.trans k₂ hs)) (F' s₂ k₂ u' ku' y' e') (sdom os (C'.1 s₂ k₂ u' ku' y' e'))) w kw kw'
        (rs (ψ s₁ k₁ u ku y e) kw) (rs (ψ' s₂ k₂ u' ku' y' e') kw')) →
    rel (c s hs (wsup os.1 x hx F) (sdom os (wsup_el os.1 x hx F C.1 C.2)))
      (c s hs (wsup os.1 x' hx' F') (sdom os (wsup_el os.1 x' hx' F' C'.1 C'.2))) s (K.refl s) (K.refl s)
      (step s hs x hx F C ψ g) (step s hs x' hx' F' C' ψ' g')
  /-- The restriction of the step is related to the step at the restrictions, between the codes of the motive at
  the node and at its restriction. -/
  step_res : ∀ s hs x hx F C ψ (g : WDGood os x hx F C ψ) t (kt : K.le t s),
    rel (c s hs (wsup os.1 x hx F) (sdom os (wsup_el os.1 x hx F C.1 C.2)))
      (c t (K.trans kt hs) (wsup os.1 (rs x kt) (el_mono a hx t kt) (fun s' k => F s' (K.trans k kt)))
        (sdom os (wsup_el os.1 (rs x kt) (el_mono a hx t kt) (fun s' k => F s' (K.trans k kt)) (C.res kt).1
          (C.res kt).2))) t kt (K.refl t)
      (rs (step s hs x hx F C ψ g) kt)
      (step t (K.trans kt hs) (rs x kt) (el_mono a hx t kt) (fun s' k => F s' (K.trans k kt)) (C.res kt)
        (fun s' k => ψ s' (K.trans k kt)) (g.res kt))

/-- A dependent algebra is a dependent algebra with a partial step. -/
def WDAlg.toPartial {os : Ok (.sigma DW (.w D a b E) c)} (A : WDAlg os) : WDPAlg os where
  step := fun s hs x hx F C ψ _ => A.step s hs x hx F C ψ
  step_el := A.step_el
  step_rel := A.step_rel
  step_res := A.step_res

variable (S : Base.Amalg Bs) (os : Ok (.sigma DW (.w D a b E) c)) (A : WDPAlg os)

section One

variable {s : K.P} {hs : K.le s p} {x : Sec.{v, u} L s hs} (d : D s hs x)
  (φ : ∀ u (ku : K.le u s) (y : Sec.{v, u} (M s hs x d) u ku), E s hs x d u ku y →
    Sec.{v, u} (SgL DW N) u (K.trans ku hs))
  (G : WGood (E := E) b (.sigma DW (.w D a b E) c) x d φ)

/-- The paired step of an algebra with a partial step at a good family of results in the sum of the motive. -/
def qstep : Sec.{v, u} (SgL DW N) s hs :=
  spair S os (wsup os.1 x (wshape os d) (pF S os d φ))
    (wsup_el os.1 x (wshape os d) (pF S os d φ) (pC S os d φ G).1 (pC S os d φ G).2)
    (A.step s hs x (wshape os d) (pF S os d φ) (pC S os d φ G) (pψ S os d φ G) (pψ_good S os d φ G))
    (A.step_el s hs x (wshape os d) (pF S os d φ) (pC S os d φ G) (pψ S os d φ G) (pψ_good S os d φ G))

/-- The paired step at a good family is an element of the sum of the motive. -/
theorem qstep_el : el (.sigma DW (.w D a b E) c) s hs (qstep S os A d φ G) :=
  spair_el S os _ _ _ _

end One

section Two

variable {s : K.P} {hs : K.le s p} {x : Sec.{v, u} L s hs} (d : D s hs x)
  (φ : ∀ u (ku : K.le u s) (y : Sec.{v, u} (M s hs x d) u ku), E s hs x d u ku y →
    Sec.{v, u} (SgL DW N) u (K.trans ku hs))
  {s' : K.P} {hs' : K.le s' p} {x' : Sec.{v, u} L s' hs'} (d' : D s' hs' x')
  (φ' : ∀ u (ku : K.le u s') (y : Sec.{v, u} (M s' hs' x' d') u ku), E s' hs' x' d' u ku y →
    Sec.{v, u} (SgL DW N) u (K.trans ku hs'))
  (G : WGood (E := E) b (.sigma DW (.w D a b E) c) x d φ)
  (G' : WGood (E := E) b (.sigma DW (.w D a b E) c) x' d' φ')
  {t : K.P} (kt : K.le t s) (kt' : K.le t s') (H : WRel₂ a b c d φ d' φ' kt kt')
  (r : rel a a t (K.trans kt hs) (K.trans kt' hs') (rs x kt) (rs x' kt'))

include H r in
/-- The paired steps at two good families at two shapes are related at a stage below the stages of both, when the
shapes are related there and the families are related at related positions. -/
theorem qstep_rel :
    rel (.sigma DW (.w D a b E) c) (.sigma DW (.w D a b E) c) t (K.trans kt hs) (K.trans kt' hs')
      (rs (qstep S os A d φ G) kt) (rs (qstep S os A d' φ' G') kt') := by
  have hx := wshape os d
  have hx' := wshape os d'
  have C := pC S os d φ G
  have C' := pC S os d' φ' G'
  have gψ := pψ_good S os d φ G
  have gψ' := pψ_good S os d' φ' G'
  have Z : el (.w D a b E) s hs (wsup os.1 x hx (pF S os d φ)) := wsup_el os.1 x hx _ C.1 C.2
  have Z' : el (.w D a b E) s' hs' (wsup os.1 x' hx' (pF S os d' φ')) := wsup_el os.1 x' hx' _ C'.1 C'.2
  have HF : ∀ s₁ (k₁ : K.le s₁ t) u (ku : K.le u s₁) y e s₂ (k₂ : K.le s₂ t) u' (ku' : K.le u' s₂) y' e' w
      (kw : K.le w u) (kw' : K.le w u'),
      rel (b s₁ (K.trans k₁ (K.trans kt hs)) (rs (rs x kt) k₁) (wdom os.1 (el_mono a hx t kt) s₁ k₁))
        (b s₂ (K.trans k₂ (K.trans kt' hs')) (rs (rs x' kt') k₂) (wdom os.1 (el_mono a hx' t kt') s₂ k₂)) w
        (K.trans kw ku) (K.trans kw' ku') (rs y kw) (rs y' kw') →
      rel (.w D a b E) (.w D a b E) w (K.trans kw (K.trans ku (K.trans k₁ (K.trans kt hs))))
        (K.trans kw' (K.trans ku' (K.trans k₂ (K.trans kt' hs'))))
        (rs (pF S os d φ s₁ (K.trans k₁ kt) u ku y e) kw) (rs (pF S os d' φ' s₂ (K.trans k₂ kt') u' ku' y' e') kw') ∧
      rel (c u (K.trans ku (K.trans k₁ (K.trans kt hs))) (pF S os d φ s₁ (K.trans k₁ kt) u ku y e)
          (sdom os (C.1 s₁ (K.trans k₁ kt) u ku y e)))
        (c u' (K.trans ku' (K.trans k₂ (K.trans kt' hs'))) (pF S os d' φ' s₂ (K.trans k₂ kt') u' ku' y' e')
          (sdom os (C'.1 s₂ (K.trans k₂ kt') u' ku' y' e'))) w kw kw'
        (rs (pψ S os d φ G s₁ (K.trans k₁ kt) u ku y e) kw)
        (rs (pψ S os d' φ' G' s₂ (K.trans k₂ kt') u' ku' y' e') kw') :=
    fun _ k₁ _ ku y e _ k₂ _ ku' y' e' _ kw kw' rr =>
      ⟨pF_rel S os d φ d' φ' G G' kt kt' H r k₁ ku y e k₂ ku' y' e' kw kw' rr,
        pψ_rel S os d φ d' φ' G G' kt kt' H r k₁ ku y e k₂ ku' y' e' kw kw' rr⟩
  have R₁ : rel (.w D a b E) (.w D a b E) t (K.trans kt hs) (K.trans kt' hs')
      (wsup os.1 (rs x kt) (el_mono a hx t kt) (fun s₁ k => pF S os d φ s₁ (K.trans k kt)))
      (wsup os.1 (rs x' kt') (el_mono a hx' t kt') (fun s₁ k => pF S os d' φ' s₁ (K.trans k kt'))) :=
    wsup_rel os.1 (rs x kt) (el_mono a hx t kt) (fun s₁ k => pF S os d φ s₁ (K.trans k kt)) (rs x' kt')
      (el_mono a hx' t kt') (fun s₁ k => pF S os d' φ' s₁ (K.trans k kt')) (C.res kt).1 (C'.res kt').1 r
      (fun s₁ k₁ u ku y e s₂ k₂ u' ku' y' e' w kw kw' rr => (HF s₁ k₁ u ku y e s₂ k₂ u' ku' y' e' w kw kw' rr).1)
  have X₃ := A.step_rel t (K.trans kt hs) (rs x kt) (el_mono a hx t kt) (fun s₁ k => pF S os d φ s₁ (K.trans k kt))
    (C.res kt) (fun s₁ k => pψ S os d φ G s₁ (K.trans k kt)) (rs x' kt') (el_mono a hx' t kt')
    (fun s₁ k => pF S os d' φ' s₁ (K.trans k kt')) (C'.res kt') (fun s₁ k => pψ S os d' φ' G' s₁ (K.trans k kt'))
    (gψ.res kt) (gψ'.res kt') r HF
  have X₂ := A.step_res s hs x hx (pF S os d φ) C (pψ S os d φ G) gψ t kt
  have X₂' := A.step_res s' hs' x' hx' (pF S os d' φ') C' (pψ S os d' φ' G') gψ' t kt'
  have X₁ := spair_snd S os (wsup os.1 x hx (pF S os d φ)) Z
    (A.step s hs x hx (pF S os d φ) C (pψ S os d φ G) gψ)
    (A.step_el s hs x hx (pF S os d φ) C (pψ S os d φ G) gψ) t kt
  have X₁' := spair_snd S os (wsup os.1 x' hx' (pF S os d' φ')) Z'
    (A.step s' hs' x' hx' (pF S os d' φ') C' (pψ S os d' φ' G') gψ')
    (A.step_el s' hs' x' hx' (pF S os d' φ') C' (pψ S os d' φ' G') gψ') t kt'
  have E₀ := el_rel (.w D a b E) (el_mono (.w D a b E) Z t kt)
  have E₀' := el_rel (.w D a b E) (el_mono (.w D a b E) Z' t kt')
  refine srel_intro os (el_mono _ (qstep_el S os A d φ G) t kt) (el_mono _ (qstep_el S os A d' φ' G') t kt') R₁ ?_
  exact coh_trans os.2.1 os.2.2.2 (rel_symm _ _ X₁)
    (coh_trans os.2.1 os.2.2.2 X₂
      (coh_trans os.2.1 os.2.2.2 X₃ (coh_trans os.2.1 os.2.2.2 (rel_symm _ _ X₂') X₁' E₀' E₀') R₁ E₀') E₀ R₁)
    E₀ R₁

end Two

/-- The algebra of the fold in the partial elements of the sum of the motive, for an algebra with a partial
step. -/
def WDPAlg.toAlg : Alg (E := E) (LE.Target.partT (qTarget S os)) (WA a a) (WB b b) p where
  step := fun _ _ x d φ t kt =>
    ⟨Good (LE.Target.partT (qTarget S os)) (WB b b) x d φ,
      fun g => qstep S os A d (ptotF S os d φ g) (ptotF_good S os d φ g) t kt⟩
  step_el := fun _ _ _ d φ _ g => ⟨fun _ _ => g, qstep_el S os A d (ptotF S os d φ g) (ptotF_good S os d φ g)⟩
  step_rel := fun _ _ _ d φ _ _ _ d' φ' t kt kt' _ g g' hA hB =>
    LE.Target.ptot_r_intro (qTarget S os) (fun _ _ => g) (fun _ _ => g')
      (qstep_rel S os A d (ptotF S os d φ g) d' (ptotF S os d' φ' g') (ptotF_good S os d φ g)
        (ptotF_good S os d' φ' g') kt kt'
        (fun u ku y e u' ku' y' e' w kw kw' rr =>
          rel_trans_self os
            (LE.Target.ptot_r (qTarget S os)
              ((hB u ku w kw).1 y (rs y' kw') e (wposE os (el_mono _ (wposEl os e') w kw')) rr)
              (fun w' kw'' => LE.Target.pel_dom (qTarget S os) (g.1 u (K.trans ku kt) y e) w' (K.trans kw'' kw))
              (LE.Target.pel_dom (qTarget S os) (g'.1 w (K.trans kw (K.trans ku kt')) (rs y' kw')
                (wposE os (el_mono _ (wposEl os e') w kw')))))
            (rel_symm _ _ ((ptotF_good S os d' φ' g').2 u' (K.trans ku' kt') w kw' y' (rs y' kw') e'
              (wposE os (el_mono _ (wposEl os e') w kw')) (el_rel _ (el_mono _ (wposEl os e') w kw')))))
        (hA t (K.refl t)))

section Rec

variable {q : K.P} {h : K.le q p}

/-- The fold of an element of the W-type into the sum of the motive, for an algebra with a partial step. -/
def wqpair (z : Sec.{v, u} (Tr L D M E) q h) (hz : el (.w D a b E) q h z) : Sec.{v, u} (SgL DW N) q h :=
  LE.Target.ptot (foldTS (A.toAlg S os) z hz h)
    (LE.Target.pel_dom (qTarget S os) (foldTS_el (A.toAlg S os) hz h))

/-- The fold of an element is an element of the sum of the motive. -/
theorem wqpair_el {z : Sec.{v, u} (Tr L D M E) q h} (hz : el (.w D a b E) q h z) :
    el (.sigma DW (.w D a b E) c) q h (wqpair S os A z hz) :=
  LE.Target.pel_el (qTarget S os) (foldTS_el (A.toAlg S os) hz h)

/-- The fold respects the relation of the W-type. -/
theorem wqpair_rel {z z' : Sec.{v, u} (Tr L D M E) q h} (hz : el (.w D a b E) q h z)
    (hz' : el (.w D a b E) q h z') (R : rel (.w D a b E) (.w D a b E) q h h z z') :
    rel (.sigma DW (.w D a b E) c) (.sigma DW (.w D a b E) c) q h h (wqpair S os A z hz) (wqpair S os A z' hz') :=
  LE.Target.ptot_r (qTarget S os) (foldTS_resp (A.toAlg S os) hz hz' h R) _ _

/-- The fold commutes with restriction, up to the relation of the sum. -/
theorem wqpair_res {z : Sec.{v, u} (Tr L D M E) q h} (hz : el (.w D a b E) q h z) (s : K.P) (k : K.le s q) :
    rel (.sigma DW (.w D a b E) c) (.sigma DW (.w D a b E) c) s (K.trans k h) (K.trans k h)
      (rs (wqpair S os A z hz) k) (wqpair S os A (rs z k) (el_mono (.w D a b E) hz s k)) :=
  LE.Target.ptot_r (qTarget S os) (foldTS_res (A.toAlg S os) hz h s k)
    (fun w kw => LE.Target.pel_dom (qTarget S os) (foldTS_el (A.toAlg S os) hz h) w (K.trans kw k))
    (LE.Target.pel_dom (qTarget S os) (foldTS_el (A.toAlg S os) (el_mono (.w D a b E) hz s k) (K.trans k h)))

/-- The families of the folds at the sections of subtrees of a node are good. -/
theorem wqpair_good (x : Sec.{v, u} L q h) (hx : el a q h x) (F : WFam os.1 x hx) (C : WCoh os.1 x hx F) :
    WGood (E := E) b (.sigma DW (.w D a b E) c) x (wdom os.1 hx q (K.refl q)) (fun u ku y e =>
      wqpair S os A (F q (K.refl q) u ku y e) (C.1 q (K.refl q) u ku y e)) :=
  ⟨fun u ku y e => wqpair_el S os A (C.1 q (K.refl q) u ku y e), fun u ku w kw y y' e e' r =>
    rel_trans_self os (wqpair_res S os A (C.1 q (K.refl q) u ku y e) w kw)
      (wqpair_rel S os A _ _ (C.2 q (K.refl q) u ku y e q (K.refl q) w (K.trans kw ku) y' e' w kw (K.refl w) r))⟩

/-- The computation rule of the fold: the fold at a node is related to the paired step at the folds at the
sections of subtrees. -/
theorem wqpair_sup (x : Sec.{v, u} L q h) (hx : el a q h x) (F : WFam os.1 x hx) (C : WCoh os.1 x hx F) :
    rel (.sigma DW (.w D a b E) c) (.sigma DW (.w D a b E) c) q h h
      (wqpair S os A (wsup os.1 x hx F) (wsup_el os.1 x hx F C.1 C.2))
      (qstep S os A (wdom os.1 hx q (K.refl q)) (fun u ku y e =>
        wqpair S os A (F q (K.refl q) u ku y e) (C.1 q (K.refl q) u ku y e)) (wqpair_good S os A x hx F C)) := by
  have g₂ : Good (LE.Target.partT (qTarget S os)) (WB b b) x (wdom os.1 hx q (K.refl q)) (fun u ku y e =>
      foldTS (A.toAlg S os) (F q (K.refl q) u ku y e) (C.1 q (K.refl q) u ku y e) (K.trans ku h)) :=
    ⟨fun u ku y e => foldTS_el (A.toAlg S os) _ _, fun u ku w kw y y' e e' r =>
      (LE.Target.partT (qTarget S os)).r_trans
        (foldTS_res (A.toAlg S os) (C.1 q (K.refl q) u ku y e) (K.trans ku h) w kw)
        (foldTS_resp (A.toAlg S os) _ _ _
          (C.2 q (K.refl q) u ku y e q (K.refl q) w (K.trans kw ku) y' e' w kw (K.refl w) r))⟩
  exact LE.Target.ptot_r (qTarget S os)
    (foldTS_sup (A.toAlg S os) h x (wdom os.1 hx) F C.1 (fun s k => rel_mono a a q h h x x (el_rel a hx) s k) C.2
      (wsup_el os.1 x hx F C.1 C.2))
    (LE.Target.pel_dom (qTarget S os) (foldTS_el (A.toAlg S os) (wsup_el os.1 x hx F C.1 C.2) h))
    (fun _ _ => g₂)

end Rec

/-- The first projection of the fold at an element of the W-type is related to the element. -/
theorem wqpair_fst {q : K.P} {h : K.le q p} (z : Sec.{v, u} (Tr L D M E) q h) (hz : el (.w D a b E) q h z) :
    rel (.w D a b E) (.w D a b E) q h h (sfst (wqpair S os A z hz)) z := by
  refine w_ind S os.1 (fun s hs z => ∀ hz, rel (.w D a b E) (.w D a b E) s hs hs (sfst (wqpair S os A z hz)) z)
    ?_ ?_ ?_ z hz hz
  · exact fun s hs z z' hz hz' r H hz'' =>
      rel_trans_self os.1 (sfst_rel os (wqpair_el S os A hz'') (wqpair_el S os A hz)
        (wqpair_rel S os A hz'' hz (rel_symm _ _ r))) (rel_trans_self os.1 (H hz) r)
  · exact fun s hs z _ H hz' => rel_loc _ _ s hs hs _ _ (Loc.mono (fun t kt Ht =>
      rel_trans_self os.1 (sfst_res (wqpair_el S os A hz') t kt)
        (rel_trans_self os.1 (sfst_rel os (el_mono _ (wqpair_el S os A hz') t kt) (wqpair_el S os A _)
          (wqpair_res S os A hz' t kt)) (Ht (el_mono (.w D a b E) hz' t kt)))) H)
  · intro s hs x hx F C IH hz'
    refine rel_trans_self os.1 (sfst_rel os (wqpair_el S os A hz') (qstep_el S os A _ _ _)
      (wqpair_sup S os A x hx F C)) ?_
    exact wsup_rel os.1 x hx _ x hx F (pC S os _ _ (wqpair_good S os A x hx F C)).1 C.1 (el_rel a hx)
      (fun s₁ k₁ u ku y e s₂ k₂ u' ku' y' e' w kw kw' rr =>
        rel_trans_self os.1 (rel_mono _ _ u _ _ _ _ (IH s (K.refl s) u (K.trans ku k₁) _ _ (C.1 _ _ _ _ _ _)) w kw)
          (wsub_pos S os x hx F C k₁ ku y e k₂ ku' y' e' kw kw' rr))

section Elim

variable {q : K.P} {h : K.le q p}

/-- The dependent eliminator of the W-type for an algebra with a partial step: the cast of the second projection
of the fold at `z`, from the code of the motive at the first projection to the code of the motive at `z`. -/
def welimP (z : Sec.{v, u} (Tr L D M E) q h) (hz : el (.w D a b E) q h z) :
    Sec.{v, u} (N q h z (sdom os hz)) q (K.refl q) :=
  coe S (os.2.2.1 q h (sfst (wqpair S os A z hz)) (sfst_dom (wqpair S os A z hz))) (os.2.2.1 q h z (sdom os hz))
    (os.2.2.2 q h (sfst (wqpair S os A z hz)) (sfst_dom (wqpair S os A z hz)) q (K.refl q) z (sdom os hz)
      (wqpair_fst S os A z hz))
    (ssnd (wqpair S os A z hz)) (ssnd_el (wqpair_el S os A hz))

/-- The eliminator at an element of the W-type is an element of the motive at that element. -/
theorem welimP_el (z : Sec.{v, u} (Tr L D M E) q h) (hz : el (.w D a b E) q h z) :
    el (c q h z (sdom os hz)) q (K.refl q) (welimP S os A z hz) :=
  coe_el S _ _ _ _

/-- The second projection of the fold is related to the eliminator. -/
theorem welimP_snd (z : Sec.{v, u} (Tr L D M E) q h) (hz : el (.w D a b E) q h z) :
    rel (c q h (sfst (wqpair S os A z hz)) (sfst_dom (wqpair S os A z hz))) (c q h z (sdom os hz)) q (K.refl q)
      (K.refl q) (ssnd (wqpair S os A z hz)) (welimP S os A z hz) :=
  coe_rel S _ _ _ _

end Elim

/-- The eliminator respects the relation of the W-type, across stages: at two elements at two stages whose
restrictions to a common later stage are related, the restrictions of its values are related, between the codes of
the motive at the two elements. -/
theorem welimP_rel_res {u : K.P} {hu : K.le u p} {u' : K.P} {hu' : K.le u' p} {z : Sec.{v, u} (Tr L D M E) u hu}
    {z' : Sec.{v, u} (Tr L D M E) u' hu'} (hz : el (.w D a b E) u hu z) (hz' : el (.w D a b E) u' hu' z')
    {w : K.P} (kw : K.le w u) (kw' : K.le w u')
    (R : rel (.w D a b E) (.w D a b E) w (K.trans kw hu) (K.trans kw' hu') (rs z kw) (rs z' kw')) :
    rel (c u hu z (sdom os hz)) (c u' hu' z' (sdom os hz')) w kw kw' (rs (welimP S os A z hz) kw)
      (rs (welimP S os A z' hz') kw') := by
  have RR : rel (.sigma DW (.w D a b E) c) (.sigma DW (.w D a b E) c) w (K.trans kw hu) (K.trans kw' hu')
      (rs (wqpair S os A z hz) kw) (rs (wqpair S os A z' hz') kw') :=
    rel_trans_self os (wqpair_res S os A hz w kw)
      (rel_trans_self os (wqpair_rel S os A _ _ R) (rel_symm _ _ (wqpair_res S os A hz' w kw')))
  have F₁ : rel (.w D a b E) (.w D a b E) w (K.trans kw hu) (K.trans kw hu) (rs z kw)
      (rs (sfst (wqpair S os A z hz)) kw) :=
    rel_symm _ _ (rel_mono _ _ u hu hu _ _ (wqpair_fst S os A z hz) w kw)
  have F₂ : rel (.w D a b E) (.w D a b E) w (K.trans kw hu) (K.trans kw' hu') (rs (sfst (wqpair S os A z hz)) kw)
      (rs (sfst (wqpair S os A z' hz')) kw') :=
    sfst_rel_res os (wqpair_el S os A hz) (wqpair_el S os A hz') RR
  have F₃ : rel (.w D a b E) (.w D a b E) w (K.trans kw' hu') (K.trans kw' hu')
      (rs (sfst (wqpair S os A z' hz')) kw') (rs z' kw') :=
    rel_mono _ _ u' hu' hu' _ _ (wqpair_fst S os A z' hz') w kw'
  exact coh_trans os.2.1 os.2.2.2
    (rel_symm _ _ (rel_mono _ _ u (K.refl u) (K.refl u) _ _ (welimP_snd S os A z hz) w kw))
    (coh_trans os.2.1 os.2.2.2 (ssnd_rel_res os (wqpair_el S os A hz) (wqpair_el S os A hz') RR)
      (rel_mono _ _ u' (K.refl u') (K.refl u') _ _ (welimP_snd S os A z' hz') w kw') F₂ F₃)
    F₁ (rel_trans_self os.1 F₂ F₃)

section Elim

variable {q : K.P} {h : K.le q p}

/-- The eliminator respects the relation of the W-type. -/
theorem welimP_rel {z z' : Sec.{v, u} (Tr L D M E) q h} (hz : el (.w D a b E) q h z)
    (hz' : el (.w D a b E) q h z') (R : rel (.w D a b E) (.w D a b E) q h h z z') :
    rel (c q h z (sdom os hz)) (c q h z' (sdom os hz')) q (K.refl q) (K.refl q) (welimP S os A z hz)
      (welimP S os A z' hz') :=
  welimP_rel_res S os A hz hz' (K.refl q) (K.refl q) R

/-- The eliminator commutes with restriction, up to the cast. -/
theorem welimP_res {z : Sec.{v, u} (Tr L D M E) q h} (hz : el (.w D a b E) q h z) (s : K.P) (k : K.le s q) :
    rel (c q h z (sdom os hz)) (c s (K.trans k h) (rs z k) (sdom os (el_mono (.w D a b E) hz s k))) s k (K.refl s)
      (rs (welimP S os A z hz) k) (welimP S os A (rs z k) (el_mono (.w D a b E) hz s k)) :=
  welimP_rel_res S os A hz (el_mono (.w D a b E) hz s k) k (K.refl s)
    (el_rel (.w D a b E) (el_mono (.w D a b E) hz s k))

/-- The eliminators at the sections of subtrees of a node are a good family of induction hypotheses. -/
theorem welimP_good (x : Sec.{v, u} L q h) (hx : el a q h x) (F : WFam os.1 x hx) (C : WCoh os.1 x hx F) :
    WDGood os x hx F C (fun s k u ku y e => welimP S os A (F s k u ku y e) (C.1 s k u ku y e)) :=
  ⟨fun _ _ _ _ _ _ => welimP_el S os A _ _, fun s₁ k₁ u ku y e s₂ k₂ u' ku' y' e' w kw kw' rr =>
    welimP_rel_res S os A (C.1 s₁ k₁ u ku y e) (C.1 s₂ k₂ u' ku' y' e') kw kw'
      (C.2 s₁ k₁ u ku y e s₂ k₂ u' ku' y' e' w kw kw' rr)⟩

/-- The computation rule: the eliminator at a node is related, in the code of the motive at the node, to the step
at the eliminators at the sections of subtrees. -/
theorem welimP_sup (x : Sec.{v, u} L q h) (hx : el a q h x) (F : WFam os.1 x hx) (C : WCoh os.1 x hx F) :
    rel (c q h (wsup os.1 x hx F) (sdom os (wsup_el os.1 x hx F C.1 C.2)))
      (c q h (wsup os.1 x hx F) (sdom os (wsup_el os.1 x hx F C.1 C.2))) q (K.refl q) (K.refl q)
      (welimP S os A (wsup os.1 x hx F) (wsup_el os.1 x hx F C.1 C.2))
      (A.step q h x hx F C (fun s k u ku y e => welimP S os A (F s k u ku y e) (C.1 s k u ku y e))
        (welimP_good S os A x hx F C)) := by
  have Z := wsup_el os.1 x hx F C.1 C.2
  have G := wqpair_good S os A x hx F C
  have P := qstep_el S os A (wdom os.1 hx q (K.refl q)) _ G
  have T₁ := rel_symm _ _ (welimP_snd S os A (wsup os.1 x hx F) Z)
  have T₂ := ssnd_rel os (wqpair_el S os A Z) P (wqpair_sup S os A x hx F C)
  have T₃ := ssnd_spair S os (wsup os.1 x hx (pF S os (wdom os.1 hx q (K.refl q)) (fun u ku y e =>
      wqpair S os A (F q (K.refl q) u ku y e) (C.1 q (K.refl q) u ku y e))))
    (wsup_el os.1 x hx _ (pC S os _ _ G).1 (pC S os _ _ G).2)
    (A.step q h x hx _ (pC S os _ _ G) (pψ S os _ _ G) (pψ_good S os _ _ G))
    (A.step_el q h x hx _ (pC S os _ _ G) (pψ S os _ _ G) (pψ_good S os _ _ G))
  have HC : ∀ s₁ (k₁ : K.le s₁ q) u (ku : K.le u s₁) y e s₂ (k₂ : K.le s₂ q) u' (ku' : K.le u' s₂) y' e' w
      (kw : K.le w u) (kw' : K.le w u'),
      rel (b s₁ (K.trans k₁ h) (rs x k₁) (wdom os.1 hx s₁ k₁)) (b s₂ (K.trans k₂ h) (rs x k₂) (wdom os.1 hx s₂ k₂))
        w (K.trans kw ku) (K.trans kw' ku') (rs y kw) (rs y' kw') →
      rel (.w D a b E) (.w D a b E) w (K.trans kw (K.trans ku (K.trans k₁ h)))
        (K.trans kw' (K.trans ku' (K.trans k₂ h)))
        (rs (pF S os (wdom os.1 hx q (K.refl q)) (fun u ku y e =>
          wqpair S os A (F q (K.refl q) u ku y e) (C.1 q (K.refl q) u ku y e)) s₁ k₁ u ku y e) kw)
        (rs (F s₂ k₂ u' ku' y' e') kw') :=
    fun s₁ k₁ u ku y e s₂ k₂ u' ku' y' e' w kw kw' rr =>
      rel_trans_self os.1
        (rel_mono _ _ u _ _ _ _ (wqpair_fst S os A _ (C.1 q (K.refl q) u (K.trans ku k₁) _ _)) w kw)
        (wsub_pos S os x hx F C k₁ ku y e k₂ ku' y' e' kw kw' rr)
  have T₄ := A.step_rel q h x hx _ (pC S os _ _ G) (pψ S os _ _ G) x hx F C
    (fun s k u ku y e => welimP S os A (F s k u ku y e) (C.1 s k u ku y e)) (pψ_good S os _ _ G)
    (welimP_good S os A x hx F C) (el_rel a hx)
    (fun s₁ k₁ u ku y e s₂ k₂ u' ku' y' e' w kw kw' rr =>
      ⟨HC s₁ k₁ u ku y e s₂ k₂ u' ku' y' e' w kw kw' rr,
        coh_trans os.2.1 os.2.2.2
          (rel_mono _ _ u (K.refl u) (K.refl u) _ _
            (welimP_snd S os A _ (C.1 q (K.refl q) u (K.trans ku k₁) _
              (wposE os (wpos_el S os.1 (wdom os.1 hx q (K.refl q)) hx k₁ ku y e)))) w kw)
          (welimP_rel_res S os A (C.1 q (K.refl q) u (K.trans ku k₁) _ _) (C.1 s₂ k₂ u' ku' y' e') kw kw'
            (wsub_pos S os x hx F C k₁ ku y e k₂ ku' y' e' kw kw' rr))
          (rel_mono _ _ u _ _ _ _ (wqpair_fst S os A _ (C.1 q (K.refl q) u (K.trans ku k₁) _ _)) w kw)
          (wsub_pos S os x hx F C k₁ ku y e k₂ ku' y' e' kw kw' rr)⟩)
  have W₁ := rel_symm _ _ (wqpair_fst S os A (wsup os.1 x hx F) Z)
  have W₂ := sfst_rel os (wqpair_el S os A Z) P (wqpair_sup S os A x hx F C)
  have W₃ : rel (.w D a b E) (.w D a b E) q h h (wsup os.1 x hx (pF S os (wdom os.1 hx q (K.refl q))
      (fun u ku y e => wqpair S os A (F q (K.refl q) u ku y e) (C.1 q (K.refl q) u ku y e)))) (wsup os.1 x hx F) :=
    wsup_rel os.1 x hx _ x hx F (pC S os _ _ G).1 C.1 (el_rel a hx) HC
  exact coh_trans os.2.1 os.2.2.2 T₁
    (coh_trans os.2.1 os.2.2.2 T₂ (coh_trans os.2.1 os.2.2.2 T₃ T₄ (el_rel _ (wsup_el os.1 x hx _
      (pC S os _ _ G).1 (pC S os _ _ G).2)) W₃) W₂ W₃)
    W₁ (rel_trans_self os.1 W₂ W₃)

end Elim

end Partial

/-! ## The index of an element of the W-type -/

section Idx

variable {LI : ∀ q, K.le q p → Type (max v u)} {ι : Cd Bs p LI} (X : WIdx ι a b E) (S : Base.Amalg Bs)
  (oι : Ok ι) (o : Ok (.w D a b E))

/-- The algebra of the index in the code of indices: the step at a shape is its output index. -/
def WIdx.alg : WAlg a b E ι where
  step := fun s hs x d _ => X.out s hs x d
  step_el := fun s hs x d _ _ => X.out_el s hs x d
  step_rel := fun s hs x d _ s' hs' x' d' _ t kt kt' _ _ hA _ =>
    X.out_rel s hs x d s' hs' x' d' t kt kt' (hA t (K.refl t))

/-- The index of an element of the W-type: the recursor into the code of indices, with the output index of the
shape at a node. -/
def widx {q : K.P} {h : K.le q p} (z : Sec.{v, u} (Tr L D M E) q h) (hz : el (.w D a b E) q h z) :
    Sec.{v, u} LI q h :=
  wrec S oι X.alg z hz

/-- The index of an element of the W-type is an element of the code of indices. -/
theorem widx_el {q : K.P} {h : K.le q p} (z : Sec.{v, u} (Tr L D M E) q h) (hz : el (.w D a b E) q h z) :
    el ι q h (widx X S oι z hz) :=
  wrec_el S oι X.alg hz

/-- The indices of two elements at two stages whose restrictions to a common later stage are related are related
there. -/
theorem widx_rel_res {u : K.P} {hu : K.le u p} {u' : K.P} {hu' : K.le u' p} {z : Sec.{v, u} (Tr L D M E) u hu}
    {z' : Sec.{v, u} (Tr L D M E) u' hu'} (hz : el (.w D a b E) u hu z) (hz' : el (.w D a b E) u' hu' z')
    {w : K.P} (kw : K.le w u) (kw' : K.le w u')
    (R : rel (.w D a b E) (.w D a b E) w (K.trans kw hu) (K.trans kw' hu') (rs z kw) (rs z' kw')) :
    rel ι ι w (K.trans kw hu) (K.trans kw' hu') (rs (widx X S oι z hz) kw) (rs (widx X S oι z' hz') kw') :=
  rel_trans_self oι (wrec_res S oι X.alg hz w kw)
    (rel_trans_self oι (wrec_rel S oι X.alg (el_mono _ hz w kw) (el_mono _ hz' w kw') R)
      (rel_symm _ _ (wrec_res S oι X.alg hz' w kw')))

variable {q : K.P} {h : K.le q p}

/-- The index of a node is related to the output index of its shape. -/
theorem widx_sup (x : Sec.{v, u} L q h) (hx : el a q h x) (F : WFam o x hx) (C : WCoh o x hx F) :
    rel ι ι q h h (widx X S oι (wsup o x hx F) (wsup_el o x hx F C.1 C.2))
      (X.out q h x (wdom o hx q (K.refl q))) :=
  wrec_sup S oι X.alg o x hx F C.1 C.2

include o in
/-- An element of the W-type is well-indexed only at the indices that are related to its index. -/
theorem widx_of_WIS {z : Sec.{v, u} (Tr L D M E) q h} (hz : el (.w D a b E) q h z) {j : Sec.{v, u} LI q h}
    (H : WIS X z j) : rel ι ι q h h j (widx X S oι z hz) := by
  refine rel_loc ι ι q h h _ _ (Loc.mono (fun s k ⟨x, hx, F, C, r⟩ => ?_) (w_locally_sup S o hz))
  have hn := wsup_el o x hx F C.1 C.2
  have Hs : WIS X (wsup o x hx F) (rs j k) :=
    WIS_resp oι o (el_mono _ hz s k) hn r (rel_mono ι ι q h h _ _ (WIS_idx oι H) s k) (WIS_mono H s k)
  have I := WIS_wsup_inv oι o x hx F C Hs
  exact rel_trans_self oι (rel_symm _ _ I.1)
    (rel_trans_self oι (rel_symm _ _ (widx_sup X S oι o x hx F C))
      (rel_trans_self oι (wrec_rel S oι X.alg hn (el_mono _ hz s k) (rel_symm _ _ r))
        (rel_symm _ _ (wrec_res S oι X.alg hz s k))))

include o in
/-- An element of the W-type that is well-indexed at an index is well-indexed at its index. -/
theorem widx_WIS {z : Sec.{v, u} (Tr L D M E) q h} (hz : el (.w D a b E) q h z) {j : Sec.{v, u} LI q h}
    (H : WIS X z j) : WIS X z (widx X S oι z hz) :=
  WIS_resp oι o hz hz (el_rel _ hz) (widx_of_WIS X S oι o hz H) H

include S oι o in
/-- The index of a well-indexed element of the W-type is unique up to the relation of the code of indices. -/
theorem WIS_unique {z : Sec.{v, u} (Tr L D M E) q h} (hz : el (.w D a b E) q h z) {j j' : Sec.{v, u} LI q h}
    (H : WIS X z j) (H' : WIS X z j') : rel ι ι q h h j j' :=
  rel_trans_self oι (widx_of_WIS X S oι o hz H) (rel_symm _ _ (widx_of_WIS X S oι o hz H'))

include S oι o in
/-- The indices of two well-indexed elements at two stages whose restrictions to a common later stage are related
are related there. -/
theorem WIS_unique_res {s₁ : K.P} {h₁ : K.le s₁ p} {z₁ : Sec.{v, u} (Tr L D M E) s₁ h₁} {j₁ : Sec.{v, u} LI s₁ h₁}
    (hz₁ : el (.w D a b E) s₁ h₁ z₁) (H₁ : WIS X z₁ j₁) {s₂ : K.P} {h₂ : K.le s₂ p}
    {z₂ : Sec.{v, u} (Tr L D M E) s₂ h₂} {j₂ : Sec.{v, u} LI s₂ h₂} (hz₂ : el (.w D a b E) s₂ h₂ z₂)
    (H₂ : WIS X z₂ j₂) {t : K.P} (k₁ : K.le t s₁) (k₂ : K.le t s₂)
    (r : rel (.w D a b E) (.w D a b E) t (K.trans k₁ h₁) (K.trans k₂ h₂) (rs z₁ k₁) (rs z₂ k₂)) :
    rel ι ι t (K.trans k₁ h₁) (K.trans k₂ h₂) (rs j₁ k₁) (rs j₂ k₂) :=
  WIS_unique X S oι o (el_mono _ hz₂ t k₂)
    (WIS_resp oι o (el_mono _ hz₁ t k₁) (el_mono _ hz₂ t k₂) r (WIS_idx oι (WIS_mono H₁ t k₁)) (WIS_mono H₁ t k₁))
    (WIS_mono H₂ t k₂)

end Idx

/-! ## The motive -/

section Motive

variable {LI : ∀ q, K.le q p → Type (max v u)} {ι : Cd Bs p LI} (X : WIdx ι a b E)

/-- The domain of the motive: the pairs of an element of the W-type and an index at which it is well-indexed. -/
def IWD (q : K.P) (h : K.le q p) (z : Sec.{v, u} (Tr L D M E) q h) (j : Sec.{v, u} LI q h) : Prop :=
  el (.w D a b E) q h z ∧ WIS X z j

variable {X} in
/-- The domain of the motive is stable under restriction. -/
theorem IWD.res {q : K.P} {h : K.le q p} {z : Sec.{v, u} (Tr L D M E) q h} {j : Sec.{v, u} LI q h}
    (d : IWD X q h z j) {s : K.P} (k : K.le s q) : IWD X s (K.trans k h) (rs z k) (rs j k) :=
  ⟨el_mono _ d.1 s k, WIS_mono d.2 s k⟩

variable {NC : ∀ q (h : K.le q p) (z : Sec.{v, u} (Tr L D M E) q h) (j : Sec.{v, u} LI q h), IWD X q h z j →
    ∀ s, K.le s q → Type (max v u)}
  (C : ∀ q (h : K.le q p) (z : Sec.{v, u} (Tr L D M E) q h) (j : Sec.{v, u} LI q h) (d : IWD X q h z j),
    Cd Bs q (NC q h z j d))

/-- A motive of the indexed W-type: a family of codes of the universe over the pairs of an element of the W-type
and an index at which it is well-indexed, that is coherent, with equal codes at a pair and at a pair of a later
stage with a related tree and a related index. -/
structure IWMot : Prop where
  /-- The codes of the motive are codes of the universe. -/
  ok : ∀ q h z j d, Ok (C q h z j d)
  /-- The codes of the motive at related trees and related indices are equal. -/
  coh : ∀ s (hs : K.le s p) z j d t (kt : K.le t s) z' j' d',
    rel (.w D a b E) (.w D a b E) t (K.trans kt hs) (K.trans kt hs) (rs z kt) z' →
    rel ι ι t (K.trans kt hs) (K.trans kt hs) (rs j kt) j' →
    eq (C s hs z j d) (C t (K.trans kt hs) z' j' d') t kt (K.refl t)

variable {X C} (S : Base.Amalg Bs) (oι : Ok ι) (o : Ok (.w D a b E)) (mC : IWMot X C)

include S oι o mC in
/-- The codes of a motive at two pairs at two stages are equal below both, where the restrictions of the trees are
related: the restrictions of the indices are then related. -/
theorem ceq {s₁ : K.P} {h₁ : K.le s₁ p} {z₁ : Sec.{v, u} (Tr L D M E) s₁ h₁} {j₁ : Sec.{v, u} LI s₁ h₁}
    (d₁ : IWD X s₁ h₁ z₁ j₁) {s₂ : K.P} {h₂ : K.le s₂ p} {z₂ : Sec.{v, u} (Tr L D M E) s₂ h₂}
    {j₂ : Sec.{v, u} LI s₂ h₂} (d₂ : IWD X s₂ h₂ z₂ j₂) {t : K.P} (k₁ : K.le t s₁) (k₂ : K.le t s₂)
    (r : rel (.w D a b E) (.w D a b E) t (K.trans k₁ h₁) (K.trans k₂ h₂) (rs z₁ k₁) (rs z₂ k₂)) :
    eq (C s₁ h₁ z₁ j₁ d₁) (C s₂ h₂ z₂ j₂ d₂) t k₁ k₂ :=
  eq_trans _ (C t (K.trans k₁ h₁) (rs z₁ k₁) (rs j₁ k₁) (d₁.res k₁)) _
    (mC.coh s₁ h₁ z₁ j₁ d₁ t k₁ _ _ (d₁.res k₁) (el_rel _ (el_mono _ d₁.1 t k₁))
      (WIS_idx oι (WIS_mono d₁.2 t k₁)))
    (eq_trans _ (C t (K.trans k₂ h₂) (rs z₂ k₂) (rs j₂ k₂) (d₂.res k₂)) _
      (mC.coh t (K.trans k₁ h₁) (rs z₁ k₁) (rs j₁ k₁) (d₁.res k₁) t (K.refl t) (rs z₂ k₂) (rs j₂ k₂) (d₂.res k₂) r
        (WIS_unique_res X S oι o d₁.1 d₁.2 d₂.1 d₂.2 k₁ k₂ r))
      (eq_symm _ _ (mC.coh s₂ h₂ z₂ j₂ d₂ t k₂ _ _ (d₂.res k₂) (el_rel _ (el_mono _ d₂.1 t k₂))
        (WIS_idx oι (WIS_mono d₂.2 t k₂)))))

include S oι o mC in
/-- Transitivity of the heterogeneous relations between the codes of a motive: at three pairs, at three stages,
whose trees have related restrictions to a common later stage. -/
theorem ctrans {s₁ : K.P} {h₁ : K.le s₁ p} {z₁ : Sec.{v, u} (Tr L D M E) s₁ h₁} {j₁ : Sec.{v, u} LI s₁ h₁}
    {d₁ : IWD X s₁ h₁ z₁ j₁} {s₂ : K.P} {h₂ : K.le s₂ p} {z₂ : Sec.{v, u} (Tr L D M E) s₂ h₂}
    {j₂ : Sec.{v, u} LI s₂ h₂} {d₂ : IWD X s₂ h₂ z₂ j₂} {s₃ : K.P} {h₃ : K.le s₃ p}
    {z₃ : Sec.{v, u} (Tr L D M E) s₃ h₃} {j₃ : Sec.{v, u} LI s₃ h₃} {d₃ : IWD X s₃ h₃ z₃ j₃}
    {t : K.P} {k₁ : K.le t s₁} {k₂ : K.le t s₂} {k₃ : K.le t s₃}
    {y₁ : Sec.{v, u} (NC s₁ h₁ z₁ j₁ d₁) t k₁} {y₂ : Sec.{v, u} (NC s₂ h₂ z₂ j₂ d₂) t k₂}
    {y₃ : Sec.{v, u} (NC s₃ h₃ z₃ j₃ d₃) t k₃}
    (R : rel (C s₁ h₁ z₁ j₁ d₁) (C s₂ h₂ z₂ j₂ d₂) t k₁ k₂ y₁ y₂)
    (R' : rel (C s₂ h₂ z₂ j₂ d₂) (C s₃ h₃ z₃ j₃ d₃) t k₂ k₃ y₂ y₃)
    (r : rel (.w D a b E) (.w D a b E) t (K.trans k₁ h₁) (K.trans k₂ h₂) (rs z₁ k₁) (rs z₂ k₂))
    (r' : rel (.w D a b E) (.w D a b E) t (K.trans k₂ h₂) (K.trans k₃ h₃) (rs z₂ k₂) (rs z₃ k₃)) :
    rel (C s₁ h₁ z₁ j₁ d₁) (C s₃ h₃ z₃ j₃ d₃) t k₁ k₃ y₁ y₃ :=
  rel_trans _ _ _ (ceq S oι o mC d₁ d₂ k₁ k₂ r) (ceq S oι o mC d₂ d₃ k₂ k₃ r') R R'

/-! ### The motive over the W-type -/

variable (X NC) in
/-- The local values of the motive over the W-type: the functions of the proofs that the element is well-indexed
at its index. -/
abbrev PiN : ∀ q (h : K.le q p) (z : Sec.{v, u} (Tr L D M E) q h), el (.w D a b E) q h z → ∀ s, K.le s q →
    Type (max v u) :=
  fun _ h z dz s k => (_ : Sec.{v, u} (fun _ _ => PUnit.{max v u + 1}) s k) →
    (H : WIS X (rs z k) (rs (widx X S oι z dz) k)) →
    Sec.{v, u} (NC s (K.trans k h) (rs z k) (rs (widx X S oι z dz) k) ⟨el_mono _ dz s k, H⟩) s (K.refl s)

variable (X C) in
/-- The motive over the W-type: at an element, the product, over the proofs that the element is well-indexed at
its index, of the motive at the element and its index. -/
abbrev piC (q : K.P) (h : K.le q p) (z : Sec.{v, u} (Tr L D M E) q h) (dz : el (.w D a b E) q h z) :
    Cd Bs q (PiN X NC S oι q h z dz) :=
  .pi (fun _ k _ => WIS X (rs z k) (rs (widx X S oι z dz) k))
    (.prf (fun _ k => WIS X (rs z k) (rs (widx X S oι z dz) k)))
    (fun s k _ H => C s (K.trans k h) (rs z k) (rs (widx X S oι z dz) k) ⟨el_mono _ dz s k, H⟩)

include o mC in
/-- The motive over the W-type is a family of codes of the universe. -/
theorem piC_ok (q : K.P) (h : K.le q p) (z : Sec.{v, u} (Tr L D M E) q h) (dz : el (.w D a b E) q h z) :
    Ok (piC X C S oι q h z dz) :=
  ⟨⟨fun s k H => WIS_loc oι o (el_mono _ dz s k) H, fun _ _ H t kt => WIS_mono H t kt⟩,
    fun s _ _ => ⟨fun H t kt => WIS_mono H t kt, fun H => H s (K.refl s)⟩,
    fun _ _ _ _ => mC.ok _ _ _ _ _,
    fun _ k _ _ t kt _ _ _ => ceq S oι o mC _ _ kt (K.refl t) (el_rel _ (el_mono _ dz t (K.trans kt k)))⟩

include o mC in
/-- The sum of the motive over the W-type is a code of the universe. -/
theorem piOs : Ok (.sigma (fun q h z => el (.w D a b E) q h z) (.w D a b E) (piC X C S oι)) :=
  ⟨o, fun _ _ _ => Iff.rfl, fun q h z dz => piC_ok S oι o mC q h z dz, fun s hs z dz t kt z' dz' r =>
    pi_congr S (piC_ok S oι o mC s hs z dz) (piC_ok S oι o mC t (K.trans kt hs) z' dz')
      (Loc.unit fun u ku =>
        ⟨fun H => WIS_resp oι o (el_mono _ dz u (K.trans ku kt)) (el_mono _ dz' u ku)
            (rel_mono _ _ t _ _ _ _ r u ku)
            (widx_rel_res X S oι dz dz' (K.trans ku kt) ku (rel_mono _ _ t _ _ _ _ r u ku)) H,
          fun H => WIS_resp oι o (el_mono _ dz' u ku) (el_mono _ dz u (K.trans ku kt))
            (rel_symm _ _ (rel_mono _ _ t _ _ _ _ r u ku))
            (rel_symm _ _ (widx_rel_res X S oι dz dz' (K.trans ku kt) ku (rel_mono _ _ t _ _ _ _ r u ku))) H⟩)
      (fun s' k' _ _ _ _ _ => ceq S oι o mC _ _ (K.refl s') (K.refl s') (rel_mono _ _ t _ _ _ _ r s' k'))⟩

/-! ### The value of an element of the motive over the W-type at an index -/

section Ev

variable {q : K.P} {h : K.le q p}

/-- The value at an index `j` of an element `f` of the motive over the W-type at an element `z` that is
well-indexed at `j`: the cast, from the index of `z` to `j`, of the value of `f` at the stage itself. -/
def pev (z : Sec.{v, u} (Tr L D M E) q h) (dz : el (.w D a b E) q h z)
    (f : Sec.{v, u} (PiN X NC S oι q h z dz) q (K.refl q)) (hf : el (piC X C S oι q h z dz) q (K.refl q) f)
    (j : Sec.{v, u} LI q h) (H : WIS X z j) : Sec.{v, u} (NC q h z j ⟨dz, H⟩) q (K.refl q) :=
  coe S (mC.ok q h z (widx X S oι z dz) ⟨dz, widx_WIS X S oι o dz H⟩) (mC.ok q h z j ⟨dz, H⟩)
    (ceq S oι o mC _ _ (K.refl q) (K.refl q) (el_rel _ dz))
    (f q (K.refl q) (fun _ _ => PUnit.unit) (widx_WIS X S oι o dz H)) ((hf q (K.refl q)).1 _ _)

/-- The value at an index is an element of the motive at that index. -/
theorem pev_el (z : Sec.{v, u} (Tr L D M E) q h) (dz : el (.w D a b E) q h z)
    (f : Sec.{v, u} (PiN X NC S oι q h z dz) q (K.refl q)) (hf : el (piC X C S oι q h z dz) q (K.refl q) f)
    (j : Sec.{v, u} LI q h) (H : WIS X z j) :
    el (C q h z j ⟨dz, H⟩) q (K.refl q) (pev S oι o mC z dz f hf j H) :=
  coe_el S _ _ _ _

/-- The value of `f` at the stage itself is related to its value at an index. -/
theorem pev_app (z : Sec.{v, u} (Tr L D M E) q h) (dz : el (.w D a b E) q h z)
    (f : Sec.{v, u} (PiN X NC S oι q h z dz) q (K.refl q)) (hf : el (piC X C S oι q h z dz) q (K.refl q) f)
    (j : Sec.{v, u} LI q h) (H : WIS X z j) :
    rel (C q h z (widx X S oι z dz) ⟨dz, widx_WIS X S oι o dz H⟩) (C q h z j ⟨dz, H⟩) q (K.refl q) (K.refl q)
      (f q (K.refl q) (fun _ _ => PUnit.unit) (widx_WIS X S oι o dz H)) (pev S oι o mC z dz f hf j H) :=
  coe_rel S _ _ _ _

end Ev

/-- The values at two indices of two related elements of the motive over the W-type, at two elements at two stages
whose restrictions to a common later stage are related, are related there, between the codes of the motive at the
two elements and the two indices. -/
theorem pev_rel {u : K.P} {hu : K.le u p} {z : Sec.{v, u} (Tr L D M E) u hu} (dz : el (.w D a b E) u hu z)
    (f : Sec.{v, u} (PiN X NC S oι u hu z dz) u (K.refl u)) (hf : el (piC X C S oι u hu z dz) u (K.refl u) f)
    (j : Sec.{v, u} LI u hu) (H : WIS X z j) {u' : K.P} {hu' : K.le u' p} {z' : Sec.{v, u} (Tr L D M E) u' hu'}
    (dz' : el (.w D a b E) u' hu' z') (f' : Sec.{v, u} (PiN X NC S oι u' hu' z' dz') u' (K.refl u'))
    (hf' : el (piC X C S oι u' hu' z' dz') u' (K.refl u') f') (j' : Sec.{v, u} LI u' hu') (H' : WIS X z' j')
    {w : K.P} (kw : K.le w u) (kw' : K.le w u')
    (Rz : rel (.w D a b E) (.w D a b E) w (K.trans kw hu) (K.trans kw' hu') (rs z kw) (rs z' kw'))
    (Rf : rel (piC X C S oι u hu z dz) (piC X C S oι u' hu' z' dz') w kw kw' (rs f kw) (rs f' kw')) :
    rel (C u hu z j ⟨dz, H⟩) (C u' hu' z' j' ⟨dz', H'⟩) w kw kw' (rs (pev S oι o mC z dz f hf j H) kw)
      (rs (pev S oι o mC z' dz' f' hf' j' H') kw') := by
  have Hi := widx_WIS X S oι o dz H
  have Hi' := widx_WIS X S oι o dz' H'
  have e := el_rel (.w D a b E) (el_mono _ dz w kw)
  have e' := el_rel (.w D a b E) (el_mono _ dz' w kw')
  have A₁ := rel_symm _ _ (rel_mono _ _ u (K.refl u) (K.refl u) _ _ (pev_app S oι o mC z dz f hf j H) w kw)
  have A₂ := rel_mono _ _ u' (K.refl u') (K.refl u') _ _ (pev_app S oι o mC z' dz' f' hf' j' H') w kw'
  have B := (hf u (K.refl u)).2 w kw (fun _ _ => PUnit.unit) (fun _ _ => PUnit.unit) Hi (WIS_mono Hi w kw)
    (Loc.unit fun s k => ⟨WIS_mono Hi s (K.trans k kw), WIS_mono Hi s (K.trans k kw)⟩)
  have B' := (hf' u' (K.refl u')).2 w kw' (fun _ _ => PUnit.unit) (fun _ _ => PUnit.unit) Hi' (WIS_mono Hi' w kw')
    (Loc.unit fun s k => ⟨WIS_mono Hi' s (K.trans k kw'), WIS_mono Hi' s (K.trans k kw')⟩)
  have Mm := pi_rel_app (piC_ok S oι o mC u hu z dz) (piC_ok S oι o mC u' hu' z' dz')
    (coh2 (piOs S oι o mC).2.1 (piOs S oι o mC).2.2.2 u hu z dz u' hu' z' dz' w kw kw' Rz)
    (el_mono _ hf w kw) (el_mono _ hf' w kw') Rf (fun _ _ => PUnit.unit) (WIS_mono Hi w kw)
    (fun _ _ => PUnit.unit) (WIS_mono Hi' w kw')
    (Loc.unit fun s k => ⟨WIS_mono Hi s (K.trans k kw), WIS_mono Hi' s (K.trans k kw')⟩)
  exact ctrans S oι o mC A₁
    (ctrans S oι o mC B (ctrans S oι o mC Mm (ctrans S oι o mC (rel_symm _ _ B') A₂ e' e') Rz e') e Rz) e Rz

/-! ## Algebras -/

section Alg

variable (X) in
/-- The sections of subtrees of a node on elements are well-indexed at the input indices of their positions. -/
def WInp {s : K.P} {hs : K.le s p} (x : Sec.{v, u} L s hs) (hx : el a s hs x) (F : WFam o x hx) : Prop :=
  ∀ s' (k : K.le s' s) u (ku : K.le u s') y e,
    WIS X (F s' k u ku y e) (X.inp s' (K.trans k hs) (rs x k) (wdom o hx s' k) u ku y e)

variable {o} in
/-- Sections of subtrees that are well-indexed at the input indices restrict to a later stage. -/
theorem WInp.res {s : K.P} {hs : K.le s p} {x : Sec.{v, u} L s hs} {hx : el a s hs x} {F : WFam o x hx}
    (HF : WInp X o x hx F) {t : K.P} (kt : K.le t s) :
    WInp X o (rs x kt) (el_mono a hx t kt) (fun s' k => F s' (K.trans k kt)) :=
  fun s' k => HF s' (K.trans k kt)

include oι in
/-- A node on elements whose sections of subtrees are well-indexed at the input indices is in the domain of the
motive, at the output index of its shape. -/
theorem IWD.node {s : K.P} {hs : K.le s p} (x : Sec.{v, u} L s hs) (hx : el a s hs x) (F : WFam o x hx)
    (Cc : WCoh o x hx F) (HF : WInp X o x hx F) :
    IWD X s hs (wsup o x hx F) (X.out s hs x (wdom o hx s (K.refl s))) :=
  ⟨wsup_el o x hx F Cc.1 Cc.2, WIS_wsup oι o x hx F (el_rel ι (X.out_el _ _ _ _)) HF⟩

variable (X NC) in
/-- The families of induction hypotheses of a node of the indexed W-type: for every position of a restriction of
the shape, a raw element, at the stage of the position, of the motive at the section of subtrees and the input
index of the position. -/
abbrev IWHyp {s : K.P} {hs : K.le s p} (x : Sec.{v, u} L s hs) (hx : el a s hs x) (F : WFam o x hx)
    (Cc : WCoh o x hx F) (HF : WInp X o x hx F) : Type (max v u) :=
  ∀ s' (k : K.le s' s) u (ku : K.le u s') (y : Sec.{v, u} (M s' (K.trans k hs) (rs x k) (wdom o hx s' k)) u ku)
    (e : E s' (K.trans k hs) (rs x k) (wdom o hx s' k) u ku y),
    Sec.{v, u} (NC u (K.trans ku (K.trans k hs)) (F s' k u ku y e)
      (X.inp s' (K.trans k hs) (rs x k) (wdom o hx s' k) u ku y e) ⟨Cc.1 s' k u ku y e, HF s' k u ku y e⟩) u
      (K.refl u)

variable (X C) in
/-- A family of induction hypotheses of a node of the indexed W-type is good: the hypotheses are elements of the
motive at the sections of subtrees and the input indices, and the hypotheses at two related positions are
related. -/
def IWGood {s : K.P} {hs : K.le s p} (x : Sec.{v, u} L s hs) (hx : el a s hs x) (F : WFam o x hx)
    (Cc : WCoh o x hx F) (HF : WInp X o x hx F) (ψ : IWHyp X NC o x hx F Cc HF) : Prop :=
  (∀ s' k u ku y e, el (C u (K.trans ku (K.trans k hs)) (F s' k u ku y e)
    (X.inp s' (K.trans k hs) (rs x k) (wdom o hx s' k) u ku y e) ⟨Cc.1 s' k u ku y e, HF s' k u ku y e⟩) u
    (K.refl u) (ψ s' k u ku y e)) ∧
  ∀ s₁ (k₁ : K.le s₁ s) u (ku : K.le u s₁) y e s₂ (k₂ : K.le s₂ s) u' (ku' : K.le u' s₂) y' e' w
      (kw : K.le w u) (kw' : K.le w u'),
    rel (b s₁ (K.trans k₁ hs) (rs x k₁) (wdom o hx s₁ k₁)) (b s₂ (K.trans k₂ hs) (rs x k₂) (wdom o hx s₂ k₂))
      w (K.trans kw ku) (K.trans kw' ku') (rs y kw) (rs y' kw') →
    rel (C u (K.trans ku (K.trans k₁ hs)) (F s₁ k₁ u ku y e)
        (X.inp s₁ (K.trans k₁ hs) (rs x k₁) (wdom o hx s₁ k₁) u ku y e) ⟨Cc.1 s₁ k₁ u ku y e, HF s₁ k₁ u ku y e⟩)
      (C u' (K.trans ku' (K.trans k₂ hs)) (F s₂ k₂ u' ku' y' e')
        (X.inp s₂ (K.trans k₂ hs) (rs x k₂) (wdom o hx s₂ k₂) u' ku' y' e')
        ⟨Cc.1 s₂ k₂ u' ku' y' e', HF s₂ k₂ u' ku' y' e'⟩) w kw kw'
      (rs (ψ s₁ k₁ u ku y e) kw) (rs (ψ s₂ k₂ u' ku' y' e') kw')

variable {o} in
/-- A good family of induction hypotheses restricts to a later stage. -/
theorem IWGood.res {s : K.P} {hs : K.le s p} {x : Sec.{v, u} L s hs} {hx : el a s hs x} {F : WFam o x hx}
    {Cc : WCoh o x hx F} {HF : WInp X o x hx F} {ψ : IWHyp X NC o x hx F Cc HF}
    (g : IWGood X C o x hx F Cc HF ψ) {t : K.P} (kt : K.le t s) :
    IWGood X C o (rs x kt) (el_mono a hx t kt) (fun s' k => F s' (K.trans k kt)) (Cc.res kt) (HF.res kt)
      (fun s' k => ψ s' (K.trans k kt)) :=
  ⟨fun s' k => g.1 s' (K.trans k kt), fun s₁ k₁ u₁ ku₁ y₁ e₁ s₂ k₂ =>
    g.2 s₁ (K.trans k₁ kt) u₁ ku₁ y₁ e₁ s₂ (K.trans k₂ kt)⟩

variable (X C) in
/-- An algebra for the indexed W-type in the motive `C`. The step takes a node on elements whose sections of
subtrees are well-indexed at the input indices of their positions and a good family of induction hypotheses; its
value is a raw element of the motive at the node and the output index of its shape. -/
structure IWAlg where
  /-- The step at a good family of induction hypotheses. -/
  step : ∀ s (hs : K.le s p) (x : Sec.{v, u} L s hs) (hx : el a s hs x) (F : WFam o x hx) (Cc : WCoh o x hx F)
    (HF : WInp X o x hx F) (ψ : IWHyp X NC o x hx F Cc HF), IWGood X C o x hx F Cc HF ψ →
    Sec.{v, u} (NC s hs (wsup o x hx F) (X.out s hs x (wdom o hx s (K.refl s))) (IWD.node oι o x hx F Cc HF)) s
      (K.refl s)
  /-- The step is an element of the motive at the node and the output index of its shape. -/
  step_el : ∀ s hs x hx F Cc HF ψ (g : IWGood X C o x hx F Cc HF ψ),
    el (C s hs (wsup o x hx F) (X.out s hs x (wdom o hx s (K.refl s))) (IWD.node oι o x hx F Cc HF)) s (K.refl s)
      (step s hs x hx F Cc HF ψ g)
  /-- The steps at two nodes are related, between the codes of the motive at the two nodes and the output indices
  of their shapes, when the shapes are related and, at related positions, the sections of subtrees are related and
  the induction hypotheses are related. -/
  step_rel : ∀ s hs x hx F Cc HF ψ x' hx' F' Cc' HF' ψ' (g : IWGood X C o x hx F Cc HF ψ)
      (g' : IWGood X C o x' hx' F' Cc' HF' ψ'),
    rel a a s hs hs x x' →
    (∀ s₁ (k₁ : K.le s₁ s) u (ku : K.le u s₁) y e s₂ (k₂ : K.le s₂ s) u' (ku' : K.le u' s₂) y' e' w
        (kw : K.le w u) (kw' : K.le w u'),
      rel (b s₁ (K.trans k₁ hs) (rs x k₁) (wdom o hx s₁ k₁)) (b s₂ (K.trans k₂ hs) (rs x' k₂) (wdom o hx' s₂ k₂))
        w (K.trans kw ku) (K.trans kw' ku') (rs y kw) (rs y' kw') →
      rel (.w D a b E) (.w D a b E) w (K.trans kw (K.trans ku (K.trans k₁ hs)))
        (K.trans kw' (K.trans ku' (K.trans k₂ hs))) (rs (F s₁ k₁ u ku y e) kw) (rs (F' s₂ k₂ u' ku' y' e') kw') ∧
      rel (C u (K.trans ku (K.trans k₁ hs)) (F s₁ k₁ u ku y e)
          (X.inp s₁ (K.trans k₁ hs) (rs x k₁) (wdom o hx s₁ k₁) u ku y e)
          ⟨Cc.1 s₁ k₁ u ku y e, HF s₁ k₁ u ku y e⟩)
        (C u' (K.trans ku' (K.trans k₂ hs)) (F' s₂ k₂ u' ku' y' e')
          (X.inp s₂ (K.trans k₂ hs) (rs x' k₂) (wdom o hx' s₂ k₂) u' ku' y' e')
          ⟨Cc'.1 s₂ k₂ u' ku' y' e', HF' s₂ k₂ u' ku' y' e'⟩) w kw kw'
        (rs (ψ s₁ k₁ u ku y e) kw) (rs (ψ' s₂ k₂ u' ku' y' e') kw')) →
    rel (C s hs (wsup o x hx F) (X.out s hs x (wdom o hx s (K.refl s))) (IWD.node oι o x hx F Cc HF))
      (C s hs (wsup o x' hx' F') (X.out s hs x' (wdom o hx' s (K.refl s))) (IWD.node oι o x' hx' F' Cc' HF'))
      s (K.refl s) (K.refl s) (step s hs x hx F Cc HF ψ g) (step s hs x' hx' F' Cc' HF' ψ' g')
  /-- The restriction of the step is related to the step at the restrictions, between the codes of the motive at
  the node and at its restriction, at the output indices of the shape and of its restriction. -/
  step_res : ∀ s hs x hx F Cc HF ψ (g : IWGood X C o x hx F Cc HF ψ) t (kt : K.le t s),
    rel (C s hs (wsup o x hx F) (X.out s hs x (wdom o hx s (K.refl s))) (IWD.node oι o x hx F Cc HF))
      (C t (K.trans kt hs) (wsup o (rs x kt) (el_mono a hx t kt) (fun s' k => F s' (K.trans k kt)))
        (X.out t (K.trans kt hs) (rs x kt) (wdom o (el_mono a hx t kt) t (K.refl t)))
        (IWD.node oι o (rs x kt) (el_mono a hx t kt) (fun s' k => F s' (K.trans k kt)) (Cc.res kt) (HF.res kt)))
      t kt (K.refl t) (rs (step s hs x hx F Cc HF ψ g) kt)
      (step t (K.trans kt hs) (rs x kt) (el_mono a hx t kt) (fun s' k => F s' (K.trans k kt)) (Cc.res kt)
        (HF.res kt) (fun s' k => ψ s' (K.trans k kt)) (g.res kt))

end Alg

/-! ## The step of the eliminator of the W-type -/

section Step

variable (A : IWAlg X C oι o)

include oι in
/-- The sections of subtrees of a well-indexed node on elements are well-indexed at the input indices. -/
theorem ninp {s : K.P} {hs : K.le s p} (x : Sec.{v, u} L s hs) (hx : el a s hs x) (F : WFam o x hx)
    (Cc : WCoh o x hx F) {j : Sec.{v, u} LI s hs} (H : WIS X (wsup o x hx F) j) : WInp X o x hx F :=
  (WIS_wsup_inv oι o x hx F Cc H).2

/-- The induction hypotheses of the indexed W-type from those of the W-type in the motive over the W-type: their
values at the input indices of the positions. -/
def nhyp {s : K.P} {hs : K.le s p} (x : Sec.{v, u} L s hs) (hx : el a s hs x) (F : WFam o x hx)
    (Cc : WCoh o x hx F) (ψ : WHyp (piOs S oι o mC) x hx F Cc) (g : WDGood (piOs S oι o mC) x hx F Cc ψ)
    (HF : WInp X o x hx F) : IWHyp X NC o x hx F Cc HF :=
  fun s' k u ku y e => pev S oι o mC (F s' k u ku y e) (Cc.1 s' k u ku y e) (ψ s' k u ku y e) (g.1 s' k u ku y e)
    _ (HF s' k u ku y e)

/-- The values at the input indices of a good family of induction hypotheses are a good family. -/
theorem nhyp_good {s : K.P} {hs : K.le s p} (x : Sec.{v, u} L s hs) (hx : el a s hs x) (F : WFam o x hx)
    (Cc : WCoh o x hx F) (ψ : WHyp (piOs S oι o mC) x hx F Cc) (g : WDGood (piOs S oι o mC) x hx F Cc ψ)
    (HF : WInp X o x hx F) : IWGood X C o x hx F Cc HF (nhyp S oι o mC x hx F Cc ψ g HF) :=
  ⟨fun _ _ _ _ _ _ => pev_el S oι o mC _ _ _ _ _ _, fun s₁ k₁ u ku y e s₂ k₂ u' ku' y' e' w kw kw' rr =>
    pev_rel S oι o mC _ _ _ _ _ _ _ _ _ _ kw kw' (Cc.2 s₁ k₁ u ku y e s₂ k₂ u' ku' y' e' w kw kw' rr)
      (g.2 s₁ k₁ u ku y e s₂ k₂ u' ku' y' e' w kw kw' rr)⟩

/-- The value at an index `j` of the step at a node on elements that is well-indexed at `j`: the cast, from the
output index of the shape to `j`, of the step of the algebra at the values of the induction hypotheses at the
input indices. -/
def nval {s : K.P} {hs : K.le s p} (x : Sec.{v, u} L s hs) (hx : el a s hs x) (F : WFam o x hx)
    (Cc : WCoh o x hx F) (ψ : WHyp (piOs S oι o mC) x hx F Cc) (g : WDGood (piOs S oι o mC) x hx F Cc ψ)
    (j : Sec.{v, u} LI s hs) (H : WIS X (wsup o x hx F) j) :
    Sec.{v, u} (NC s hs (wsup o x hx F) j ⟨wsup_el o x hx F Cc.1 Cc.2, H⟩) s (K.refl s) :=
  coe S (mC.ok _ _ _ _ (IWD.node oι o x hx F Cc (ninp oι o x hx F Cc H)))
    (mC.ok _ _ _ _ ⟨wsup_el o x hx F Cc.1 Cc.2, H⟩)
    (ceq S oι o mC _ _ (K.refl s) (K.refl s) (el_rel _ (wsup_el o x hx F Cc.1 Cc.2)))
    (A.step s hs x hx F Cc (ninp oι o x hx F Cc H) (nhyp S oι o mC x hx F Cc ψ g (ninp oι o x hx F Cc H))
      (nhyp_good S oι o mC x hx F Cc ψ g (ninp oι o x hx F Cc H)))
    (A.step_el s hs x hx F Cc (ninp oι o x hx F Cc H) (nhyp S oι o mC x hx F Cc ψ g (ninp oι o x hx F Cc H))
      (nhyp_good S oι o mC x hx F Cc ψ g (ninp oι o x hx F Cc H)))

/-- The value of the step at an index is an element of the motive at the node and the index. -/
theorem nval_el {s : K.P} {hs : K.le s p} (x : Sec.{v, u} L s hs) (hx : el a s hs x) (F : WFam o x hx)
    (Cc : WCoh o x hx F) (ψ : WHyp (piOs S oι o mC) x hx F Cc) (g : WDGood (piOs S oι o mC) x hx F Cc ψ)
    (j : Sec.{v, u} LI s hs) (H : WIS X (wsup o x hx F) j) :
    el (C s hs (wsup o x hx F) j ⟨wsup_el o x hx F Cc.1 Cc.2, H⟩) s (K.refl s)
      (nval S oι o mC A x hx F Cc ψ g j H) :=
  coe_el S _ _ _ _

/-- The step of the algebra at the values of the induction hypotheses at the input indices is related to the value
of the step at an index. -/
theorem nval_step {s : K.P} {hs : K.le s p} (x : Sec.{v, u} L s hs) (hx : el a s hs x) (F : WFam o x hx)
    (Cc : WCoh o x hx F) (ψ : WHyp (piOs S oι o mC) x hx F Cc) (g : WDGood (piOs S oι o mC) x hx F Cc ψ)
    (j : Sec.{v, u} LI s hs) (H : WIS X (wsup o x hx F) j) :
    rel (C s hs (wsup o x hx F) (X.out s hs x (wdom o hx s (K.refl s)))
        (IWD.node oι o x hx F Cc (ninp oι o x hx F Cc H)))
      (C s hs (wsup o x hx F) j ⟨wsup_el o x hx F Cc.1 Cc.2, H⟩) s (K.refl s) (K.refl s)
      (A.step s hs x hx F Cc (ninp oι o x hx F Cc H) (nhyp S oι o mC x hx F Cc ψ g (ninp oι o x hx F Cc H))
        (nhyp_good S oι o mC x hx F Cc ψ g (ninp oι o x hx F Cc H)))
      (nval S oι o mC A x hx F Cc ψ g j H) :=
  coe_rel S _ _ _ _

/-- The values of the steps at two nodes are related, between the codes of the motive at the two nodes and the two
indices, when the shapes are related and, at related positions, the sections of subtrees are related and the
induction hypotheses are related. -/
theorem nval_rel {s : K.P} {hs : K.le s p} (x : Sec.{v, u} L s hs) (hx : el a s hs x) (F : WFam o x hx)
    (Cc : WCoh o x hx F) (ψ : WHyp (piOs S oι o mC) x hx F Cc) (g : WDGood (piOs S oι o mC) x hx F Cc ψ)
    (j : Sec.{v, u} LI s hs) (H : WIS X (wsup o x hx F) j) (x' : Sec.{v, u} L s hs) (hx' : el a s hs x')
    (F' : WFam o x' hx') (Cc' : WCoh o x' hx' F') (ψ' : WHyp (piOs S oι o mC) x' hx' F' Cc')
    (g' : WDGood (piOs S oι o mC) x' hx' F' Cc' ψ') (j' : Sec.{v, u} LI s hs) (H' : WIS X (wsup o x' hx' F') j')
    (r : rel a a s hs hs x x')
    (hc : ∀ s₁ (k₁ : K.le s₁ s) u (ku : K.le u s₁) y e s₂ (k₂ : K.le s₂ s) u' (ku' : K.le u' s₂) y' e' w
        (kw : K.le w u) (kw' : K.le w u'),
      rel (b s₁ (K.trans k₁ hs) (rs x k₁) (wdom o hx s₁ k₁)) (b s₂ (K.trans k₂ hs) (rs x' k₂) (wdom o hx' s₂ k₂))
        w (K.trans kw ku) (K.trans kw' ku') (rs y kw) (rs y' kw') →
      rel (.w D a b E) (.w D a b E) w (K.trans kw (K.trans ku (K.trans k₁ hs)))
        (K.trans kw' (K.trans ku' (K.trans k₂ hs))) (rs (F s₁ k₁ u ku y e) kw) (rs (F' s₂ k₂ u' ku' y' e') kw') ∧
      rel (piC X C S oι u (K.trans ku (K.trans k₁ hs)) (F s₁ k₁ u ku y e) (Cc.1 s₁ k₁ u ku y e))
        (piC X C S oι u' (K.trans ku' (K.trans k₂ hs)) (F' s₂ k₂ u' ku' y' e') (Cc'.1 s₂ k₂ u' ku' y' e')) w kw kw'
        (rs (ψ s₁ k₁ u ku y e) kw) (rs (ψ' s₂ k₂ u' ku' y' e') kw')) :
    rel (C s hs (wsup o x hx F) j ⟨wsup_el o x hx F Cc.1 Cc.2, H⟩)
      (C s hs (wsup o x' hx' F') j' ⟨wsup_el o x' hx' F' Cc'.1 Cc'.2, H'⟩) s (K.refl s) (K.refl s)
      (nval S oι o mC A x hx F Cc ψ g j H) (nval S oι o mC A x' hx' F' Cc' ψ' g' j' H') := by
  have T := A.step_rel s hs x hx F Cc (ninp oι o x hx F Cc H) (nhyp S oι o mC x hx F Cc ψ g (ninp oι o x hx F Cc H))
    x' hx' F' Cc' (ninp oι o x' hx' F' Cc' H') (nhyp S oι o mC x' hx' F' Cc' ψ' g' (ninp oι o x' hx' F' Cc' H'))
    (nhyp_good S oι o mC x hx F Cc ψ g _) (nhyp_good S oι o mC x' hx' F' Cc' ψ' g' _) r
    (fun s₁ k₁ u ku y e s₂ k₂ u' ku' y' e' w kw kw' rr =>
      ⟨(hc s₁ k₁ u ku y e s₂ k₂ u' ku' y' e' w kw kw' rr).1,
        pev_rel S oι o mC _ _ _ _ _ _ _ _ _ _ kw kw' (hc s₁ k₁ u ku y e s₂ k₂ u' ku' y' e' w kw kw' rr).1
          (hc s₁ k₁ u ku y e s₂ k₂ u' ku' y' e' w kw kw' rr).2⟩)
  have W : rel (.w D a b E) (.w D a b E) s hs hs (wsup o x hx F) (wsup o x' hx' F') :=
    wsup_rel o x hx F x' hx' F' Cc.1 Cc'.1 r
      (fun s₁ k₁ u ku y e s₂ k₂ u' ku' y' e' w kw kw' rr => (hc s₁ k₁ u ku y e s₂ k₂ u' ku' y' e' w kw kw' rr).1)
  exact ctrans S oι o mC (rel_symm _ _ (nval_step S oι o mC A x hx F Cc ψ g j H))
    (ctrans S oι o mC T (nval_step S oι o mC A x' hx' F' Cc' ψ' g' j' H') W
      (el_rel _ (wsup_el o x' hx' F' Cc'.1 Cc'.2)))
    (el_rel _ (wsup_el o x hx F Cc.1 Cc.2)) W

/-- The restriction of the value of the step at a node is related to the value of the step at the restriction of
the node, at every index at which the restriction is well-indexed. -/
theorem nval_res {s : K.P} {hs : K.le s p} (x : Sec.{v, u} L s hs) (hx : el a s hs x) (F : WFam o x hx)
    (Cc : WCoh o x hx F) (ψ : WHyp (piOs S oι o mC) x hx F Cc) (g : WDGood (piOs S oι o mC) x hx F Cc ψ)
    (j : Sec.{v, u} LI s hs) (H : WIS X (wsup o x hx F) j) {t : K.P} (kt : K.le t s)
    (j' : Sec.{v, u} LI t (K.trans kt hs))
    (H' : WIS X (wsup o (rs x kt) (el_mono a hx t kt) (fun s' k => F s' (K.trans k kt))) j') :
    rel (C s hs (wsup o x hx F) j ⟨wsup_el o x hx F Cc.1 Cc.2, H⟩)
      (C t (K.trans kt hs) (wsup o (rs x kt) (el_mono a hx t kt) (fun s' k => F s' (K.trans k kt))) j'
        ⟨wsup_el o (rs x kt) (el_mono a hx t kt) (fun s' k => F s' (K.trans k kt)) (Cc.res kt).1 (Cc.res kt).2, H'⟩)
      t kt (K.refl t) (rs (nval S oι o mC A x hx F Cc ψ g j H) kt)
      (nval S oι o mC A (rs x kt) (el_mono a hx t kt) (fun s' k => F s' (K.trans k kt)) (Cc.res kt)
        (fun s' k => ψ s' (K.trans k kt)) (g.res kt) j' H') := by
  have e := el_rel (.w D a b E) (el_mono _ (wsup_el o x hx F Cc.1 Cc.2) t kt)
  have T := A.step_res s hs x hx F Cc (ninp oι o x hx F Cc H)
    (nhyp S oι o mC x hx F Cc ψ g (ninp oι o x hx F Cc H)) (nhyp_good S oι o mC x hx F Cc ψ g _) t kt
  exact ctrans S oι o mC
    (rel_symm _ _ (rel_mono _ _ s (K.refl s) (K.refl s) _ _ (nval_step S oι o mC A x hx F Cc ψ g j H) t kt))
    (ctrans S oι o mC T
      (nval_step S oι o mC A (rs x kt) (el_mono a hx t kt) (fun s' k => F s' (K.trans k kt)) (Cc.res kt)
        (fun s' k => ψ s' (K.trans k kt)) (g.res kt) j' H') e e) e e

/-- The values of the step at a node at two indices are related. -/
theorem nval_idx {s : K.P} {hs : K.le s p} (x : Sec.{v, u} L s hs) (hx : el a s hs x) (F : WFam o x hx)
    (Cc : WCoh o x hx F) (ψ : WHyp (piOs S oι o mC) x hx F Cc) (g : WDGood (piOs S oι o mC) x hx F Cc ψ)
    (j : Sec.{v, u} LI s hs) (H : WIS X (wsup o x hx F) j) (j' : Sec.{v, u} LI s hs)
    (H' : WIS X (wsup o x hx F) j') :
    rel (C s hs (wsup o x hx F) j ⟨wsup_el o x hx F Cc.1 Cc.2, H⟩)
      (C s hs (wsup o x hx F) j' ⟨wsup_el o x hx F Cc.1 Cc.2, H'⟩) s (K.refl s) (K.refl s)
      (nval S oι o mC A x hx F Cc ψ g j H) (nval S oι o mC A x hx F Cc ψ g j' H') :=
  ctrans S oι o mC (rel_symm _ _ (nval_step S oι o mC A x hx F Cc ψ g j H))
    (nval_step S oι o mC A x hx F Cc ψ g j' H') (el_rel _ (wsup_el o x hx F Cc.1 Cc.2))
    (el_rel _ (wsup_el o x hx F Cc.1 Cc.2))

/-- The step of the eliminator of the W-type in the motive over the W-type: at a later stage and a proof that the
restriction of the node is well-indexed at the restriction of its index, the value of the step at the restriction
of the node. -/
def istep {s : K.P} {hs : K.le s p} (x : Sec.{v, u} L s hs) (hx : el a s hs x) (F : WFam o x hx)
    (Cc : WCoh o x hx F) (ψ : WHyp (piOs S oι o mC) x hx F Cc) (g : WDGood (piOs S oι o mC) x hx F Cc ψ) :
    Sec.{v, u} (PiN X NC S oι s hs (wsup o x hx F) (wsup_el o x hx F Cc.1 Cc.2)) s (K.refl s) :=
  fun t kt _ H => nval S oι o mC A (rs x kt) (el_mono a hx t kt) (fun s' k => F s' (K.trans k kt)) (Cc.res kt)
    (fun s' k => ψ s' (K.trans k kt)) (g.res kt) _ H

/-- The step is an element of the motive over the W-type at the node. -/
theorem istep_el {s : K.P} {hs : K.le s p} (x : Sec.{v, u} L s hs) (hx : el a s hs x) (F : WFam o x hx)
    (Cc : WCoh o x hx F) (ψ : WHyp (piOs S oι o mC) x hx F Cc) (g : WDGood (piOs S oι o mC) x hx F Cc ψ) :
    el (piC X C S oι s hs (wsup o x hx F) (wsup_el o x hx F Cc.1 Cc.2)) s (K.refl s)
      (istep S oι o mC A x hx F Cc ψ g) :=
  fun t kt => ⟨fun _ H => nval_el S oι o mC A (rs x kt) (el_mono a hx t kt) (fun s' k => F s' (K.trans k kt))
      (Cc.res kt) (fun s' k => ψ s' (K.trans k kt)) (g.res kt) _ H, fun _ kt' _ _ H H' _ =>
    nval_res S oι o mC A (rs x kt) (el_mono a hx t kt) (fun s' k => F s' (K.trans k kt)) (Cc.res kt)
      (fun s' k => ψ s' (K.trans k kt)) (g.res kt) _ H kt' _ H'⟩

/-- The step respects the relations. -/
theorem istep_rel {s : K.P} {hs : K.le s p} (x : Sec.{v, u} L s hs) (hx : el a s hs x) (F : WFam o x hx)
    (Cc : WCoh o x hx F) (ψ : WHyp (piOs S oι o mC) x hx F Cc) (g : WDGood (piOs S oι o mC) x hx F Cc ψ)
    (x' : Sec.{v, u} L s hs) (hx' : el a s hs x') (F' : WFam o x' hx') (Cc' : WCoh o x' hx' F')
    (ψ' : WHyp (piOs S oι o mC) x' hx' F' Cc') (g' : WDGood (piOs S oι o mC) x' hx' F' Cc' ψ')
    (r : rel a a s hs hs x x')
    (hc : ∀ s₁ (k₁ : K.le s₁ s) u (ku : K.le u s₁) y e s₂ (k₂ : K.le s₂ s) u' (ku' : K.le u' s₂) y' e' w
        (kw : K.le w u) (kw' : K.le w u'),
      rel (b s₁ (K.trans k₁ hs) (rs x k₁) (wdom o hx s₁ k₁)) (b s₂ (K.trans k₂ hs) (rs x' k₂) (wdom o hx' s₂ k₂))
        w (K.trans kw ku) (K.trans kw' ku') (rs y kw) (rs y' kw') →
      rel (.w D a b E) (.w D a b E) w (K.trans kw (K.trans ku (K.trans k₁ hs)))
        (K.trans kw' (K.trans ku' (K.trans k₂ hs))) (rs (F s₁ k₁ u ku y e) kw) (rs (F' s₂ k₂ u' ku' y' e') kw') ∧
      rel (piC X C S oι u (K.trans ku (K.trans k₁ hs)) (F s₁ k₁ u ku y e) (Cc.1 s₁ k₁ u ku y e))
        (piC X C S oι u' (K.trans ku' (K.trans k₂ hs)) (F' s₂ k₂ u' ku' y' e') (Cc'.1 s₂ k₂ u' ku' y' e')) w kw kw'
        (rs (ψ s₁ k₁ u ku y e) kw) (rs (ψ' s₂ k₂ u' ku' y' e') kw')) :
    rel (piC X C S oι s hs (wsup o x hx F) (wsup_el o x hx F Cc.1 Cc.2))
      (piC X C S oι s hs (wsup o x' hx' F') (wsup_el o x' hx' F' Cc'.1 Cc'.2)) s (K.refl s) (K.refl s)
      (istep S oι o mC A x hx F Cc ψ g) (istep S oι o mC A x' hx' F' Cc' ψ' g') :=
  pi_rel_intro (piC_ok S oι o mC _ _ _ _) (piC_ok S oι o mC _ _ _ _)
    ((piOs S oι o mC).2.2.2 s hs (wsup o x hx F) (wsup_el o x hx F Cc.1 Cc.2) s (K.refl s) (wsup o x' hx' F')
      (wsup_el o x' hx' F' Cc'.1 Cc'.2) (wsup_rel o x hx F x' hx' F' Cc.1 Cc'.1 r
        (fun s₁ k₁ u ku y e s₂ k₂ u' ku' y' e' w kw kw' rr => (hc s₁ k₁ u ku y e s₂ k₂ u' ku' y' e' w kw kw' rr).1)))
    (istep_el S oι o mC A x hx F Cc ψ g) (istep_el S oι o mC A x' hx' F' Cc' ψ' g')
    (fun t kt _ _ H H' _ =>
      nval_rel S oι o mC A (rs x kt) (el_mono a hx t kt) (fun s' k => F s' (K.trans k kt)) (Cc.res kt)
        (fun s' k => ψ s' (K.trans k kt)) (g.res kt) _ H (rs x' kt) (el_mono a hx' t kt)
        (fun s' k => F' s' (K.trans k kt)) (Cc'.res kt) (fun s' k => ψ' s' (K.trans k kt)) (g'.res kt) _ H'
        (rel_mono a a s hs hs x x' r t kt)
        (fun s₁ k₁ u ku y e s₂ k₂ => hc s₁ (K.trans k₁ kt) u ku y e s₂ (K.trans k₂ kt)))

/-- The step commutes with restriction. -/
theorem istep_res {s : K.P} {hs : K.le s p} (x : Sec.{v, u} L s hs) (hx : el a s hs x) (F : WFam o x hx)
    (Cc : WCoh o x hx F) (ψ : WHyp (piOs S oι o mC) x hx F Cc) (g : WDGood (piOs S oι o mC) x hx F Cc ψ)
    (t : K.P) (kt : K.le t s) :
    rel (piC X C S oι s hs (wsup o x hx F) (wsup_el o x hx F Cc.1 Cc.2))
      (piC X C S oι t (K.trans kt hs) (wsup o (rs x kt) (el_mono a hx t kt) (fun s' k => F s' (K.trans k kt)))
        (wsup_el o (rs x kt) (el_mono a hx t kt) (fun s' k => F s' (K.trans k kt)) (Cc.res kt).1 (Cc.res kt).2))
      t kt (K.refl t) (rs (istep S oι o mC A x hx F Cc ψ g) kt)
      (istep S oι o mC A (rs x kt) (el_mono a hx t kt) (fun s' k => F s' (K.trans k kt)) (Cc.res kt)
        (fun s' k => ψ s' (K.trans k kt)) (g.res kt)) :=
  pi_rel_intro (piC_ok S oι o mC _ _ _ _) (piC_ok S oι o mC _ _ _ _)
    ((piOs S oι o mC).2.2.2 s hs (wsup o x hx F) (wsup_el o x hx F Cc.1 Cc.2) t kt _
      (wsup_el o (rs x kt) (el_mono a hx t kt) (fun s' k => F s' (K.trans k kt)) (Cc.res kt).1 (Cc.res kt).2)
      (el_rel _ (el_mono _ (wsup_el o x hx F Cc.1 Cc.2) t kt)))
    (el_mono _ (istep_el S oι o mC A x hx F Cc ψ g) t kt)
    (istep_el S oι o mC A (rs x kt) (el_mono a hx t kt) (fun s' k => F s' (K.trans k kt)) (Cc.res kt)
      (fun s' k => ψ s' (K.trans k kt)) (g.res kt))
    (fun s' k _ _ H H' _ =>
      nval_idx S oι o mC A (rs x (K.trans k kt)) (el_mono a hx s' (K.trans k kt))
        (fun s'' k' => F s'' (K.trans k' (K.trans k kt))) (Cc.res (K.trans k kt))
        (fun s'' k' => ψ s'' (K.trans k' (K.trans k kt))) (g.res (K.trans k kt)) _ H _ H')

/-- The algebra with a partial step for the W-type, in the motive over the W-type, of an algebra for the indexed
W-type. -/
def IWAlg.toW : WDPAlg (piOs S oι o mC) where
  step := fun _ _ x hx F Cc ψ g => istep S oι o mC A x hx F Cc ψ g
  step_el := fun _ _ x hx F Cc ψ g => istep_el S oι o mC A x hx F Cc ψ g
  step_rel := fun _ _ x hx F Cc ψ x' hx' F' Cc' ψ' g g' r hc =>
    istep_rel S oι o mC A x hx F Cc ψ g x' hx' F' Cc' ψ' g' r hc
  step_res := fun _ _ x hx F Cc ψ g t kt => istep_res S oι o mC A x hx F Cc ψ g t kt

end Step

/-! ## The eliminator of the indexed W-type -/

section IElim

variable (A : IWAlg X C oι o)

/-- The dependent eliminator of the indexed W-type, at an element `z` of the W-type and an index `j` at which `z`
is well-indexed: the value at `j` of the eliminator of the W-type in the motive over the W-type. -/
def iwelim {q : K.P} {h : K.le q p} (z : Sec.{v, u} (Tr L D M E) q h) (hz : el (.w D a b E) q h z)
    (j : Sec.{v, u} LI q h) (H : WIS X z j) : Sec.{v, u} (NC q h z j ⟨hz, H⟩) q (K.refl q) :=
  pev S oι o mC z hz (welimP S (piOs S oι o mC) (IWAlg.toW S oι o mC A) z hz)
    (welimP_el S (piOs S oι o mC) (IWAlg.toW S oι o mC A) z hz) j H

/-- The eliminator at an element and an index is an element of the motive at that element and that index. -/
theorem iwelim_el {q : K.P} {h : K.le q p} (z : Sec.{v, u} (Tr L D M E) q h) (hz : el (.w D a b E) q h z)
    (j : Sec.{v, u} LI q h) (H : WIS X z j) :
    el (C q h z j ⟨hz, H⟩) q (K.refl q) (iwelim S oι o mC A z hz j H) :=
  pev_el S oι o mC _ _ _ _ _ _

/-- The eliminator respects the relations, across stages: at two elements at two stages whose restrictions to a
common later stage are related, and two indices at which they are well-indexed, whose restrictions are then
related (`Cd.WIS_unique_res`), the restrictions of its values are related, between the codes of the motive at the
two elements and the two indices. -/
theorem iwelim_rel_res {u : K.P} {hu : K.le u p} {u' : K.P} {hu' : K.le u' p} {z : Sec.{v, u} (Tr L D M E) u hu}
    {z' : Sec.{v, u} (Tr L D M E) u' hu'} (hz : el (.w D a b E) u hu z) (hz' : el (.w D a b E) u' hu' z')
    {j : Sec.{v, u} LI u hu} {j' : Sec.{v, u} LI u' hu'} (H : WIS X z j) (H' : WIS X z' j')
    {w : K.P} (kw : K.le w u) (kw' : K.le w u')
    (R : rel (.w D a b E) (.w D a b E) w (K.trans kw hu) (K.trans kw' hu') (rs z kw) (rs z' kw')) :
    rel (C u hu z j ⟨hz, H⟩) (C u' hu' z' j' ⟨hz', H'⟩) w kw kw' (rs (iwelim S oι o mC A z hz j H) kw)
      (rs (iwelim S oι o mC A z' hz' j' H') kw') :=
  pev_rel S oι o mC _ _ _ _ _ _ _ _ _ _ kw kw' R
    (welimP_rel_res S (piOs S oι o mC) (IWAlg.toW S oι o mC A) hz hz' kw kw' R)

/-- The eliminator respects the relations: its values at two related elements and at two indices at which they are
well-indexed, which are then related (`Cd.WIS_unique`), are related, between the codes of the motive at the two
elements and the two indices. -/
theorem iwelim_rel {q : K.P} {h : K.le q p} {z z' : Sec.{v, u} (Tr L D M E) q h} (hz : el (.w D a b E) q h z)
    (hz' : el (.w D a b E) q h z') {j j' : Sec.{v, u} LI q h} (H : WIS X z j) (H' : WIS X z' j')
    (R : rel (.w D a b E) (.w D a b E) q h h z z') :
    rel (C q h z j ⟨hz, H⟩) (C q h z' j' ⟨hz', H'⟩) q (K.refl q) (K.refl q) (iwelim S oι o mC A z hz j H)
      (iwelim S oι o mC A z' hz' j' H') :=
  iwelim_rel_res S oι o mC A hz hz' H H' (K.refl q) (K.refl q) R

/-- The eliminator commutes with restriction, up to the cast: the restriction of its value at `z` and `j` is
related to its value at the restrictions of `z` and `j`. -/
theorem iwelim_res {q : K.P} {h : K.le q p} {z : Sec.{v, u} (Tr L D M E) q h} (hz : el (.w D a b E) q h z)
    {j : Sec.{v, u} LI q h} (H : WIS X z j) (s : K.P) (k : K.le s q) :
    rel (C q h z j ⟨hz, H⟩) (C s (K.trans k h) (rs z k) (rs j k) ⟨el_mono (.w D a b E) hz s k, WIS_mono H s k⟩) s k
      (K.refl s) (rs (iwelim S oι o mC A z hz j H) k)
      (iwelim S oι o mC A (rs z k) (el_mono (.w D a b E) hz s k) (rs j k) (WIS_mono H s k)) :=
  iwelim_rel_res S oι o mC A hz (el_mono (.w D a b E) hz s k) H (WIS_mono H s k) k (K.refl s)
    (el_rel (.w D a b E) (el_mono (.w D a b E) hz s k))

/-- The eliminators at the sections of subtrees of a node, at the input indices of their positions, are a good
family of induction hypotheses. -/
theorem iwelim_good {q : K.P} {h : K.le q p} (x : Sec.{v, u} L q h) (hx : el a q h x) (F : WFam o x hx)
    (Cc : WCoh o x hx F) (HF : WInp X o x hx F) :
    IWGood X C o x hx F Cc HF (fun s k u ku y e =>
      iwelim S oι o mC A (F s k u ku y e) (Cc.1 s k u ku y e) _ (HF s k u ku y e)) :=
  ⟨fun _ _ _ _ _ _ => iwelim_el S oι o mC A _ _ _ _, fun s₁ k₁ u ku y e s₂ k₂ u' ku' y' e' w kw kw' rr =>
    iwelim_rel_res S oι o mC A (Cc.1 s₁ k₁ u ku y e) (Cc.1 s₂ k₂ u' ku' y' e') (HF s₁ k₁ u ku y e)
      (HF s₂ k₂ u' ku' y' e') kw kw' (Cc.2 s₁ k₁ u ku y e s₂ k₂ u' ku' y' e' w kw kw' rr)⟩

/-- The computation rule: the eliminator at the node with the shape `x` and the sections of subtrees `F`, at an
index `j` at which the node is well-indexed, is related to the step of the algebra at `x`, `F` and the eliminators
at the sections of subtrees and the input indices of their positions. The relation is between the codes of the
motive at the node, at `j` and at the output index of `x`: the eliminator at `j` is the cast of the step. -/
theorem iwelim_sup {q : K.P} {h : K.le q p} (x : Sec.{v, u} L q h) (hx : el a q h x) (F : WFam o x hx)
    (Cc : WCoh o x hx F) (HF : WInp X o x hx F) (j : Sec.{v, u} LI q h) (H : WIS X (wsup o x hx F) j) :
    rel (C q h (wsup o x hx F) j ⟨wsup_el o x hx F Cc.1 Cc.2, H⟩)
      (C q h (wsup o x hx F) (X.out q h x (wdom o hx q (K.refl q))) (IWD.node oι o x hx F Cc HF)) q (K.refl q)
      (K.refl q) (iwelim S oι o mC A (wsup o x hx F) (wsup_el o x hx F Cc.1 Cc.2) j H)
      (A.step q h x hx F Cc HF (fun s k u ku y e =>
        iwelim S oι o mC A (F s k u ku y e) (Cc.1 s k u ku y e) _ (HF s k u ku y e))
        (iwelim_good S oι o mC A x hx F Cc HF)) := by
  have Z := wsup_el o x hx F Cc.1 Cc.2
  have Hi := widx_WIS X S oι o Z H
  have e := el_rel (.w D a b E) Z
  have gW := welimP_good S (piOs S oι o mC) (IWAlg.toW S oι o mC A) x hx F Cc
  have T₁ := rel_symm _ _ (pev_app S oι o mC (wsup o x hx F) Z
    (welimP S (piOs S oι o mC) (IWAlg.toW S oι o mC A) (wsup o x hx F) Z)
    (welimP_el S (piOs S oι o mC) (IWAlg.toW S oι o mC A) (wsup o x hx F) Z) j H)
  have T₂ := pi_rel_app (piC_ok S oι o mC q h (wsup o x hx F) Z) (piC_ok S oι o mC q h (wsup o x hx F) Z)
    (ok_refl _ (piC_ok S oι o mC q h (wsup o x hx F) Z) q (K.refl q))
    (welimP_el S (piOs S oι o mC) (IWAlg.toW S oι o mC A) (wsup o x hx F) Z)
    (istep_el S oι o mC A x hx F Cc _ gW)
    (welimP_sup S (piOs S oι o mC) (IWAlg.toW S oι o mC A) x hx F Cc) (fun _ _ => PUnit.unit) Hi
    (fun _ _ => PUnit.unit) Hi (Loc.unit fun s k => ⟨WIS_mono Hi s k, WIS_mono Hi s k⟩)
  have T₃ := rel_symm _ _ (nval_step S oι o mC A x hx F Cc _ gW _ Hi)
  exact ctrans S oι o mC T₁ (ctrans S oι o mC T₂ T₃ e e) e e

end IElim

end Motive

end Cd

end Sheaf.Glue
