/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.GlueFamily
import Sheaf.Glue.SigmaOps
import Sheaf.Glue.IndexedW

/-!
# Indexed W-types in the sheaf model: the signature and the former

A signature of an indexed W-type of the class of full models (`WSig`) has indices `I`, shapes `A i` over an index,
positions `B i a` and the index `src i a b` of the subtree at a position. The indexed W-type of the universe of
sheaves (`Cd.iwc`, `Sheaf/Glue/IndexedW.lean`) has one code of shapes, with an output index for every shape and an
input index for every position (`Cd.WIdx`). The translation takes the pairs of an index and a shape as the shapes.

* `Cd.WIdx.Along`, `Cd.WIat_resp_het`, `Cd.WIS_resp_het`, `Cd.iwc_congr_het`, `Cd.el_iwc_of_rel`: the heterogeneous
  congruence of the indexed W-type of the universe, for two W-types with two indexings at two stages.
* `WSig.sub`: the restriction of a signature to a later stage, without a cast.
* `WSig.B_eq`, `WSig.src_hrel`: the positions and the indices of the subtrees at two stages, at related arguments.
* `wShape`, `wPos`, `wPosEl`, `wIdx`, `wCd_ok`: the translation of a signature at its stage; `gWU D j`: the code of
  the indexed W-type at a raw index.
* `WSig.Along.idx`, `gWU_along`: two signatures related along an arrow have related indexings and equal codes at
  related indices.
* `gWSec`, `gW`: the section of the codes and the Kripke family required by `WFormer.w`; `gW_along` is the clause
  `WFormer.w_along`. The member of the section at a later stage is the indexed W-type of the restricted signature
  at the cast of the index, so the code at the stage is at the cast of the index along the identity:
  `gW_el_iff`, `gWEl`, `gW_el` pass to the index itself, and `gW_stage_eq` compares the code at a stage with the
  values of the family at the later stages.

The constructor `sup` is in `SheafModel/GlueWSup.lean`, the recursor in `SheafModel/GlueWElim.lean`.
-/

set_option autoImplicit false

universe v u

/-! ## The heterogeneous congruence of the indexed W-type of the universe -/

namespace Sheaf.Glue

open Sheaf

variable {K : BasePreorder.{v}} [Topology K] {Bs : Base.{v, u} K} [Base.Strict Bs]

namespace Cd

section HetIdx

variable {p p' : K.P} {L : ∀ q, K.le q p → Type (max v u)} {L' : ∀ q, K.le q p' → Type (max v u)}
  {D : ∀ q (h : K.le q p), Sec.{v, u} L q h → Prop}
  {M : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h), D q h x → ∀ s, K.le s q → Type (max v u)}
  {E : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h) (d : D q h x) s (k : K.le s q),
    Sec.{v, u} (M q h x d) s k → Prop}
  {D' : ∀ q (h : K.le q p'), Sec.{v, u} L' q h → Prop}
  {M' : ∀ q (h : K.le q p') (x : Sec.{v, u} L' q h), D' q h x → ∀ s, K.le s q → Type (max v u)}
  {E' : ∀ q (h : K.le q p') (x : Sec.{v, u} L' q h) (d : D' q h x) s (k : K.le s q),
    Sec.{v, u} (M' q h x d) s k → Prop}
  {LI : ∀ q, K.le q p → Type (max v u)} {LI' : ∀ q, K.le q p' → Type (max v u)}
  {ι : Cd Bs p LI} {ι' : Cd Bs p' LI'}
  {a : Cd Bs p L} {b : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h) (d : D q h x), Cd Bs q (M q h x d)}
  {a' : Cd Bs p' L'} {b' : ∀ q (h : K.le q p') (x : Sec.{v, u} L' q h) (d : D' q h x), Cd Bs q (M' q h x d)}

/-- Two indexings of two W-types, at two stages, are related below a stage `q₀` under both: at every stage below
`q₀`, related shapes of that stage have related output indices and related positions of that stage, of related
shapes, have related input indices. The relations across stages follow (`Cd.WIdx.Along.out_rel`,
`Cd.WIdx.Along.inp_rel`). -/
structure WIdx.Along (X : WIdx ι a b E) (X' : WIdx ι' a' b' E') (q₀ : K.P) (h₀ : K.le q₀ p) (h₀' : K.le q₀ p') :
    Prop where
  /-- Related shapes have related output indices. -/
  out : ∀ t (k : K.le t q₀) (x : Sec.{v, u} L t (K.trans k h₀)) (x' : Sec.{v, u} L' t (K.trans k h₀'))
    (d : D t (K.trans k h₀) x) (d' : D' t (K.trans k h₀') x'),
    rel a a' t (K.trans k h₀) (K.trans k h₀') x x' →
    rel ι ι' t (K.trans k h₀) (K.trans k h₀') (X.out t (K.trans k h₀) x d) (X'.out t (K.trans k h₀') x' d')
  /-- Related positions of related shapes have related input indices. -/
  inp : ∀ t (k : K.le t q₀) (x : Sec.{v, u} L t (K.trans k h₀)) (x' : Sec.{v, u} L' t (K.trans k h₀'))
    (d : D t (K.trans k h₀) x) (d' : D' t (K.trans k h₀') x')
    (y : Sec.{v, u} (M t (K.trans k h₀) x d) t (K.refl t)) (y' : Sec.{v, u} (M' t (K.trans k h₀') x' d') t (K.refl t))
    (e : E t (K.trans k h₀) x d t (K.refl t) y) (e' : E' t (K.trans k h₀') x' d' t (K.refl t) y'),
    rel a a' t (K.trans k h₀) (K.trans k h₀') x x' →
    rel (b t (K.trans k h₀) x d) (b' t (K.trans k h₀') x' d') t (K.refl t) (K.refl t) y y' →
    rel ι ι' t (K.trans k h₀) (K.trans k h₀') (X.inp t (K.trans k h₀) x d t (K.refl t) y e)
      (X'.inp t (K.trans k h₀') x' d' t (K.refl t) y' e')

/-- The relation of two indexings is symmetric. -/
theorem WIdx.Along.symm {X : WIdx ι a b E} {X' : WIdx ι' a' b' E'} {q₀ : K.P} {h₀ : K.le q₀ p}
    {h₀' : K.le q₀ p'} (R : X.Along X' q₀ h₀ h₀') : X'.Along X q₀ h₀' h₀ :=
  ⟨fun t k x' x d' d r => rel_symm _ _ (R.out t k x x' d d' (rel_symm _ _ r)),
    fun t k x' x d' d y' y e' e r ry =>
      rel_symm _ _ (R.inp t k x x' d d' y y' e e' (rel_symm _ _ r) (rel_symm _ _ ry))⟩

/-- The codes of positions of two W-types at two shapes, at any two stages, are equal below both where the
restrictions of the shapes are related, when they are equal at related shapes of one stage. -/
theorem pos_eq_het (o : Ok (.w D a b E)) (o' : Ok (.w D' a' b' E')) {q₀ : K.P} {h₀ : K.le q₀ p}
    {h₀' : K.le q₀ p'}
    (eb : ∀ s (k : K.le s q₀) x x' d d', rel a a' s (K.trans k h₀) (K.trans k h₀') x x' →
      eq (b s _ x d) (b' s _ x' d') s (K.refl s) (K.refl s))
    (t : K.P) (k : K.le t q₀) (s : K.P) (hs : K.le s p) (x : Sec.{v, u} L s hs) (d : D s hs x) (s' : K.P)
    (hs' : K.le s' p') (x' : Sec.{v, u} L' s' hs') (d' : D' s' hs' x') (kt : K.le t s) (kt' : K.le t s')
    (r : rel a a' t (K.trans kt hs) (K.trans kt' hs') (rs x kt) (rs x' kt')) :
    eq (b s hs x d) (b' s' hs' x' d') t kt kt' :=
  eq_trans _ (b t _ (rs x kt) (dom_mono o.2.1 d kt)) _ (coh_res o.2.1 o.2.2.2.1 s hs x d t kt)
    (eq_trans _ (b' t _ (rs x' kt') (dom_mono o'.2.1 d' kt')) _
      (eb t k (rs x kt) (rs x' kt') (dom_mono o.2.1 d kt) (dom_mono o'.2.1 d' kt') r)
      (eq_symm _ _ (coh_res o'.2.1 o'.2.2.2.1 s' hs' x' d' t kt')))

/-- Related shapes at two stages have related output indices below both. -/
theorem WIdx.Along.out_rel (oι : Ok ι) (oι' : Ok ι') (o : Ok (.w D a b E)) (o' : Ok (.w D' a' b' E'))
    {X : WIdx ι a b E} {X' : WIdx ι' a' b' E'} {q₀ : K.P} {h₀ : K.le q₀ p} {h₀' : K.le q₀ p'}
    (eι : eq ι ι' q₀ h₀ h₀') (R : X.Along X' q₀ h₀ h₀')
    (s : K.P) (hs : K.le s p) (x : Sec.{v, u} L s hs) (d : D s hs x) (s' : K.P) (hs' : K.le s' p')
    (x' : Sec.{v, u} L' s' hs') (d' : D' s' hs' x') (t : K.P) (kt : K.le t s) (kt' : K.le t s') (k : K.le t q₀)
    (r : rel a a' t (K.trans kt hs) (K.trans kt' hs') (rs x kt) (rs x' kt')) :
    rel ι ι' t (K.trans kt hs) (K.trans kt' hs') (rs (X.out s hs x d) kt) (rs (X'.out s' hs' x' d') kt') := by
  have eιt : eq ι ι' t (K.trans kt hs) (K.trans kt' hs') := eq_mono ι ι' q₀ h₀ h₀' eι t k
  have r1 : rel ι ι t (K.trans kt hs) (K.trans kt hs) (rs (X.out s hs x d) kt)
      (X.out t (K.trans kt hs) (rs x kt) (dom_mono o.2.1 d kt)) :=
    X.out_rel s hs x d t (K.trans kt hs) (rs x kt) (dom_mono o.2.1 d kt) t kt (K.refl t)
      (rel_mono a a s hs hs x x (dom_rel o.2.1 d) t kt)
  have r3 : rel ι' ι' t (K.trans kt' hs') (K.trans kt' hs') (rs (X'.out s' hs' x' d') kt')
      (X'.out t (K.trans kt' hs') (rs x' kt') (dom_mono o'.2.1 d' kt')) :=
    X'.out_rel s' hs' x' d' t (K.trans kt' hs') (rs x' kt') (dom_mono o'.2.1 d' kt') t kt' (K.refl t)
      (rel_mono a' a' s' hs' hs' x' x' (dom_rel o'.2.1 d') t kt')
  have r2 : rel ι ι' t (K.trans kt hs) (K.trans kt' hs') (X.out t (K.trans kt hs) (rs x kt) (dom_mono o.2.1 d kt))
      (X'.out t (K.trans kt' hs') (rs x' kt') (dom_mono o'.2.1 d' kt')) :=
    R.out t k (rs x kt) (rs x' kt') (dom_mono o.2.1 d kt) (dom_mono o'.2.1 d' kt') r
  exact rel_trans ι ι ι' (ok_refl ι oι t _) eιt r1
    (rel_trans ι ι' ι' eιt (ok_refl ι' oι' t _) r2 (rel_symm ι' ι' r3))

/-- Related positions of related shapes, at any stages, have related input indices below all of them. -/
theorem WIdx.Along.inp_rel (S : Base.Amalg Bs) (oι : Ok ι) (oι' : Ok ι') (o : Ok (.w D a b E))
    (o' : Ok (.w D' a' b' E')) {X : WIdx ι a b E} {X' : WIdx ι' a' b' E'} {q₀ : K.P} {h₀ : K.le q₀ p}
    {h₀' : K.le q₀ p'} (eι : eq ι ι' q₀ h₀ h₀')
    (eb : ∀ s (k : K.le s q₀) x x' d d', rel a a' s (K.trans k h₀) (K.trans k h₀') x x' →
      eq (b s _ x d) (b' s _ x' d') s (K.refl s) (K.refl s))
    (R : X.Along X' q₀ h₀ h₀')
    (s : K.P) (hs : K.le s p) (x : Sec.{v, u} L s hs) (d : D s hs x) (s' : K.P) (hs' : K.le s' p')
    (x' : Sec.{v, u} L' s' hs') (d' : D' s' hs' x') (u : K.P) (ku : K.le u s) (y : Sec.{v, u} (M s hs x d) u ku)
    (e : E s hs x d u ku y) (u' : K.P) (ku' : K.le u' s') (y' : Sec.{v, u} (M' s' hs' x' d') u' ku')
    (e' : E' s' hs' x' d' u' ku' y') (w : K.P) (kw : K.le w u) (kw' : K.le w u') (k : K.le w q₀)
    (ra : rel a a' w (K.trans (K.trans kw ku) hs) (K.trans (K.trans kw' ku') hs') (rs x (K.trans kw ku))
      (rs x' (K.trans kw' ku')))
    (rb : rel (b s hs x d) (b' s' hs' x' d') w (K.trans kw ku) (K.trans kw' ku') (rs y kw) (rs y' kw')) :
    rel ι ι' w (K.trans kw (K.trans ku hs)) (K.trans kw' (K.trans ku' hs')) (rs (X.inp s hs x d u ku y e) kw)
      (rs (X'.inp s' hs' x' d' u' ku' y' e') kw') := by
  have eιw : eq ι ι' w (K.trans kw (K.trans ku hs)) (K.trans kw' (K.trans ku' hs')) :=
    eq_mono ι ι' q₀ h₀ h₀' eι w k
  -- the shapes and the positions at the stage `w`
  have dw := dom_mono o.2.1 d (K.trans kw ku)
  have dw' := dom_mono o'.2.1 d' (K.trans kw' ku')
  have e1 := coh_res o.2.1 o.2.2.2.1 s hs x d w (K.trans kw ku)
  have e1' := coh_res o'.2.1 o'.2.2.2.1 s' hs' x' d' w (K.trans kw' ku')
  have hy := el_mono _ ((o.2.2.2.2.1 _ _ _ _ _ _ _).1 e) w kw
  have hy' := el_mono _ ((o'.2.2.2.2.1 _ _ _ _ _ _ _).1 e') w kw'
  have c := coe_rel S (o.2.2.1 s hs x d) (o.2.2.1 w _ (rs x (K.trans kw ku)) dw) e1 hy
  have c' := coe_rel S (o'.2.2.1 s' hs' x' d') (o'.2.2.1 w _ (rs x' (K.trans kw' ku')) dw') e1' hy'
  have ew : E w _ (rs x (K.trans kw ku)) dw w (K.refl w) _ :=
    (o.2.2.2.2.1 _ _ _ _ _ _ _).2 (coe_el S (o.2.2.1 s hs x d) (o.2.2.1 w _ (rs x (K.trans kw ku)) dw) e1 hy)
  have ew' : E' w _ (rs x' (K.trans kw' ku')) dw' w (K.refl w) _ :=
    (o'.2.2.2.2.1 _ _ _ _ _ _ _).2
      (coe_el S (o'.2.2.1 s' hs' x' d') (o'.2.2.1 w _ (rs x' (K.trans kw' ku')) dw') e1' hy')
  have r1 := X.inp_rel s hs x d w _ (rs x (K.trans kw ku)) dw u ku y e w (K.refl w) _ ew w kw (K.refl w)
    (rel_mono a a s hs hs x x (dom_rel o.2.1 d) w (K.trans kw ku)) c
  have r3 := X'.inp_rel s' hs' x' d' w _ (rs x' (K.trans kw' ku')) dw' u' ku' y' e' w (K.refl w) _ ew' w kw'
    (K.refl w) (rel_mono a' a' s' hs' hs' x' x' (dom_rel o'.2.1 d') w (K.trans kw' ku')) c'
  have e2 := pos_eq_het (h₀ := h₀) (h₀' := h₀') o o' eb w k s hs x d s' hs' x' d' (K.trans kw ku) (K.trans kw' ku') ra
  have r2 := R.inp w k (rs x (K.trans kw ku)) (rs x' (K.trans kw' ku')) dw dw' _ _ ew ew' ra
    (rel_trans _ _ _ (eq_symm _ _ e1) (eq_trans _ _ _ e2 e1') (rel_symm _ _ c)
      (rel_trans _ _ _ e2 e1' rb c'))
  exact rel_trans ι ι ι' (ok_refl ι oι w _) eιw r1
    (rel_trans ι ι' ι' eιw (ok_refl ι' oι' w _) r2 (rel_symm ι' ι' r3))

/-- **Well-indexedness respects the relations of two W-types with two indexings**: for two trees of the two
W-types that are related at a stage `t` below `q₀`, and two indices that are related at `t`, the first tree is
well-indexed at the first index below `t` only if the second tree is well-indexed at the second index below `t`.
The heterogeneous version of `Cd.WIat_resp`. -/
theorem WIat_resp_het (S : Base.Amalg Bs) (oι : Ok ι) (oι' : Ok ι') (o : Ok (.w D a b E))
    (o' : Ok (.w D' a' b' E')) {X : WIdx ι a b E} {X' : WIdx ι' a' b' E'} {q₀ : K.P} {h₀ : K.le q₀ p}
    {h₀' : K.le q₀ p'} (eι : eq ι ι' q₀ h₀ h₀')
    (eb : ∀ s (k : K.le s q₀) x x' d d', rel a a' s (K.trans k h₀) (K.trans k h₀') x x' →
      eq (b s _ x d) (b' s _ x' d') s (K.refl s) (K.refl s))
    (R : X.Along X' q₀ h₀ h₀') :
    ∀ {s : K.P} {hs : K.le s p} (τ : Tr L D M E s hs) {s' : K.P} {hs' : K.le s' p'} (τ' : Tr L' D' M' E' s' hs')
      (t : K.P) (kt : K.le t s) (kt' : K.le t s') (j : Sec.{v, u} LI t (K.trans kt hs))
      (j' : Sec.{v, u} LI' t (K.trans kt' hs')), K.le t q₀ →
      NR (WA a a') (WB b b') τ τ' t kt kt' → rel ι ι' t (K.trans kt hs) (K.trans kt' hs') j j' →
      WIat X τ t kt j → WIat X' τ' t kt' j' := by
  intro s hs τ
  induction τ with
  | @sup s hs x d f ih =>
    intro s' hs' τ'
    induction τ' with
    | @sup s' hs' x' d' f' _ =>
      intro t kt kt' j j' k₀ n r H
      refine Loc.mono (fun u ku ⟨G, Hu⟩ => ⟨?_, fun y' e' => ?_⟩) (Loc.and (Loc.her n) (Loc.her H))
      · have eιu : eq ι ι' u (K.trans ku (K.trans kt hs)) (K.trans ku (K.trans kt' hs')) :=
          eq_mono ι ι' q₀ h₀ h₀' eι u (K.trans ku k₀)
        exact rel_trans ι' ι ι' (eq_symm _ _ eιu) eιu
          (rel_symm ι ι' (WIdx.Along.out_rel oι oι' o o' eι R s hs x d s' hs' x' d' u (K.trans ku kt)
            (K.trans ku kt') (K.trans ku k₀) (G u (K.refl u)).1))
          (rel_trans ι ι ι' (ok_refl ι oι u _) eιu (Hu u (K.refl u)).1 (rel_mono ι ι' t _ _ j j' r u ku))
      · have e₁ := pos_eq_het (h₀ := h₀) (h₀' := h₀') o o' eb u (K.trans ku k₀) s hs x d s' hs' x' d'
          (K.trans ku kt) (K.trans ku kt') (G u (K.refl u)).1
        have hy' := (o'.2.2.2.2.1 _ _ _ _ _ _ _).1 e'
        have cr := coe_rel S (o'.2.2.1 s' hs' x' d') (o.2.2.1 s hs x d) (eq_symm _ _ e₁) hy'
        have e : E s hs x d u (K.trans ku kt) _ :=
          (o.2.2.2.2.1 _ _ _ _ _ _ _).2 (coe_el S (o'.2.2.1 s' hs' x' d') (o.2.2.1 s hs x d) (eq_symm _ _ e₁) hy')
        exact ih u _ _ e (f' u _ y' e') u (K.refl u) (K.refl u) _ _ (K.trans ku k₀)
          (((G u (K.refl u)).2 u (K.refl u)).2 _ y' e e' (rel_symm _ _ cr))
          (WIdx.Along.inp_rel S oι oι' o o' eι eb R s hs x d s' hs' x' d' u _ _ e u _ y' e' u (K.refl u)
            (K.refl u) (K.trans ku k₀) (G u (K.refl u)).1 (rel_symm _ _ cr))
          ((Hu u (K.refl u)).2 _ e)
    | @gn s' hs' C' c' ih' =>
      intro t kt kt' j j' k₀ n r H
      exact Loc.mono (fun u ku G m' => ih' u _ m' u (K.trans ku kt) (K.refl u) (rs j ku) (rs j' ku)
        (K.trans ku k₀) (G m') (rel_mono ι ι' t _ _ j j' r u ku) (WIat_mono X _ t kt j H u ku)) n
  | @gn s hs C c ih =>
    intro s' hs' τ' t kt kt' j j' k₀ n r H
    cases τ' with
    | sup x' d' f' =>
      refine WIat_loc X' _ t kt' j' (Loc.mono (fun u ku ⟨⟨G, Hu⟩, ⟨m⟩⟩ => ?_)
        (Loc.and (Loc.and n H) (Loc.cover C kt)))
      exact ih u _ m (.sup x' d' f') u (K.refl u) (K.trans ku kt') (rs j ku) (rs j' ku) (K.trans ku k₀) (G m)
        (rel_mono ι ι' t _ _ j j' r u ku) (Hu m)
    | gn C' c' =>
      refine Loc.mono (fun u ku ⟨G, Hu⟩ m' => ?_) (Loc.and n (Loc.her H))
      refine WIat_loc X' _ u (K.refl u) (rs j' ku) (Loc.mono (fun w kw ⟨m⟩ => ?_) (Loc.cover C (K.trans ku kt)))
      exact ih w _ m (c' u _ m') w (K.refl w) kw (rs j (K.trans kw ku)) (rs (rs j' ku) kw)
        (K.trans kw (K.trans ku k₀)) ((G w kw).2 m m') (rel_mono ι ι' t _ _ j j' r w (K.trans kw ku)) (Hu w kw m)

/-- Well-indexedness of the elements respects the relation of two W-types with two indexings and the relation of
the indices. The heterogeneous version of `Cd.WIS_resp`. -/
theorem WIS_resp_het (S : Base.Amalg Bs) (oι : Ok ι) (oι' : Ok ι') (o : Ok (.w D a b E))
    (o' : Ok (.w D' a' b' E')) {X : WIdx ι a b E} {X' : WIdx ι' a' b' E'} {q₀ : K.P} {h₀ : K.le q₀ p}
    {h₀' : K.le q₀ p'} (eι : eq ι ι' q₀ h₀ h₀')
    (eb : ∀ s (k : K.le s q₀) x x' d d', rel a a' s (K.trans k h₀) (K.trans k h₀') x x' →
      eq (b s _ x d) (b' s _ x' d') s (K.refl s) (K.refl s))
    (R : X.Along X' q₀ h₀ h₀') {q : K.P} {h : K.le q p} {h' : K.le q p'} (k₀ : K.le q q₀)
    {z : Sec.{v, u} (Tr L D M E) q h} {z' : Sec.{v, u} (Tr L' D' M' E') q h'}
    (hz' : el (.w D' a' b' E') q h' z') (r : rel (.w D a b E) (.w D' a' b' E') q h h' z z')
    {j : Sec.{v, u} LI q h} {j' : Sec.{v, u} LI' q h'} (rj : rel ι ι' q h h' j j') (H : WIS X z j) :
    WIS X' z' j' := by
  have hz'' : elS (WA a' a') (WB b' b') q h' z' := hz'
  have r' : SR (WA a a') (WB b b') q h h' z z' := r
  intro s k
  refine WIat_loc X' _ s (K.refl s) _ (Loc.mono (fun t kt G => ?_) (Loc.res r' s k))
  have H1 : WIat X' (z' t (K.trans kt k)) t (K.refl t) (rs j' (K.trans kt k)) :=
    WIat_resp_het S oι oι' o o' eι eb R (z t (K.trans kt k)) (z' t (K.trans kt k)) t (K.refl t) (K.refl t)
      (rs j (K.trans kt k)) (rs j' (K.trans kt k)) (K.trans (K.trans kt k) k₀) (G t (K.refl t)).1
      (rel_mono ι ι' q h h' j j' rj t (K.trans kt k)) (H t (K.trans kt k))
  exact WIat_resp X' oι' o' (z' t (K.trans kt k)) (z' s k) t (K.refl t) kt _ _
    ((w_per o' t).symm _ _ t _ _ (K.refl t) ((hz'' s k).2 t kt))
    (WIat_idx X' oι' _ t (K.refl t) _ H1) H1

/-- **The indexed W-types of two W-types with related indexings, at related indices, are equal.** The
heterogeneous version of `Cd.iwc_congr`: the codes of indices and of shapes are equal at `q₀`, the codes of
positions are equal at related shapes, and the indexings are related below `q₀`. -/
theorem iwc_congr_het (S : Base.Amalg Bs) (oι : Ok ι) (oι' : Ok ι') (o : Ok (.w D a b E))
    (o' : Ok (.w D' a' b' E')) {X : WIdx ι a b E} {X' : WIdx ι' a' b' E'} {q₀ : K.P} {h₀ : K.le q₀ p}
    {h₀' : K.le q₀ p'} (eι : eq ι ι' q₀ h₀ h₀') (ea : eq a a' q₀ h₀ h₀')
    (eb : ∀ s (k : K.le s q₀) x x' d d', rel a a' s (K.trans k h₀) (K.trans k h₀') x x' →
      eq (b s _ x d) (b' s _ x' d') s (K.refl s) (K.refl s))
    (R : X.Along X' q₀ h₀ h₀') {j : Sec.{v, u} LI p (K.refl p)} {j' : Sec.{v, u} LI' p' (K.refl p')}
    (r : rel ι ι' q₀ h₀ h₀' (rs j h₀) (rs j' h₀')) : eq (iwc X j) (iwc X' j') q₀ h₀ h₀' :=
  sigma_congr S (iwc_ok oι o j) (iwc_ok oι' o' j') (w_congr S o o' ea eb) (fun s k _ _ d d' rx =>
    Loc.unit fun u ku =>
      ⟨fun H => WIS_resp_het S oι oι' o o' eι eb R (K.trans ku k) (el_mono (.w D' a' b' E') d' u ku)
          (rel_mono _ _ s _ _ _ _ rx u ku) (rel_mono ι ι' q₀ h₀ h₀' _ _ r u (K.trans ku k)) H,
        fun H => WIS_resp_het S oι' oι o' o (eq_symm _ _ eι)
          (fun s k x' x d' d rr => eq_symm _ _ (eb s k x x' d d' (rel_symm _ _ rr))) R.symm (K.trans ku k)
          (el_mono (.w D a b E) d u ku) (rel_symm _ _ (rel_mono _ _ s _ _ _ _ rx u ku))
          (rel_symm ι ι' (rel_mono ι ι' q₀ h₀ h₀' _ _ r u (K.trans ku k))) H⟩)

/-- The elements of the indexed W-type at an index are the elements of the indexed W-type at a related index: the
local values of the two codes are the same. -/
theorem el_iwc_of_rel (oι : Ok ι) (o : Ok (.w D a b E)) {X : WIdx ι a b E} {j j' : Sec.{v, u} LI p (K.refl p)}
    {q : K.P} {h : K.le q p} (r : rel ι ι q h h (rs j h) (rs j' h)) {w : Sec.{v, u} (IWL E a b) q h}
    (hw : el (iwc X j) q h w) : el (iwc X j') q h w := by
  have tr : ∀ {s : K.P} (k : K.le s q) {z : Sec.{v, u} (Tr L D M E) s (K.trans k h)}, el (.w D a b E) s _ z →
      WIS X z (rs j (K.trans k h)) → WIS X z (rs j' (K.trans k h)) := fun k _ hz H =>
    WIS_resp oι o hz hz (el_rel _ hz) (rel_mono ι ι q h h _ _ r _ k) H
  intro s k
  refine ⟨fun u ku => tr (K.trans ku k) (el_mono _ (w s k).2.1.down u ku) ((hw s k).1 u ku), fun t kt => ?_⟩
  refine ⟨((hw s k).2 t kt).1, Loc.unit fun u ku => ?_⟩
  exact ⟨tr (K.trans (K.trans ku kt) k) (el_mono _ (w s k).2.1.down u (K.trans ku kt))
      ((hw s k).1 u (K.trans ku kt)),
    tr (K.trans ku (K.trans kt k)) (el_mono _ (w t (K.trans kt k)).2.1.down u ku) ((hw t (K.trans kt k)).1 u ku)⟩

end HetIdx

end Cd

end Sheaf.Glue

namespace SheafModel

open Sheaf Sheaf.Glue

variable {K : BasePreorder.{v}} [Topology K] {X : Glue.Level.{v, u} K}

/-! ## The restriction of a signature and the signature at two stages -/

section Sub

variable {p : K.P} {ℓI ℓA ℓB : Nat}

/-- **The restriction of a signature to a later stage, without a cast.** `D.sub (K.refl p)` is `D` by definition,
and `(D.sub k).sub k'` is `D.sub (K.trans k' k)`. -/
def WSig.sub (D : WSig (glueCore X) p ℓI ℓA ℓB) {s : K.P} (k : K.le s p) : WSig (glueCore X) s ℓI ℓA ℓB where
  I := GU.res D.I k
  A := D.A.sub k
  B := fun {_} h i a => D.B (K.trans h k) i a
  B_coh := fun {_ _} h h' i a i' a' ri ra => D.B_coh (K.trans h k) h' i a i' a' ri ra
  src := fun {_} h i a b => D.src (K.trans h k) i a b
  src_coh := fun {_ _} h h' i a b i' a' b' ri ra rb => D.src_coh (K.trans h k) h' i a b i' a' b' ri ra rb

theorem WSig.sub_refl (D : WSig (glueCore X) p ℓI ℓA ℓB) : D.sub (K.refl p) = D :=
  rfl

theorem WSig.sub_sub (D : WSig (glueCore X) p ℓI ℓA ℓB) {s t : K.P} (k : K.le s p) (k' : K.le t s) :
    (D.sub k).sub k' = D.sub (K.trans k' k) :=
  rfl

variable (D : WSig (glueCore X) p ℓI ℓA ℓB)

/-- **The codes of positions at two stages, at arguments that are related below, are equal.** -/
theorem WSig.B_eq {s t : K.P} (hs : K.le s p) (kt : K.le t s) (i : GEl (D.I.code.res hs))
    (a : GEl (D.A.fam hs i).code) (i' : GEl (D.I.code.res (K.trans kt hs)))
    (a' : GEl (D.A.fam (K.trans kt hs) i').code)
    (ri : HRel (D.I.code.res hs).top (D.I.code.res (K.trans kt hs)).top t kt (K.refl t) (rs i.val kt) i'.val)
    (ra : HRel (D.A.fam hs i).code.top (D.A.fam (K.trans kt hs) i').code.top t kt (K.refl t) (rs a.val kt)
      a'.val) :
    Cd.eq (D.B hs i a).code.top.code (D.B (K.trans kt hs) i' a').code.top.code t kt (K.refl t) :=
  Cd.eq_trans _ _ _ ((D.B hs i a).code.coh_top kt)
    (D.B_coh hs kt i a i' a'
      ((related_iff (A := (D.I.res hs).res kt) (B := D.I.res (K.trans kt hs)) _ _).2
        ((gResEl_hrel kt i).symm.trans ri))
      ((related_iff (A := (D.A.fam hs i).res kt) (B := D.A.fam (K.trans kt hs) i') _ _).2
        ((gResEl_hrel kt a).symm.trans ra)))

/-- **The indices of the subtrees at two stages, at arguments that are related below, are related.** -/
theorem WSig.src_hrel {s t : K.P} (hs : K.le s p) (kt : K.le t s) (i : GEl (D.I.code.res hs))
    (a : GEl (D.A.fam hs i).code) (b : GEl (D.B hs i a).code) (i' : GEl (D.I.code.res (K.trans kt hs)))
    (a' : GEl (D.A.fam (K.trans kt hs) i').code) (b' : GEl (D.B (K.trans kt hs) i' a').code)
    (ri : HRel (D.I.code.res hs).top (D.I.code.res (K.trans kt hs)).top t kt (K.refl t) (rs i.val kt) i'.val)
    (ra : HRel (D.A.fam hs i).code.top (D.A.fam (K.trans kt hs) i').code.top t kt (K.refl t) (rs a.val kt)
      a'.val)
    (rb : HRel (D.B hs i a).code.top (D.B (K.trans kt hs) i' a').code.top t kt (K.refl t) (rs b.val kt)
      b'.val) :
    HRel (D.I.code.res hs).top (D.I.code.res (K.trans kt hs)).top t kt (K.refl t)
      (rs (D.src hs i a b).val kt) (D.src (K.trans kt hs) i' a' b').val :=
  (gResEl_hrel kt (D.src hs i a b)).trans
    ((related_iff (A := (D.I.res hs).res kt) (B := D.I.res (K.trans kt hs)) _ _).1
      (D.src_coh hs kt i a b i' a' b'
        ((related_iff (A := (D.I.res hs).res kt) (B := D.I.res (K.trans kt hs)) _ _).2
          ((gResEl_hrel kt i).symm.trans ri))
        ((related_iff (A := (D.A.fam hs i).res kt) (B := D.A.fam (K.trans kt hs) i') _ _).2
          ((gResEl_hrel kt a).symm.trans ra))
        ((related_iff (A := (D.B hs i a).res kt) (B := D.B (K.trans kt hs) i' a') _ _).2
          ((gResEl_hrel kt b).symm.trans rb))))

end Sub

/-! ## The translation of a signature at its stage -/

section Trans

variable {p : K.P} {ℓI ℓA ℓB : Nat} (D : WSig (glueCore X) p ℓI ℓA ℓB)

/-- The local values of the shapes of the translated signature: the pairs of an index and a shape over it. -/
abbrev wShL : ∀ q, K.le q p → Type (max v u) :=
  Cd.SgL D.I.Dom (fun q h x d => (famU D.A q h x d).L)

/-- **The code of shapes of the translated signature**: the sum of the shapes over the indices. -/
abbrev wShape : Cd X.Bs p (wShL D) :=
  .sigma D.I.Dom D.I.code.top.code (fun q h x d => (famU D.A q h x d).code)

theorem wShape_ok : (wShape D).Ok := fam_ok D.A

/-- The domain of the translated signature: the elements of the code of shapes. -/
abbrev wDom : ∀ q (h : K.le q p), Sec.{v, u} (wShL D) q h → Prop :=
  fun q h z => Cd.el (wShape D) q h z

/-- The index of a raw shape at a later stage, as an element of the restricted section of indices. -/
def shI {s : K.P} (hs : K.le s p) (z : Sec.{v, u} (wShL D) s hs) : GEl (D.I.code.res hs) :=
  GEl.ofRaw D.I.code hs (Cd.sfst z) (Cd.sfst_dom z)

/-- The shape of a raw shape at a later stage, as an element of the family of shapes at its index. No cast. -/
def shA {s : K.P} (hs : K.le s p) (z : Sec.{v, u} (wShL D) s hs) (d : wDom D s hs z) :
    GEl (D.A.fam hs (shI D hs z)).code :=
  ⟨Cd.ssnd z, Cd.ssnd_el d⟩

/-- The index of a shape and of a related shape at a later stage are related. -/
theorem shI_res {s t : K.P} (hs : K.le s p) (kt : K.le t s) {z : Sec.{v, u} (wShL D) s hs}
    {z' : Sec.{v, u} (wShL D) t (K.trans kt hs)} (d : wDom D s hs z) (d' : wDom D t (K.trans kt hs) z')
    (r : Cd.rel (wShape D) (wShape D) t (K.trans kt hs) (K.trans kt hs) (rs z kt) z') :
    HRel (D.I.code.res hs).top (D.I.code.res (K.trans kt hs)).top t kt (K.refl t) (rs (shI D hs z).val kt)
      (shI D (K.trans kt hs) z').val :=
  GEl.ofRaw_ofRaw D.I.code hs (K.trans kt hs) kt _ _
    (Cd.sfst_rel_res (wShape_ok D) (z := z) (z' := z') d d' (kw := kt) (kw' := K.refl t) r)

/-- The shape of a shape and of a related shape at a later stage are related. -/
theorem shA_res {s t : K.P} (hs : K.le s p) (kt : K.le t s) {z : Sec.{v, u} (wShL D) s hs}
    {z' : Sec.{v, u} (wShL D) t (K.trans kt hs)} (d : wDom D s hs z) (d' : wDom D t (K.trans kt hs) z')
    (r : Cd.rel (wShape D) (wShape D) t (K.trans kt hs) (K.trans kt hs) (rs z kt) z') :
    HRel (D.A.fam hs (shI D hs z)).code.top (D.A.fam (K.trans kt hs) (shI D (K.trans kt hs) z')).code.top t kt
      (K.refl t) (rs (shA D hs z d).val kt) (shA D (K.trans kt hs) z' d').val :=
  ⟨fam_eq D.A hs (K.trans kt hs) kt _ _ (shI_res D hs kt d d' r),
    Cd.ssnd_rel_res (wShape_ok D) (z := z) (z' := z') d d' (kw := kt) (kw' := K.refl t) r⟩

/-- The code of the positions of a raw shape at a later stage, as a code of the universe. -/
def wPosU (s : K.P) (hs : K.le s p) (z : Sec.{v, u} (wShL D) s hs) (d : wDom D s hs z) : UCode X.Bs s :=
  (D.B hs (shI D hs z) (shA D hs z d)).code.top

/-- **The codes of positions of the translated signature.** -/
abbrev wPos : ∀ s (hs : K.le s p) (z : Sec.{v, u} (wShL D) s hs) (d : wDom D s hs z),
    Cd X.Bs s (wPosU D s hs z d).L :=
  fun s hs z d => (wPosU D s hs z d).code

/-- The positions of the translated signature: the elements of the codes of positions. -/
abbrev wPosEl : ∀ q (h : K.le q p) (z : Sec.{v, u} (wShL D) q h) (d : wDom D q h z) s (k : K.le s q),
    Sec.{v, u} (wPosU D q h z d).L s k → Prop :=
  fun q h z d s k y => Cd.el (wPos D q h z d) s k y

/-- The family of the codes of positions is coherent. -/
theorem wPos_coh : Cd.Coh (D := wDom D) (wShape D) (wPos D) :=
  fun _ hs z d _ kt z' d' r => D.B_eq hs kt (shI D hs z) (shA D hs z d) (shI D (K.trans kt hs) z')
    (shA D (K.trans kt hs) z' d') (shI_res D hs kt d d' r) (shA_res D hs kt d d' r)

/-- **The W-type of the translated signature is a code of the universe.** -/
theorem wCd_ok : (Cd.w (wDom D) (wShape D) (wPos D) (wPosEl D)).Ok :=
  Cd.w_ok X.am (wShape_ok D) (fun _ _ _ => Iff.rfl) (fun s hs z d => (wPosU D s hs z d).ok) (wPos_coh D)
    (fun _ _ _ _ _ _ _ => Iff.rfl)

/-- The code of indices of the translated signature is a code of the universe. -/
theorem wI_ok : D.I.code.top.code.Ok := D.I.code.top.ok

/-- The codes of positions of a shape and of its restriction are equal. -/
theorem wPos_res {s : K.P} (hs : K.le s p) (z : Sec.{v, u} (wShL D) s hs) (d : wDom D s hs z) {u : K.P}
    (ku : K.le u s) :
    Cd.eq (wPos D s hs z d) (wPos D u (K.trans ku hs) (rs z ku) (Cd.el_mono _ d u ku)) u ku (K.refl u) :=
  wPos_coh D s hs z d u ku (rs z ku) (Cd.el_mono _ d u ku) (Cd.rel_mono _ _ s hs hs z z (Cd.el_rel _ d) u ku)

/-- The codes of positions of two shapes at two stages are equal below both, where the shapes are related. -/
theorem wPos_eq2 {s s' w : K.P} (hs : K.le s p) (z : Sec.{v, u} (wShL D) s hs) (d : wDom D s hs z)
    (hs' : K.le s' p) (z' : Sec.{v, u} (wShL D) s' hs') (d' : wDom D s' hs' z') (kw : K.le w s) (kw' : K.le w s')
    (r : Cd.rel (wShape D) (wShape D) w (K.trans kw hs) (K.trans kw' hs') (rs z kw) (rs z' kw')) :
    Cd.eq (wPos D s hs z d) (wPos D s' hs' z' d') w kw kw' :=
  Cd.coh2 (D := wDom D) (a := wShape D) (b := wPos D) (fun _ _ _ => Iff.rfl) (wPos_coh D) s hs z d s' hs' z' d' w
    kw kw' r

/-- A position of a shape, at a later stage, as an element of the code of positions of the restricted shape: the
cast. -/
def wPosAt {s : K.P} (hs : K.le s p) (z : Sec.{v, u} (wShL D) s hs) (d : wDom D s hs z) {u : K.P} (ku : K.le u s)
    (y : Sec.{v, u} (wPosU D s hs z d).L u ku) (e : Cd.el (wPos D s hs z d) u ku y) :
    GEl (D.B (K.trans ku hs) (shI D (K.trans ku hs) (rs z ku))
      (shA D (K.trans ku hs) (rs z ku) (Cd.el_mono _ d u ku))).code :=
  ⟨Cd.coe X.am (wPosU D s hs z d).ok (wPosU D u (K.trans ku hs) (rs z ku) (Cd.el_mono _ d u ku)).ok
      (wPos_res D hs z d ku) y e,
    Cd.coe_el X.am (wPosU D s hs z d).ok (wPosU D u (K.trans ku hs) (rs z ku) (Cd.el_mono _ d u ku)).ok
      (wPos_res D hs z d ku) e⟩

theorem wPosAt_hrel {s : K.P} (hs : K.le s p) (z : Sec.{v, u} (wShL D) s hs) (d : wDom D s hs z) {u : K.P}
    (ku : K.le u s) (y : Sec.{v, u} (wPosU D s hs z d).L u ku) (e : Cd.el (wPos D s hs z d) u ku y) :
    HRel (wPosU D s hs z d) (wPosU D u (K.trans ku hs) (rs z ku) (Cd.el_mono _ d u ku)) u ku (K.refl u) y
      (wPosAt D hs z d ku y e).val :=
  HRel.coe X.am (wPos_res D hs z d ku) e

/-- **The input index of a position**, as an element of the restricted section of indices: the index of the
subtree at the position, as a position of the restricted shape. -/
def wInp {s : K.P} (hs : K.le s p) (z : Sec.{v, u} (wShL D) s hs) (d : wDom D s hs z) {u : K.P} (ku : K.le u s)
    (y : Sec.{v, u} (wPosU D s hs z d).L u ku) (e : Cd.el (wPos D s hs z d) u ku y) :
    GEl (D.I.code.res (K.trans ku hs)) :=
  D.src (K.trans ku hs) (shI D (K.trans ku hs) (rs z ku)) (shA D (K.trans ku hs) (rs z ku) (Cd.el_mono _ d u ku))
    (wPosAt D hs z d ku y e)

/-- The input index of a position and of its restriction are related. -/
theorem wInp_res {s : K.P} (hs : K.le s p) (z : Sec.{v, u} (wShL D) s hs) (d : wDom D s hs z) {u : K.P}
    (ku : K.le u s) (y : Sec.{v, u} (wPosU D s hs z d).L u ku) (e : Cd.el (wPos D s hs z d) u ku y) {w : K.P}
    (kw : K.le w u) :
    HRel (D.I.code.res (K.trans ku hs)).top (D.I.code.res (K.trans kw (K.trans ku hs))).top w kw (K.refl w)
      (rs (wInp D hs z d ku y e).val kw) (wInp D hs z d (K.trans kw ku) (rs y kw) (Cd.el_mono _ e w kw)).val :=
  D.src_hrel (K.trans ku hs) kw _ _ _ _ _ _
    (shI_res D (K.trans ku hs) kw (Cd.el_mono _ d u ku) (Cd.el_mono _ d w (K.trans kw ku))
      (Cd.rel_mono _ _ s hs hs z z (Cd.el_rel _ d) w (K.trans kw ku)))
    (shA_res D (K.trans ku hs) kw (Cd.el_mono _ d u ku) (Cd.el_mono _ d w (K.trans kw ku))
      (Cd.rel_mono _ _ s hs hs z z (Cd.el_rel _ d) w (K.trans kw ku)))
    (((wPosAt_hrel D hs z d ku y e).symm.mono w kw).trans
      (wPosAt_hrel D hs z d (K.trans kw ku) (rs y kw) (Cd.el_mono _ e w kw)))

/-- The input indices of two related positions of two related shapes, at one stage, are related. -/
theorem wInp_eq {s s' w : K.P} (hs : K.le s p) (z : Sec.{v, u} (wShL D) s hs) (d : wDom D s hs z)
    (hs' : K.le s' p) (z' : Sec.{v, u} (wShL D) s' hs') (d' : wDom D s' hs' z') (kw : K.le w s) (kw' : K.le w s')
    (y : Sec.{v, u} (wPosU D s hs z d).L w kw) (e : Cd.el (wPos D s hs z d) w kw y)
    (y' : Sec.{v, u} (wPosU D s' hs' z' d').L w kw') (e' : Cd.el (wPos D s' hs' z' d') w kw' y')
    (ra : Cd.rel (wShape D) (wShape D) w (K.trans kw hs) (K.trans kw' hs') (rs z kw) (rs z' kw'))
    (rb : Cd.rel (wPos D s hs z d) (wPos D s' hs' z' d') w kw kw' y y') :
    HRel (D.I.code.res (K.trans kw hs)).top (D.I.code.res (K.trans kw' hs')).top w (K.refl w) (K.refl w)
      (wInp D hs z d kw y e).val (wInp D hs' z' d' kw' y' e').val := by
  have m : HRel (wPosU D s hs z d) (wPosU D s' hs' z' d') w kw kw' y y' :=
    ⟨wPos_eq2 D hs z d hs' z' d' kw kw' ra, rb⟩
  exact D.src_hrel (K.trans kw hs) (K.refl w) _ _ (wPosAt D hs z d kw y e) _ _ (wPosAt D hs' z' d' kw' y' e')
    (shI_res D (K.trans kw hs) (K.refl w) (Cd.el_mono _ d w kw) (Cd.el_mono _ d' w kw') ra)
    (shA_res D (K.trans kw hs) (K.refl w) (Cd.el_mono _ d w kw) (Cd.el_mono _ d' w kw') ra)
    (((wPosAt_hrel D hs z d kw y e).symm.trans m).trans (wPosAt_hrel D hs' z' d' kw' y' e'))

/-- **The indexing of the translated signature**: the output index of a shape is its first component; the input
index of a position is the index of the subtree, as a raw element of the code of indices. -/
def wIdx : Cd.WIdx D.I.code.top.code (wShape D) (wPos D) (wPosEl D) where
  out := fun _ _ z _ => Cd.sfst z
  inp := fun _ hs z d _ ku y e => (wInp D hs z d ku y e).raw
  out_el := fun _ _ z _ => Cd.sfst_dom z
  inp_el := fun _ hs z d _ ku y e => (wInp D hs z d ku y e).raw_el
  out_rel := fun _ _ _ d _ _ _ d' _ _ _ r => Cd.sfst_rel_res (wShape_ok D) d d' r
  inp_rel := fun _ hs z d _ hs' z' d' _ ku y e _ ku' y' e' w kw kw' ra rb =>
    ((((wInp D hs z d ku y e).raw_hrel.symm.mono w kw).trans (wInp_res D hs z d ku y e kw)).trans
      ((wInp_eq D hs z d hs' z' d' (K.trans kw ku) (K.trans kw' ku') (rs y kw) (Cd.el_mono _ e w kw) (rs y' kw')
          (Cd.el_mono _ e' w kw') ra rb).trans
        ((wInp_res D hs' z' d' ku' y' e' kw').symm.trans ((wInp D hs' z' d' ku' y' e').raw_hrel.mono w kw')))).2

/-- **The code of the indexed W-type of a signature at a raw index**, a code of the universe at the stage of the
signature. -/
def gWU (j : Sec.{v, u} D.I.code.top.L p (K.refl p)) : UCode X.Bs p :=
  ⟨_, Cd.iwc (wIdx D) j, Cd.iwc_ok (wI_ok D) (wCd_ok D) j⟩

/-- The code of `gWU` is the indexed W-type of the universe for the translated signature. -/
theorem gWU_code (j : Sec.{v, u} D.I.code.top.L p (K.refl p)) : (gWU D j).code = Cd.iwc (wIdx D) j :=
  rfl

/-- The local values of `gWU`. -/
theorem gWU_L (j : Sec.{v, u} D.I.code.top.L p (K.refl p)) :
    (gWU D j).L = Cd.IWL (wPosEl D) (wShape D) (wPos D) :=
  rfl

end Trans

/-! ## Two signatures related along an arrow -/

section Resp

variable {p : K.P} {ℓI ℓA ℓB : Nat} (D : WSig (glueCore X) p ℓI ℓA ℓB)

/-- The codes of positions at related arguments of one stage are equal. -/
theorem WSig.B_resp {s : K.P} (hs : K.le s p) (i i' : GEl (D.I.code.res hs)) (a : GEl (D.A.fam hs i).code)
    (a' : GEl (D.A.fam hs i').code)
    (ri : Related (glueSetoid X s) (A := D.I.res hs) (B := D.I.res hs) i i')
    (ra : Related (glueSetoid X s) (A := D.A.fam hs i) (B := D.A.fam hs i') a a') :
    Cd.eq (D.B hs i a).code.top.code (D.B hs i' a').code.top.code s (K.refl s) (K.refl s) :=
  D.B_eq hs (K.refl s) i a i' a' ((related_iff (A := D.I.res hs) (B := D.I.res hs) _ _).1 ri)
    ((related_iff (A := D.A.fam hs i) (B := D.A.fam hs i') _ _).1 ra)

/-- The indices of the subtrees at related arguments of one stage are related. -/
theorem WSig.src_resp {s : K.P} (hs : K.le s p) (i i' : GEl (D.I.code.res hs)) (a : GEl (D.A.fam hs i).code)
    (a' : GEl (D.A.fam hs i').code) (b : GEl (D.B hs i a).code) (b' : GEl (D.B hs i' a').code)
    (ri : Related (glueSetoid X s) (A := D.I.res hs) (B := D.I.res hs) i i')
    (ra : Related (glueSetoid X s) (A := D.A.fam hs i) (B := D.A.fam hs i') a a')
    (rb : Related (glueSetoid X s) (A := D.B hs i a) (B := D.B hs i' a') b b') :
    Related (glueSetoid X s) (A := D.I.res hs) (B := D.I.res hs) (D.src hs i a b) (D.src hs i' a' b') :=
  (related_iff (A := D.I.res hs) (B := D.I.res hs) _ _).2
    (D.src_hrel hs (K.refl s) i a b i' a' b' ((related_iff (A := D.I.res hs) (B := D.I.res hs) _ _).1 ri)
      ((related_iff (A := D.A.fam hs i) (B := D.A.fam hs i') _ _).1 ra)
      ((related_iff (A := D.B hs i a) (B := D.B hs i' a') _ _).1 rb))

/-- **The restrictions of a signature to two stages are related along the arrow between them.** -/
theorem WSig.sub_along {s t : K.P} (k : K.le s p) (kt : K.le t s) :
    WSig.Along kt (D.sub k) (D.sub (K.trans kt k)) :=
  ⟨Cd.ok_refl _ (D.I.code.sec t (K.trans kt k)).ok _ _, D.A.sub_along k kt,
    fun h' i a i₁ a₁ ri ra => D.B_resp (K.trans h' (K.trans kt k)) i i₁ a a₁ ri ra,
    fun h' i a b i₁ a₁ b₁ ri ra rb => D.src_resp (K.trans h' (K.trans kt k)) i i₁ a a₁ b b₁ ri ra rb⟩

/-- A signature is related to itself along the identity. -/
theorem WSig.along_refl : WSig.Along (K.refl p) D D :=
  D.sub_along (K.refl p) (K.refl p)

end Resp

section Along

variable {p q : K.P} {h : K.le q p} {ℓI ℓA ℓB : Nat} {D : WSig (glueCore X) p ℓI ℓA ℓB}
  {D₁ : WSig (glueCore X) q ℓI ℓA ℓB}

/-- The restrictions of two related signatures to a later stage are related along the identity. -/
theorem WSig.Along.sub (H : WSig.Along h D D₁) {s : K.P} (h' : K.le s q) :
    WSig.Along (K.refl s) (D.sub (K.trans h' h)) (D₁.sub h') :=
  ⟨res_eq_of_along ((codeAlong_iff h D.I D₁.I).1 H.1) h', fun h'' y y₁ r => H.2.1 (K.trans h'' h') y y₁ r,
    fun h'' i a i₁ a₁ ri ra => H.2.2.1 (K.trans h'' h') i a i₁ a₁ ri ra,
    fun h'' i a b i₁ a₁ b₁ ri ra rb => H.2.2.2 (K.trans h'' h') i a b i₁ a₁ b₁ ri ra rb⟩

variable (H : WSig.Along h D D₁)

include H

/-- The codes of indices of two related signatures are equal. -/
theorem WSig.Along.I_eq : Cd.eq D.I.code.top.code D₁.I.code.top.code q h (K.refl q) :=
  (codeAlong_iff h D.I D₁.I).1 H.1

/-- The codes of shapes of the translations of two related signatures are equal. -/
theorem WSig.Along.shape_eq : Cd.eq (wShape D) (wShape D₁) q h (K.refl q) :=
  Cd.sigma_congr X.am (wShape_ok D) (wShape_ok D₁) H.I_eq (fam_along H.I_eq H.2.1)

/-- Related raw shapes of two related signatures, at one stage: their indices and their shapes are related. -/
theorem WSig.Along.sh {t : K.P} (k : K.le t q) {z : Sec.{v, u} (wShL D) t (K.trans k h)}
    {z₁ : Sec.{v, u} (wShL D₁) t k} (d : wDom D t (K.trans k h) z) (d₁ : wDom D₁ t k z₁)
    (r : Cd.rel (wShape D) (wShape D₁) t (K.trans k h) k z z₁) :
    Related (glueSetoid X t) (A := D.I.res (K.trans k h)) (B := D₁.I.res k) (shI D (K.trans k h) z)
        (shI D₁ k z₁) ∧
      Related (glueSetoid X t) (A := D.A.fam (K.trans k h) (shI D (K.trans k h) z))
        (B := D₁.A.fam k (shI D₁ k z₁)) (shA D (K.trans k h) z d) (shA D₁ k z₁ d₁) := by
  have E : Cd.eq (wShape D) (wShape D₁) t (K.trans k h) k := Cd.eq_mono _ _ q h (K.refl q) H.shape_eq t k
  have m : HRel D.I.code.top D₁.I.code.top t (K.trans k h) k (Cd.sfst z) (Cd.sfst z₁) :=
    ⟨Cd.eq_mono _ _ q h (K.refl q) H.I_eq t k, Cd.sigma_rel_fst E d d₁ r⟩
  have ri : HRel (D.I.code.res (K.trans k h)).top (D₁.I.code.res k).top t (K.refl t) (K.refl t)
      (shI D (K.trans k h) z).val (shI D₁ k z₁).val :=
    ((GEl.ofRaw_hrel D.I.code (K.trans k h) _ _).symm.trans m).trans (GEl.ofRaw_hrel D₁.I.code k _ _)
  have Ri := (related_iff (A := D.I.res (K.trans k h)) (B := D₁.I.res k) _ _).2 ri
  exact ⟨Ri, (related_iff (A := D.A.fam (K.trans k h) (shI D (K.trans k h) z))
    (B := D₁.A.fam k (shI D₁ k z₁)) _ _).2
      ⟨H.2.1 k _ _ Ri, Cd.sigma_rel_snd (wShape_ok D) (wShape_ok D₁) E d d₁ r⟩⟩

/-- The codes of positions of two related signatures at related shapes are equal. -/
theorem WSig.Along.pos_eq : ∀ s (k : K.le s q) (z : Sec.{v, u} (wShL D) s (K.trans k h))
    (z₁ : Sec.{v, u} (wShL D₁) s (K.trans k (K.refl q))) (d : wDom D s (K.trans k h) z)
    (d₁ : wDom D₁ s (K.trans k (K.refl q)) z₁),
    Cd.rel (wShape D) (wShape D₁) s (K.trans k h) (K.trans k (K.refl q)) z z₁ →
    Cd.eq (wPos D s (K.trans k h) z d) (wPos D₁ s (K.trans k (K.refl q)) z₁ d₁) s (K.refl s) (K.refl s) :=
  fun _ k _ _ d d₁ r => H.2.2.1 k _ _ _ _ (H.sh k d d₁ r).1 (H.sh k d d₁ r).2

/-- **The indexings of the translations of two related signatures are related.** -/
theorem WSig.Along.idx : (wIdx D).Along (wIdx D₁) q h (K.refl q) where
  out := fun t k _ _ d d₁ r => Cd.sigma_rel_fst (Cd.eq_mono _ _ q h (K.refl q) H.shape_eq t k) d d₁ r
  inp := fun t k z z₁ d d₁ y y₁ e e₁ r ry => by
    have m : HRel (wPosU D t (K.trans k h) z d) (wPosU D₁ t k z₁ d₁) t (K.refl t) (K.refl t) y y₁ :=
      ⟨H.pos_eq t k z z₁ d d₁ r, ry⟩
    have rb := ((wPosAt_hrel D (K.trans k h) z d (K.refl t) y e).symm.trans m).trans
      (wPosAt_hrel D₁ k z₁ d₁ (K.refl t) y₁ e₁)
    have Rs := H.2.2.2 k _ _ (wPosAt D (K.trans k h) z d (K.refl t) y e) _ _ (wPosAt D₁ k z₁ d₁ (K.refl t) y₁ e₁)
      (H.sh k d d₁ r).1 (H.sh k d d₁ r).2
      ((related_iff (A := D.B (K.trans k h) (shI D (K.trans k h) z) (shA D (K.trans k h) z d))
        (B := D₁.B k (shI D₁ k z₁) (shA D₁ k z₁ d₁)) _ _).2 rb)
    exact (((wInp D (K.trans k h) z d (K.refl t) y e).raw_hrel.symm.trans
      ((related_iff (A := D.I.res (K.trans k h)) (B := D₁.I.res k) _ _).1 Rs)).trans
        (wInp D₁ k z₁ d₁ (K.refl t) y₁ e₁).raw_hrel).2

/-- **The heterogeneous congruence of the indexed W-type in the model**: two signatures related along an arrow have
equal codes at related raw indices. -/
theorem gWU_along {j : Sec.{v, u} D.I.code.top.L p (K.refl p)} {j₁ : Sec.{v, u} D₁.I.code.top.L q (K.refl q)}
    (r : Cd.rel D.I.code.top.code D₁.I.code.top.code q h (K.refl q) (rs j h) j₁) :
    Cd.eq (gWU D j).code (gWU D₁ j₁).code q h (K.refl q) :=
  Cd.iwc_congr_het X.am (wI_ok D) (wI_ok D₁) (wCd_ok D) (wCd_ok D₁) H.I_eq H.shape_eq H.pos_eq H.idx r

/-- The W-types of the translations of two related signatures are equal codes. -/
theorem WSig.Along.w_eq :
    Cd.eq (Cd.w (wDom D) (wShape D) (wPos D) (wPosEl D)) (Cd.w (wDom D₁) (wShape D₁) (wPos D₁) (wPosEl D₁)) q h
      (K.refl q) :=
  Cd.w_congr X.am (wCd_ok D) (wCd_ok D₁) H.shape_eq H.pos_eq

/-- Related elements of the W-types of two related signatures are well-indexed together, at related indices: from
the earlier stage to the later one. -/
theorem WSig.Along.wis {t : K.P} {k : K.le t q} {z : Sec.{v, u} (Tr (wShL D) (wDom D) _ (wPosEl D)) t (K.trans k h)}
    {z₁ : Sec.{v, u} (Tr (wShL D₁) (wDom D₁) _ (wPosEl D₁)) t k}
    (hz₁ : Cd.el (Cd.w (wDom D₁) (wShape D₁) (wPos D₁) (wPosEl D₁)) t k z₁)
    (r : Cd.rel (Cd.w (wDom D) (wShape D) (wPos D) (wPosEl D)) (Cd.w (wDom D₁) (wShape D₁) (wPos D₁) (wPosEl D₁))
      t (K.trans k h) k z z₁)
    {j : Sec.{v, u} D.I.code.top.L t (K.trans k h)} {j₁ : Sec.{v, u} D₁.I.code.top.L t k}
    (rj : Cd.rel D.I.code.top.code D₁.I.code.top.code t (K.trans k h) k j j₁) (W : Cd.WIS (wIdx D) z j) :
    Cd.WIS (wIdx D₁) z₁ j₁ :=
  Cd.WIS_resp_het X.am (wI_ok D) (wI_ok D₁) (wCd_ok D) (wCd_ok D₁) H.I_eq H.pos_eq H.idx k hz₁ r rj W

/-- Related elements of the W-types of two related signatures are well-indexed together, at related indices: from
the later stage to the earlier one. -/
theorem WSig.Along.wis_symm {t : K.P} {k : K.le t q}
    {z : Sec.{v, u} (Tr (wShL D) (wDom D) _ (wPosEl D)) t (K.trans k h)}
    {z₁ : Sec.{v, u} (Tr (wShL D₁) (wDom D₁) _ (wPosEl D₁)) t k}
    (hz : Cd.el (Cd.w (wDom D) (wShape D) (wPos D) (wPosEl D)) t (K.trans k h) z)
    (r : Cd.rel (Cd.w (wDom D) (wShape D) (wPos D) (wPosEl D)) (Cd.w (wDom D₁) (wShape D₁) (wPos D₁) (wPosEl D₁))
      t (K.trans k h) k z z₁)
    {j : Sec.{v, u} D.I.code.top.L t (K.trans k h)} {j₁ : Sec.{v, u} D₁.I.code.top.L t k}
    (rj : Cd.rel D.I.code.top.code D₁.I.code.top.code t (K.trans k h) k j j₁) (W : Cd.WIS (wIdx D₁) z₁ j₁) :
    Cd.WIS (wIdx D) z j :=
  Cd.WIS_resp_het X.am (wI_ok D₁) (wI_ok D) (wCd_ok D₁) (wCd_ok D) (Cd.eq_symm _ _ H.I_eq)
    (fun s k z₁ z d₁ d rr => Cd.eq_symm _ _ (H.pos_eq s k z z₁ d d₁ (Cd.rel_symm _ _ rr))) H.idx.symm k hz
    (Cd.rel_symm _ _ r) (Cd.rel_symm _ _ rj) W

end Along

/-! ## The section of the codes and the Kripke family -/

section Family

variable {p : K.P} {ℓI ℓA ℓB : Nat}

/-- The restrictions of an index to two stages are related. -/
theorem gResEl_res {A : GCode X p} (i : GEl A) {s t : K.P} (k : K.le s p) (kt : K.le t s) :
    HRel (A.res k).top (A.res (K.trans kt k)).top t kt (K.refl t) (rs (gResEl k i).val kt)
      (gResEl (K.trans kt k) i).val :=
  ((gResEl_hrel k i).symm.mono t kt).trans (gResEl_hrel (K.trans kt k) i)

/-- The restrictions of two related indices are related. -/
theorem gResEl_congr {A : GCode X p} {i i' : GEl A}
    (r : Cd.rel A.top.code A.top.code p (K.refl p) (K.refl p) i.val i'.val) {s : K.P} (k : K.le s p) :
    HRel (A.res k).top (A.res k).top s (K.refl s) (K.refl s) (gResEl k i).val (gResEl k i').val :=
  ((gResEl_hrel k i).symm.trans
    (HRel.mono (a := A.top) (b := A.top) ⟨Cd.ok_refl _ A.top.ok _ _, r⟩ s k)).trans (gResEl_hrel k i')

/-- **The section of the codes of the indexed W-type at an index of the stage**: at a later stage, the indexed
W-type of the restricted signature at the restricted index. -/
def gWSec (D : WSig (glueCore X) p ℓI ℓA ℓB) (i : GEl D.I.code) : GCode X p where
  sec := fun _ k => gWU (D.sub k) (gResEl k i).val
  coh := fun _ k _ kt => gWU_along (D.sub_along k kt) (gResEl_res i k kt).2

/-- The member of the section at a later stage. -/
theorem gWSec_sec (D : WSig (glueCore X) p ℓI ℓA ℓB) (i : GEl D.I.code) {s : K.P} (k : K.le s p) :
    (gWSec D i).sec s k = gWU (D.sub k) (gResEl k i).val :=
  rfl

/-- The code of the section at the stage: the indexed W-type of the signature at the cast of the index along the
identity. The index is related to the given one (`gResEl_refl_rel`). -/
theorem gWSec_top (D : WSig (glueCore X) p ℓI ℓA ℓB) (i : GEl D.I.code) :
    (gWSec D i).top = gWU D (gResEl (K.refl p) i).val :=
  rfl

/-- The restriction of the section is the section of the restricted signature at the restricted index, up to
the equality of codes at every later stage. -/
theorem gWSec_res (D : WSig (glueCore X) p ℓI ℓA ℓB) (i : GEl D.I.code) {q : K.P} (h : K.le q p) {s : K.P}
    (k : K.le s q) :
    Cd.eq (((gWSec D i).res h).sec s k).code ((gWSec (D.sub h) (gResEl h i)).sec s k).code s (K.refl s)
      (K.refl s) :=
  Cd.iwc_congr (wI_ok (D.sub (K.trans k h))) (wCd_ok (D.sub (K.trans k h))) X.am
    ((gResEl_hrel (K.trans k h) i).symm.trans
      (((gResEl_hrel h i).mono s k).trans (gResEl_hrel k (gResEl h i)))).2

/-- An index is related to its cast along the identity. -/
theorem gResEl_refl_rel {A : GCode X p} (i : GEl A) :
    Cd.rel A.top.code A.top.code p (K.refl p) (K.refl p) i.val (gResEl (K.refl p) i).val :=
  (gResEl_hrel (K.refl p) i).2

/-- The sections at two related indices are equal at every stage. -/
theorem gWSec_congr (D : WSig (glueCore X) p ℓI ℓA ℓB) {i i' : GEl D.I.code}
    (r : Cd.rel D.I.code.top.code D.I.code.top.code p (K.refl p) (K.refl p) i.val i'.val) {s : K.P}
    (k : K.le s p) : Cd.eq ((gWSec D i).sec s k).code ((gWSec D i').sec s k).code s (K.refl s) (K.refl s) :=
  Cd.iwc_congr (wI_ok (D.sub k)) (wCd_ok (D.sub k)) X.am (gResEl_congr r k).2

/-- The sections of two signatures related along an arrow, at related indices, are equal. -/
theorem gWSec_along {q : K.P} {h : K.le q p} {D : WSig (glueCore X) p ℓI ℓA ℓB}
    {D₁ : WSig (glueCore X) q ℓI ℓA ℓB} (H : WSig.Along h D D₁) {i : GEl D.I.code} {i₁ : GEl D₁.I.code}
    (r : HRel D.I.code.top D₁.I.code.top q h (K.refl q) (rs i.val h) i₁.val) :
    Cd.eq (gWSec D i).top.code (gWSec D₁ i₁).top.code q h (K.refl q) :=
  gWU_along H (((HRel.mono (gResEl_hrel (K.refl p) i).symm q h).trans r).trans (gResEl_hrel (K.refl q) i₁)).2

/-- The restricted index and the cast of its transport along the composite are related. -/
theorem gResR_hrel {A : GU X p ℓI} {q s : K.P} (h : K.le q p) (h' : K.le s q) (x : GEl (A.code.res h)) :
    HRel (A.code.res (K.trans h' h)).top (A.code.res (K.trans h' h)).top s (K.refl s) (K.refl s)
      (gResEl h' x).val (gResEl (K.refl s) (resR (glueCore X) (A := A) h h' x)).val :=
  (HRel.coe X.am (Cd.ok_refl _ (A.code.sec s (K.trans h' h)).ok _ _) (gResEl h' x).el).trans
    (gResEl_hrel (K.refl s) (resR (glueCore X) (A := A) h h' x))

/-- The naturality of the family of the indexed W-types, on the codes of the universe. -/
theorem gW_nat_aux (D : WSig (glueCore X) p ℓI ℓA ℓB) {q s : K.P} (h : K.le q p) (h' : K.le s q)
    (x : GEl (D.I.code.res h)) :
    Cd.eq (gWU (D.sub (K.trans h' h)) (gResEl h' x).val).code
      (gWU (D.sub (K.trans h' h)) (gResEl (K.refl s) (resR (glueCore X) (A := D.I) h h' x)).val).code s
      (K.refl s) (K.refl s) :=
  Cd.iwc_congr (wI_ok (D.sub (K.trans h' h))) (wCd_ok (D.sub (K.trans h' h))) X.am
    (gResR_hrel (A := D.I) h h' x).2

/-- **The Kripke family of the indexed W-types of a signature**, as required by `WFormer.w`: at an index of a
later stage, the section of the restricted signature. Only `1 ≤ ℓW` is used of the levels. -/
def gW {ℓW : Nat} (lv : WLevel ℓI ℓA ℓB ℓW) (D : WSig (glueCore X) p ℓI ℓA ℓB) :
    KripkeFamily (glueCore X) D.I ℓW where
  fam := fun {_} h i => GU.ofCode lv.2.2.2 (gWSec (D.sub h) i)
  resp := fun {_} h {_ _} r => gWSec_congr (D.sub h) r (K.refl _)
  nat := fun {_ _} h h' x => gW_nat_aux D h h' x

variable {ℓW : Nat} (lv : WLevel ℓI ℓA ℓB ℓW) (D : WSig (glueCore X) p ℓI ℓA ℓB)

/-- The value of the family: the section of the restricted signature. -/
theorem gW_fam_code {q : K.P} (h : K.le q p) (i : GEl (D.I.code.res h)) :
    ((gW lv D).fam h i).code = gWSec (D.sub h) i :=
  rfl

/-- **The code at the stage of the value of the family**: the indexed W-type of the universe for the translation
of the restricted signature, at the cast of the index along the identity. -/
theorem gW_fam_top {q : K.P} (h : K.le q p) (i : GEl (D.I.code.res h)) :
    ((gW lv D).fam h i).code.top = gWU (D.sub h) (gResEl (K.refl q) i).val :=
  rfl

/-- The code of the universe of the value of the family. -/
theorem gW_fam_cd {q : K.P} (h : K.le q p) (i : GEl (D.I.code.res h)) :
    ((gW lv D).fam h i).code.top.code = Cd.iwc (wIdx (D.sub h)) (gResEl (K.refl q) i).val :=
  rfl

/-- The local values of the value of the family: they do not depend on the index. -/
theorem gW_fam_L {q : K.P} (h : K.le q p) (i : GEl (D.I.code.res h)) :
    ((gW lv D).fam h i).code.top.L = Cd.IWL (wPosEl (D.sub h)) (wShape (D.sub h)) (wPos (D.sub h)) :=
  rfl

/-- **The elements of the value of the family** are the elements of the indexed W-type of the universe at every
raw index that is related to the index. -/
theorem gW_el_iff {q : K.P} (h : K.le q p) (i : GEl (D.I.code.res h))
    {j : Sec.{v, u} (D.I.code.res h).top.L q (K.refl q)}
    (r : Cd.rel (D.I.code.res h).top.code (D.I.code.res h).top.code q (K.refl q) (K.refl q) i.val j)
    (w : Sec.{v, u} (Cd.IWL (wPosEl (D.sub h)) (wShape (D.sub h)) (wPos (D.sub h))) q (K.refl q)) :
    Cd.el ((gW lv D).fam h i).code.top.code q (K.refl q) w ↔ Cd.el (Cd.iwc (wIdx (D.sub h)) j) q (K.refl q) w :=
  have o := (D.I.code.res h).top.ok
  have r' : Cd.rel (D.I.code.res h).top.code (D.I.code.res h).top.code q (K.refl q) (K.refl q)
      (gResEl (K.refl q) i).val j :=
    Cd.rel_trans _ _ _ (Cd.ok_refl _ o _ _) (Cd.ok_refl _ o _ _) (Cd.rel_symm _ _ (gResEl_refl_rel i)) r
  ⟨fun H => Cd.el_iwc_of_rel (wI_ok (D.sub h)) (wCd_ok (D.sub h)) r' H,
    fun H => Cd.el_iwc_of_rel (wI_ok (D.sub h)) (wCd_ok (D.sub h)) (Cd.rel_symm _ _ r') H⟩

/-- An element of the indexed W-type of the universe at a raw index related to `i`, as an element of the value of
the family at `i`. The raw element is the same. -/
def gWEl {q : K.P} (h : K.le q p) (i : GEl (D.I.code.res h))
    {j : Sec.{v, u} (D.I.code.res h).top.L q (K.refl q)}
    (r : Cd.rel (D.I.code.res h).top.code (D.I.code.res h).top.code q (K.refl q) (K.refl q) i.val j)
    (w : Sec.{v, u} (Cd.IWL (wPosEl (D.sub h)) (wShape (D.sub h)) (wPos (D.sub h))) q (K.refl q))
    (hw : Cd.el (Cd.iwc (wIdx (D.sub h)) j) q (K.refl q) w) : GEl ((gW lv D).fam h i).code :=
  ⟨w, (gW_el_iff lv D h i r w).2 hw⟩

theorem gWEl_val {q : K.P} (h : K.le q p) (i : GEl (D.I.code.res h))
    {j : Sec.{v, u} (D.I.code.res h).top.L q (K.refl q)}
    (r : Cd.rel (D.I.code.res h).top.code (D.I.code.res h).top.code q (K.refl q) (K.refl q) i.val j)
    (w : Sec.{v, u} (Cd.IWL (wPosEl (D.sub h)) (wShape (D.sub h)) (wPos (D.sub h))) q (K.refl q))
    (hw : Cd.el (Cd.iwc (wIdx (D.sub h)) j) q (K.refl q) w) : (gWEl lv D h i r w hw).val = w :=
  rfl

/-- The raw element of an element of the value of the family, with the type of the local values of the indexed
W-type of the universe. -/
abbrev GEl.wv {q : K.P} {h : K.le q p} {i : GEl (D.I.code.res h)} (x : GEl ((gW lv D).fam h i).code) :
    Sec.{v, u} (Cd.IWL (wPosEl (D.sub h)) (wShape (D.sub h)) (wPos (D.sub h))) q (K.refl q) :=
  x.val

/-- An element of the value of the family at `i` is an element of the indexed W-type of the universe at the raw
index `i.val`. -/
theorem gW_el {q : K.P} {h : K.le q p} {i : GEl (D.I.code.res h)} (x : GEl ((gW lv D).fam h i).code) :
    Cd.el (Cd.iwc (wIdx (D.sub h)) i.val) q (K.refl q) (GEl.wv lv D x) :=
  (gW_el_iff lv D h i (Cd.el_rel _ i.el) x.val).1 x.el

/-- **The values of the family at two stages, at indices related below, are equal codes** (`fam_eq` for `gW`). -/
theorem gW_fam_eq {s t : K.P} (hs : K.le s p) (kt : K.le t s) (i : GEl (D.I.code.res hs))
    (i' : GEl (D.I.code.res (K.trans kt hs)))
    (r : HRel (D.I.code.res hs).top (D.I.code.res (K.trans kt hs)).top t kt (K.refl t) (rs i.val kt) i'.val) :
    Cd.eq ((gW lv D).fam hs i).code.top.code ((gW lv D).fam (K.trans kt hs) i').code.top.code t kt (K.refl t) :=
  fam_eq (gW lv D) hs (K.trans kt hs) kt i i' r

/-- **The indexed W-type of the restricted signature at a stage `q`, at a raw index, is equal at a later stage to
the value of the family there**, at an index related to the raw index. The subtrees of a node at `q` are elements
of the values of the family at the later stages; they are elements of the code at `q` along this equality. -/
theorem gW_stage_eq {q s : K.P} (h : K.le q p) (h' : K.le s q)
    (j : Sec.{v, u} (D.I.code.res h).top.L q (K.refl q)) (i' : GEl (D.I.code.res (K.trans h' h)))
    (r : HRel (D.I.code.res h).top (D.I.code.res (K.trans h' h)).top s h' (K.refl s) (rs j h') i'.val) :
    Cd.eq (gWU (D.sub h) j).code ((gW lv D).fam (K.trans h' h) i').code.top.code s h' (K.refl s) :=
  gWU_along (D.sub_along h h') (r.trans (gResEl_hrel (K.refl s) i')).2

end Family

/-! ## The clause `w_along` -/

section WAlong

variable {p q : K.P} {ℓI ℓA ℓB ℓW : Nat}

/-- **The clause `WFormer.w_along`**: the families of two signatures related along an arrow are related along the
arrow. -/
theorem gW_along (h : K.le q p) (lv : WLevel ℓI ℓA ℓB ℓW) {D : WSig (glueCore X) p ℓI ℓA ℓB}
    {D₁ : WSig (glueCore X) q ℓI ℓA ℓB} (H : WSig.Along h D D₁) :
    FamilyAlong (glueCore X) h (gW lv D) (gW lv D₁) :=
  fun {_} h' y y₁ r => gWSec_along (H.sub h')
    ((related_iff (A := D.I.res (K.trans h' h)) (B := D₁.I.res h') y y₁).1 r)

/-- The restriction of the family is the family of the restricted signature (`KripkeFamily.sub`), by
definition. -/
theorem gW_sub (lv : WLevel ℓI ℓA ℓB ℓW) (D : WSig (glueCore X) p ℓI ℓA ℓB) (h : K.le q p) :
    (gW lv D).sub h = gW lv (D.sub h) :=
  rfl

end WAlong

/-
What is missing for `FullW (glueCore X)` (other files):
* `WFormer.sup`, `sup_res`, `sup_along` (`Cd.isup` on `wIdx (D.sub h)`, with `gWEl` and `Cd.isup_el`).
* `FullW.elim`, `elim_res`, `elim_sup`, `elim_along` (`Cd.iwelim` on `wIdx (D.sub h)`).
The clauses `w` and `w_along` of `WFormer` are `gW` and `gW_along`; the class has no `w_res` clause: the
restriction of the family is in the fields `resp` and `nat` of `gW`.
-/

end SheafModel
