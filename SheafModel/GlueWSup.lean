/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.GlueWSig
import Sheaf.Glue.WElim
import Sheaf.Glue.IndexedWElim

/-!
# Indexed W-types in the sheaf model: the node

The family `gW lv D` of the indexed W-types of a signature `D` (`SheafModel/GlueWSig.lean`) has, at an index of a
later stage `q`, the indexed W-type of the universe for the translation of the restricted signature `D.sub h`. The
trees of these codes at different stages have different types. This file passes to the trees of the signature `D`
itself, at the later stages, along the equality of the W-types of `D` and `D.sub h`:

* `Cd.w_transR`, `Cd.NR_of_SR_het`, `Cd.wsup_rel_het`: two nodes of two equal W-types of the universe with related
  shapes and related sections of subtrees at related positions are related; `Cd.iwc_rel_iff_res`: two elements of
  two indexed W-types with equal codes are related exactly when their trees are.
* `WModel.tr x`: the tree, a tree of `D` at the stage of `x`, of an element `x` of the family; `WModel.ofTr`: the
  element of a well-indexed tree; `WModel.tr_rel_iff`: two elements, of two signatures, at two stages, are related
  exactly when their trees are.
* `WModel.sup`: the node, with `WModel.sup_tr` (its tree is the node of the universe), `WModel.sup_res`,
  `WModel.sup_along`.
* `glueWFormer X : WFormer (glueCore X)`.
-/

set_option autoImplicit false

universe v u

/-! ## Nodes and elements of two equal W-types of the universe -/

namespace Sheaf.Glue

open Sheaf

variable {K : BasePreorder.{v}} [Topology K] {Bs : Base.{v, u} K} [Base.Strict Bs]

namespace Cd

section HetNode

variable {p p' : K.P} {L : ∀ q, K.le q p → Type (max v u)} {L' : ∀ q, K.le q p' → Type (max v u)}
  {D : ∀ q (h : K.le q p), Sec.{v, u} L q h → Prop}
  {M : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h), D q h x → ∀ s, K.le s q → Type (max v u)}
  {E : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h) (d : D q h x) s (k : K.le s q),
    Sec.{v, u} (M q h x d) s k → Prop}
  {D' : ∀ q (h : K.le q p'), Sec.{v, u} L' q h → Prop}
  {M' : ∀ q (h : K.le q p') (x : Sec.{v, u} L' q h), D' q h x → ∀ s, K.le s q → Type (max v u)}
  {E' : ∀ q (h : K.le q p') (x : Sec.{v, u} L' q h) (d : D' q h x) s (k : K.le s q),
    Sec.{v, u} (M' q h x d) s k → Prop}
  {a : Cd Bs p L} {b : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h) (d : D q h x), Cd Bs q (M q h x d)}
  {a' : Cd Bs p' L'} {b' : ∀ q (h : K.le q p') (x : Sec.{v, u} L' q h) (d : D' q h x), Cd Bs q (M' q h x d)}

omit [Base.Strict Bs] in
/-- The converse of the relation of the trees of two W-types is the relation of the trees in the other order. -/
theorem NR_flip {s : K.P} {hs : K.le s p} (τ : Tr L D M E s hs) {s' : K.P} {hs' : K.le s' p'}
    (τ' : Tr L' D' M' E' s' hs') (t : K.P) (kt : K.le t s) (kt' : K.le t s')
    (H : NR (WA a a') (WB b b') τ τ' t kt kt') : NR (WA a' a) (WB b' b) τ' τ t kt' kt :=
  NR_imp (RA := (WA a a').conv) (RB := (WB b b').conv) (fun _ _ _ _ _ r => rel_symm _ _ r)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ r => rel_symm _ _ r) τ' τ t kt' kt (NR_conv (WA a a') (WB b b') τ τ' t kt kt' H)

variable {q : K.P} {h : K.le q p} {h' : K.le q p'}

/-- The relation of the trees of two equal W-types composes with the relation of the trees of the second, below
the stage of the equality. -/
theorem w_transR (o' : Ok (.w D' a' b' E')) (e : eq (.w D a b E) (.w D' a' b' E') q h h') {s₁ : K.P}
    {hs₁ : K.le s₁ p} (τ₁ : Tr L D M E s₁ hs₁) {s₂ : K.P} {hs₂ : K.le s₂ p'} (τ₂ : Tr L' D' M' E' s₂ hs₂)
    {s₃ : K.P} {hs₃ : K.le s₃ p'} (τ₃ : Tr L' D' M' E' s₃ hs₃) (t : K.P) (k₁ : K.le t s₁) (k₂ : K.le t s₂)
    (k₃ : K.le t s₃) (kt : K.le t q) (n : NR (WA a a') (WB b b') τ₁ τ₂ t k₁ k₂)
    (n' : NR (WA a' a') (WB b' b') τ₂ τ₃ t k₂ k₃) : NR (WA a a') (WB b b') τ₁ τ₃ t k₁ k₃ :=
  NR_flip τ₃ τ₁ t k₃ k₁ (w_transL (h := h') (h' := h) o' (eq_symm _ _ e) τ₃ τ₂ τ₁ t k₃ k₂ k₁ kt
    ((w_per o' q).symm τ₂ τ₃ t k₂ k₃ kt n') (NR_flip τ₁ τ₂ t k₁ k₂ n))

/-- For two elements of two equal W-types whose restrictions to `t` are related, the trees at any two stages are
related below `t`. The heterogeneous version of `NR_of_SR`. -/
theorem NR_of_SR_het (o : Ok (.w D a b E)) (o' : Ok (.w D' a' b' E'))
    (e : eq (.w D a b E) (.w D' a' b' E') q h h') {A B : K.P} {hA : K.le A p} {hB : K.le B p'}
    {z : Sec.{v, u} (Tr L D M E) A hA} {z' : Sec.{v, u} (Tr L' D' M' E') B hB} (hz : el (.w D a b E) A hA z)
    (hz' : el (.w D' a' b' E') B hB z') {t : K.P} (ka : K.le t A) (kb : K.le t B) (hq : K.le t q)
    (H : rel (.w D a b E) (.w D' a' b' E') t (K.trans ka hA) (K.trans kb hB) (rs z ka) (rs z' kb))
    (a₁ : K.P) (ka₁ : K.le a₁ A) (b₁ : K.P) (kb₁ : K.le b₁ B) (t' : K.P) (k : K.le t' a₁) (k' : K.le t' b₁)
    (kt : K.le t' t) : NR (WA a a') (WB b b') (z a₁ ka₁) (z' b₁ kb₁) t' k k' := by
  have hzS : elS (WA a a) (WB b b) A hA z := hz
  have hzS' : elS (WA a' a') (WB b' b') B hB z' := hz'
  have HS : SR (WA a a') (WB b b') t (K.trans ka hA) (K.trans kb hB) (rs z ka) (rs z' kb) := H
  refine NR_loc _ _ _ _ _ _ _ (Loc.mono (fun t₁ k₁ G => ?_) (Loc.res HS t' kt))
  have h₁ : K.le t₁ q := K.trans k₁ (K.trans kt hq)
  have n1 := (hzS a₁ ka₁).2 t₁ (K.trans k₁ k)
  have n2 := (G t₁ (K.refl t₁)).1
  have n3 := (w_per o' q).symm _ _ _ _ _ h₁ ((hzS' b₁ kb₁).2 t₁ (K.trans k₁ k'))
  exact w_transR o' e _ _ _ _ _ _ _ h₁ (w_transL (h := h) (h' := h') o e _ _ _ _ _ _ _ h₁ n1 n2) n3

/-- **Two nodes of two equal W-types are related**, when their shapes are related and their sections of subtrees
are elements and are related at related positions. The heterogeneous version of `Cd.wsup_rel`. -/
theorem wsup_rel_het (o : Ok (.w D a b E)) (o' : Ok (.w D' a' b' E'))
    (e : eq (.w D a b E) (.w D' a' b' E') q h h') {q₁ : K.P} (hq : K.le q₁ q) (x : Sec.{v, u} L q₁ (K.trans hq h))
    (hx : el a q₁ (K.trans hq h) x) (F : WFam o x hx) (x' : Sec.{v, u} L' q₁ (K.trans hq h'))
    (hx' : el a' q₁ (K.trans hq h') x') (F' : WFam o' x' hx')
    (hF : ∀ s k u ku y e, el (.w D a b E) u (K.trans ku (K.trans k (K.trans hq h))) (F s k u ku y e))
    (hF' : ∀ s k u ku y e, el (.w D' a' b' E') u (K.trans ku (K.trans k (K.trans hq h'))) (F' s k u ku y e))
    (r : rel a a' q₁ (K.trans hq h) (K.trans hq h') x x')
    (hc : ∀ s (k : K.le s q₁) u (ku : K.le u s) y e s' (k' : K.le s' q₁) u' (ku' : K.le u' s') y' e' w
        (kw : K.le w u) (kw' : K.le w u'),
      rel (b s (K.trans k (K.trans hq h)) (rs x k) (wdom o hx s k))
        (b' s' (K.trans k' (K.trans hq h')) (rs x' k') (wdom o' hx' s' k')) w (K.trans kw ku) (K.trans kw' ku')
        (rs y kw) (rs y' kw') →
      rel (.w D a b E) (.w D' a' b' E') w (K.trans kw (K.trans ku (K.trans k (K.trans hq h))))
        (K.trans kw' (K.trans ku' (K.trans k' (K.trans hq h')))) (rs (F s k u ku y e) kw)
        (rs (F' s' k' u' ku' y' e') kw')) :
    rel (.w D a b E) (.w D' a' b' E') q₁ (K.trans hq h) (K.trans hq h') (wsup o x hx F) (wsup o' x' hx' F') := by
  have key : ∀ s (k : K.le s q₁) s' (k' : K.le s' q₁) t (kt : K.le t s) (kt' : K.le t s'),
      NR (WA a a') (WB b b') (wsup o x hx F s k) (wsup o' x' hx' F' s' k') t kt kt' := fun s k s' k' t kt kt' =>
    Loc.unit fun u ku => ⟨rel_mono a a' q₁ _ _ x x' r u (K.trans (K.trans ku kt) k), fun w kw =>
      have hw : K.le w q := K.trans kw (K.trans ku (K.trans kt (K.trans k hq)))
      ⟨fun y y' e₁ e₁' rr => NR_of_SR_het o o' e (hF s k u _ y e₁) (hF' s' k' w _ y' e₁') kw (K.refl w) hw
          (hc s k u _ y e₁ s' k' w _ y' e₁' w kw (K.refl w) rr) u (K.refl u) w (K.refl w) w kw (K.refl w)
          (K.refl w),
        fun y y' e₁ e₁' rr => NR_of_SR_het o o' e (hF s k w _ y e₁) (hF' s' k' u _ y' e₁') (K.refl w) kw hw
          (hc s k w _ y e₁ s' k' u _ y' e₁' w (K.refl w) kw rr) w (K.refl w) u (K.refl u) w (K.refl w) kw
          (K.refl w)⟩⟩
  exact Loc.unit fun s k t kt => ⟨key s k t (K.trans kt k) t kt (K.refl t), key t (K.trans kt k) s k t (K.refl t) kt⟩

end HetNode

section HetIW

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
  {X : WIdx ι a b E} {X' : WIdx ι' a' b' E'}

/-- Two elements of two indexed W-types with equal codes are related when their trees are. -/
theorem iwc_rel_of_fst (S : Base.Amalg Bs) (oι : Ok ι) (oι' : Ok ι') (o : Ok (.w D a b E))
    (o' : Ok (.w D' a' b' E')) {j : Sec.{v, u} LI p (K.refl p)} {j' : Sec.{v, u} LI' p' (K.refl p')} {q : K.P}
    {h : K.le q p} {h' : K.le q p'} (E₀ : eq (iwc X j) (iwc X' j') q h h') {w : Sec.{v, u} (IWL E a b) q h}
    {w' : Sec.{v, u} (IWL E' a' b') q h'} (hw : el (iwc X j) q h w) (hw' : el (iwc X' j') q h' w')
    (r : rel (.w D a b E) (.w D' a' b' E') q h h' (w q (K.refl q)).1 (w' q (K.refl q)).1) :
    rel (iwc X j) (iwc X' j') q h h' w w' := by
  have ok := iwc_ok oι o (X := X) j
  have ok' := iwc_ok oι' o' (X := X') j'
  have c := coe_rel S ok ok' E₀ hw
  have hc := coe_el S ok ok' E₀ hw
  have f := sigma_rel_fst E₀ hw hc c
  have EW : eq (.w D a b E) (.w D' a' b' E') q h h' :=
    eq_loc (.w D a b E) (.w D' a' b' E') q h h' (Loc.mono (fun _ _ H => H.1) E₀)
  have r' := rel_trans _ _ _ (eq_symm _ _ EW) EW (rel_symm _ _ f) r
  have e1 := ipair_rel' o' hc (w' q (K.refl q)).2.1.down r' (el_iwc o' hw').1
  have e2 := (el_iwc o' hw').2
  exact rel_trans _ _ _ E₀ (ok_refl _ ok' q h') c
    (rel_trans _ _ _ (ok_refl _ ok' q h') (ok_refl _ ok' q h') e1 (rel_symm _ _ e2))

/-- **Two elements of two indexed W-types with equal codes, at two stages, are related below both exactly when
their trees are.** -/
theorem iwc_rel_iff_res (S : Base.Amalg Bs) (oι : Ok ι) (oι' : Ok ι') (o : Ok (.w D a b E))
    (o' : Ok (.w D' a' b' E')) {j : Sec.{v, u} LI p (K.refl p)} {j' : Sec.{v, u} LI' p' (K.refl p')} {s : K.P}
    {hs : K.le s p} {s' : K.P} {hs' : K.le s' p'} {w : Sec.{v, u} (IWL E a b) s hs}
    {w' : Sec.{v, u} (IWL E' a' b') s' hs'} (hw : el (iwc X j) s hs w) (hw' : el (iwc X' j') s' hs' w') {t : K.P}
    (kt : K.le t s) (kt' : K.le t s') (E₀ : eq (iwc X j) (iwc X' j') t (K.trans kt hs) (K.trans kt' hs')) :
    rel (iwc X j) (iwc X' j') t (K.trans kt hs) (K.trans kt' hs') (rs w kt) (rs w' kt') ↔
      rel (.w D a b E) (.w D' a' b' E') t (K.trans kt hs) (K.trans kt' hs') (rs (w s (K.refl s)).1 kt)
        (rs (w' s' (K.refl s')).1 kt') := by
  have EW : eq (.w D a b E) (.w D' a' b' E') t (K.trans kt hs) (K.trans kt' hs') :=
    eq_loc (.w D a b E) (.w D' a' b' E') t _ _ (Loc.mono (fun _ _ H => H.1) E₀)
  have a1 : rel (.w D a b E) (.w D a b E) t (K.trans kt hs) (K.trans kt hs) (rs (w s (K.refl s)).1 kt)
      (w t kt).1 := ((hw s (K.refl s)).2 t kt).1
  have a2 : rel (.w D' a' b' E') (.w D' a' b' E') t (K.trans kt' hs') (K.trans kt' hs')
      (rs (w' s' (K.refl s')).1 kt') (w' t kt').1 := ((hw' s' (K.refl s')).2 t kt').1
  have rf := ok_refl _ o t (K.trans kt hs)
  have rf' := ok_refl _ o' t (K.trans kt' hs')
  constructor
  · intro R
    have f := sigma_rel_fst E₀ (el_mono _ hw t kt) (el_mono _ hw' t kt') R
    exact rel_trans _ _ _ rf EW a1 (rel_trans _ _ _ EW rf' f (rel_symm _ _ a2))
  · intro R
    exact iwc_rel_of_fst S oι oι' o o' E₀ (el_mono _ hw t kt) (el_mono _ hw' t kt')
      (rel_trans _ _ _ rf EW (rel_symm _ _ a1) (rel_trans _ _ _ EW rf' R a2))

end HetIW

end Cd

end Sheaf.Glue

namespace SheafModel

namespace WModel

open Sheaf Sheaf.Glue

variable {K : BasePreorder.{v}} [Topology K] {X : Glue.Level.{v, u} K}

/-! ## Elements and families at two stages -/

section Gen

variable {p : K.P} {ℓ ℓ' : Nat} {A : GU X p ℓ}

/-- The restriction of an element of a restricted section is related to its transport along the composite. -/
theorem resR_hrel {q s : K.P} (h : K.le q p) (h' : K.le s q) (y : GEl (A.code.res h)) :
    HRel (A.code.res h).top (A.code.res (K.trans h' h)).top s h' (K.refl s) (rs y.val h')
      (resR (glueCore X) (A := A) h h' y).val :=
  have h1 : HRel ((A.code.res h).res h').top (A.code.res (K.trans h' h)).top s (K.refl s) (K.refl s)
      (gResEl h' y).val (resR (glueCore X) (A := A) h h' y).val :=
    HRel.coe X.am _ (gResEl h' y).el
  (gResEl_hrel h' y).trans h1

/-- The values of a Kripke family at two stages, at elements related below both, are equal there. -/
theorem fam_eq3 (B : KripkeFamily (glueCore X) A ℓ') {s s' t : K.P} (hs : K.le s p) (hs' : K.le s' p)
    (kt : K.le t s) (kt' : K.le t s') (y : GEl (A.code.res hs)) (y' : GEl (A.code.res hs'))
    (r : HRel (A.code.res hs).top (A.code.res hs').top t kt kt' (rs y.val kt) (rs y'.val kt')) :
    Cd.eq (B.fam hs y).code.top.code (B.fam hs' y').code.top.code t kt kt' :=
  Cd.eq_trans _ _ _ (fam_eq B hs (K.trans kt hs) kt y (gResEl kt y) (gResEl_hrel kt y))
    (Cd.eq_symm _ _ (fam_eq B hs' (K.trans kt hs) kt' y' (gResEl kt y) (r.symm.trans (gResEl_hrel kt y))))

end Gen

/-! ## The trees of the elements of the family -/

section Trees

variable {p : K.P} {ℓI ℓA ℓB : Nat} (D : WSig (glueCore X) p ℓI ℓA ℓB)

/-- The trees of the W-type of the translation of a signature. -/
abbrev WT : ∀ q, K.le q p → Type (max v u) :=
  Tr (wShL D) (wDom D) (fun s hs z d => (wPosU D s hs z d).L) (wPosEl D)

/-- The W-type of the translation of a signature, as a code of the universe. -/
def WU : UCode X.Bs p :=
  ⟨WT D, Cd.w (wDom D) (wShape D) (wPos D) (wPosEl D), wCd_ok D⟩

/-- The signature of the value of the family at a later stage, in the form in which it occurs in the code of the
value: the restriction of the restricted signature along the identity. It is the restricted signature by
definition, but the elaborator compares the two forms at a high cost, so the trees are stated with this one. -/
abbrev sg (D : WSig (glueCore X) p ℓI ℓA ℓB) {q : K.P} (h : K.le q p) : WSig (glueCore X) q ℓI ℓA ℓB :=
  (D.sub h).sub (K.refl q)

/-- A signature and its restriction are related along the arrow. -/
theorem along (D : WSig (glueCore X) p ℓI ℓA ℓB) {q : K.P} (h : K.le q p) : WSig.Along h D (sg D h) :=
  D.sub_along (K.refl p) h

/-- The W-types of a signature and of its restriction are equal. -/
theorem wEq {q : K.P} (h : K.le q p) : Cd.eq (WU D).code (WU (sg D h)).code q h (K.refl q) :=
  (along D h).w_eq

variable {ℓW : Nat} (lv : WLevel ℓI ℓA ℓB ℓW) in
/-- The elements of the value of the family are the elements of the indexed W-type of the universe, for the
signature `sg D h`, at every raw index that is related to the index. -/
theorem fam_el_iff {q : K.P} (h : K.le q p) (i : GEl (D.I.code.res h))
    {j : Sec.{v, u} (D.I.code.res h).top.L q (K.refl q)}
    (r : Cd.rel (D.I.code.res h).top.code (D.I.code.res h).top.code q (K.refl q) (K.refl q) i.val j)
    (w : Sec.{v, u} ((gW lv D).fam h i).code.top.L q (K.refl q)) :
    Cd.el ((gW lv D).fam h i).code.top.code q (K.refl q) w ↔ Cd.el (Cd.iwc (wIdx (sg D h)) j) q (K.refl q) w :=
  have o := (D.I.code.res h).top.ok
  have r' : Cd.rel (D.I.code.res h).top.code (D.I.code.res h).top.code q (K.refl q) (K.refl q)
      (gResEl (K.refl q) i).val j :=
    Cd.rel_trans _ _ _ (Cd.ok_refl _ o _ _) (Cd.ok_refl _ o _ _) (Cd.rel_symm _ _ (gResEl_refl_rel i)) r
  ⟨fun H => Cd.el_iwc_of_rel (wI_ok (sg D h)) (wCd_ok (sg D h)) r' H,
    fun H => Cd.el_iwc_of_rel (wI_ok (sg D h)) (wCd_ok (sg D h)) (Cd.rel_symm _ _ r') H⟩

variable {D} {ℓW : Nat} {lv : WLevel ℓI ℓA ℓB ℓW} {q : K.P} {h : K.le q p} {i : GEl (D.I.code.res h)}

/-- The tree at its stage of an element of the family, a tree of the restricted signature. -/
def topTr (x : GEl ((gW lv D).fam h i).code) : Sec.{v, u} (WT (sg D h)) q (K.refl q) :=
  (x.val q (K.refl q)).1

theorem topTr_el (x : GEl ((gW lv D).fam h i).code) : Cd.el (WU (sg D h)).code q (K.refl q) (topTr x) :=
  (x.val q (K.refl q)).2.1.down

theorem topTr_wis (x : GEl ((gW lv D).fam h i).code) : Cd.WIS (wIdx (sg D h)) (topTr x) i.val :=
  (Cd.el_iwc (wCd_ok (sg D h)) ((fam_el_iff D lv h i (Cd.el_rel _ i.el) x.val).1 x.el)).1

/-- **The tree of an element of the family**, a tree of the signature at the stage of the element: the cast of
its tree of the restricted signature. -/
def tr (x : GEl ((gW lv D).fam h i).code) : Sec.{v, u} (WT D) q h :=
  Cd.coe X.am (WU (sg D h)).ok (WU D).ok (Cd.eq_symm _ _ (wEq D h)) (topTr x) (topTr_el x)

theorem tr_el (x : GEl ((gW lv D).fam h i).code) : Cd.el (WU D).code q h (tr x) :=
  Cd.coe_el X.am (WU (sg D h)).ok (WU D).ok (Cd.eq_symm _ _ (wEq D h)) (topTr_el x)

theorem tr_hrel (x : GEl ((gW lv D).fam h i).code) :
    HRel (WU (sg D h)) (WU D) q (K.refl q) h (topTr x) (tr x) :=
  HRel.coe X.am (Cd.eq_symm _ _ (wEq D h)) (topTr_el x)

/-- The tree of an element of the family at an index is well-indexed at the index. -/
theorem tr_wis (x : GEl ((gW lv D).fam h i).code) : Cd.WIS (wIdx D) (tr x) i.raw :=
  (along D h).wis_symm (k := K.refl q) (tr_el x) (tr_hrel x).symm.2 i.raw_hrel.symm.2 (topTr_wis x)

variable (lv) in
/-- **The element of the family of a well-indexed tree of the signature**: the pair at the cast of the tree. -/
def ofTr (h : K.le q p) (i : GEl (D.I.code.res h)) (z : Sec.{v, u} (WT D) q h) (hz : Cd.el (WU D).code q h z)
    {j : Sec.{v, u} D.I.code.top.L q h} (H : Cd.WIS (wIdx D) z j)
    (rj : Cd.rel D.I.code.top.code (D.I.code.res h).top.code q h (K.refl q) j i.val) :
    GEl ((gW lv D).fam h i).code :=
  ⟨Cd.ipair (Cd.coe X.am (WU D).ok (WU (sg D h)).ok (wEq D h) z hz)
      (Cd.coe_el X.am (WU D).ok (WU (sg D h)).ok (wEq D h) hz),
    (fam_el_iff D lv h i (Cd.el_rel _ i.el) _).2
      ((Cd.el_ipair (X := wIdx (sg D h)) i.val _ _).2
        ((along D h).wis (k := K.refl q) (Cd.coe_el X.am (WU D).ok (WU (sg D h)).ok (wEq D h) hz)
          (Cd.coe_rel X.am (WU D).ok (WU (sg D h)).ok (wEq D h) hz) rj H))⟩

/-- The tree of the element of a tree is related to the tree. -/
theorem tr_ofTr (z : Sec.{v, u} (WT D) q h) (hz : Cd.el (WU D).code q h z)
    {j : Sec.{v, u} D.I.code.top.L q h} (H : Cd.WIS (wIdx D) z j)
    (rj : Cd.rel D.I.code.top.code (D.I.code.res h).top.code q h (K.refl q) j i.val) :
    HRel (WU D) (WU D) q h h (tr (ofTr lv h i z hz H rj)) z :=
  have c : HRel (WU D) (WU (sg D h)) q h (K.refl q) z (topTr (ofTr lv h i z hz H rj)) :=
    HRel.coe X.am (wEq D h) hz
  (tr_hrel (ofTr lv h i z hz H rj)).symm.trans c.symm

end Trees

section TrRel

variable {p p' : K.P} {ℓI ℓA ℓB ℓW : Nat} {lv : WLevel ℓI ℓA ℓB ℓW} {D : WSig (glueCore X) p ℓI ℓA ℓB}
  {D' : WSig (glueCore X) p' ℓI ℓA ℓB} {s : K.P} {hs : K.le s p} {i : GEl (D.I.code.res hs)} {s' : K.P}
  {hs' : K.le s' p'} {i' : GEl (D'.I.code.res hs')}

/-- Two elements of the families of two signatures, at two stages, are related below both exactly when their
trees of the restricted signatures are: the common part of `tr_of_hrel` and `hrel_of_tr`. -/
theorem top_rel_iff (x : GEl ((gW lv D).fam hs i).code) (x' : GEl ((gW lv D').fam hs' i').code) {t : K.P}
    (kt : K.le t s) (kt' : K.le t s')
    (E₀ : Cd.eq ((gW lv D).fam hs i).code.top.code ((gW lv D').fam hs' i').code.top.code t kt kt') :
    Cd.rel ((gW lv D).fam hs i).code.top.code ((gW lv D').fam hs' i').code.top.code t kt kt' (rs x.val kt)
        (rs x'.val kt') ↔
      Cd.rel (WU (sg D hs)).code (WU (sg D' hs')).code t kt kt' (rs (topTr x) kt) (rs (topTr x') kt') :=
  Cd.iwc_rel_iff_res X.am (wI_ok (sg D hs)) (wI_ok (sg D' hs')) (wCd_ok (sg D hs)) (wCd_ok (sg D' hs'))
    (X := wIdx (sg D hs)) (X' := wIdx (sg D' hs')) (j := (gResEl (K.refl s) i).val)
    (j' := (gResEl (K.refl s') i').val) (s := s) (hs := K.refl s) (s' := s') (hs' := K.refl s')
    (w := x.val) (w' := x'.val) x.el x'.el kt kt' E₀

/-- The equality of the W-types of two restricted signatures, from the equality of two values of the families. -/
theorem top_eq {t : K.P} (kt : K.le t s) (kt' : K.le t s')
    (E₀ : Cd.eq ((gW lv D).fam hs i).code.top.code ((gW lv D').fam hs' i').code.top.code t kt kt') :
    Cd.eq (WU (sg D hs)).code (WU (sg D' hs')).code t kt kt' :=
  Cd.eq_loc (WU (sg D hs)).code (WU (sg D' hs')).code t kt kt' (Loc.mono (fun _ _ H => H.1) E₀)

/-- **The trees of two related elements are related.** -/
theorem tr_of_hrel (x : GEl ((gW lv D).fam hs i).code) (x' : GEl ((gW lv D').fam hs' i').code) {t : K.P}
    (kt : K.le t s) (kt' : K.le t s')
    (R : HRel ((gW lv D).fam hs i).code.top ((gW lv D').fam hs' i').code.top t kt kt' (rs x.val kt)
      (rs x'.val kt')) :
    HRel (WU D) (WU D') t (K.trans kt hs) (K.trans kt' hs') (rs (tr x) kt) (rs (tr x') kt') :=
  have m : HRel (WU (sg D hs)) (WU (sg D' hs')) t kt kt' (rs (topTr x) kt) (rs (topTr x') kt') :=
    ⟨top_eq kt kt' R.1, (top_rel_iff x x' kt kt' R.1).1 R.2⟩
  (((tr_hrel x).symm.mono t kt).trans m).trans ((tr_hrel x').mono t kt')

/-- **Two elements whose trees are related are related**, when the values of the families are equal codes. -/
theorem hrel_of_tr (x : GEl ((gW lv D).fam hs i).code) (x' : GEl ((gW lv D').fam hs' i').code) {t : K.P}
    (kt : K.le t s) (kt' : K.le t s')
    (E₀ : Cd.eq ((gW lv D).fam hs i).code.top.code ((gW lv D').fam hs' i').code.top.code t kt kt')
    (R : HRel (WU D) (WU D') t (K.trans kt hs) (K.trans kt' hs') (rs (tr x) kt) (rs (tr x') kt')) :
    HRel ((gW lv D).fam hs i).code.top ((gW lv D').fam hs' i').code.top t kt kt' (rs x.val kt) (rs x'.val kt') :=
  have m : HRel (WU (sg D hs)) (WU (sg D' hs')) t kt kt' (rs (topTr x) kt) (rs (topTr x') kt') :=
    (((tr_hrel x).mono t kt).trans R).trans ((tr_hrel x').symm.mono t kt')
  ⟨E₀, (top_rel_iff x x' kt kt' E₀).2 m.2⟩

end TrRel

/-! ## Relations of the class and relations of the codes -/

section Bridge

variable {q s : K.P} {ℓ : Nat}

theorem toRel {A B : GU X q ℓ} {x : GEl A.code} {y : GEl B.code}
    (r : HRel A.code.top B.code.top q (K.refl q) (K.refl q) x.val y.val) :
    Related (glueSetoid X q) (A := A) (B := B) x y :=
  (related_iff x y).2 r

theorem ofRel {A B : GU X q ℓ} {x : GEl A.code} {y : GEl B.code}
    (r : Related (glueSetoid X q) (A := A) (B := B) x y) :
    HRel A.code.top B.code.top q (K.refl q) (K.refl q) x.val y.val :=
  (related_iff x y).1 r

theorem toAlong {h' : K.le s q} {A : GU X q ℓ} {A₁ : GU X s ℓ} {x : GEl A.code} {x₁ : GEl A₁.code}
    (r : HRel A.code.top A₁.code.top s h' (K.refl s) (rs x.val h') x₁.val) :
    Related (glueSetoid X s) (A := A.res h') (B := A₁) (gResEl h' x) x₁ :=
  (elAlong_iff h' x x₁).2 r

theorem ofAlong {h' : K.le s q} {A : GU X q ℓ} {A₁ : GU X s ℓ} {x : GEl A.code} {x₁ : GEl A₁.code}
    (r : Related (glueSetoid X s) (A := A.res h') (B := A₁) (gResEl h' x) x₁) :
    HRel A.code.top A₁.code.top s h' (K.refl s) (rs x.val h') x₁.val :=
  (elAlong_iff h' x x₁).1 r

end Bridge

/-! ## Raw shapes and the arguments of the signature -/

section Shapes

variable {p : K.P} {ℓI ℓA ℓB : Nat} (D : WSig (glueCore X) p ℓI ℓA ℓB)

/-- The restriction of a shape is related to its transport. -/
theorem resA_hrel {q s : K.P} (h : K.le q p) (h' : K.le s q) (i : GEl (D.I.code.res h))
    (a : GEl (D.A.fam h i).code) :
    HRel (D.A.fam h i).code.top (D.A.fam (K.trans h' h) (resR (glueCore X) (A := D.I) h h' i)).code.top s h'
      (K.refl s) (rs a.val h') (D.resA h h' i a).val :=
  have h1 : HRel ((D.A.fam h i).code.res h').top
      (D.A.fam (K.trans h' h) (resR (glueCore X) (A := D.I) h h' i)).code.top s (K.refl s) (K.refl s)
      (gResEl h' a).val (D.resA h h' i a).val :=
    HRel.coe X.am _ (gResEl h' a).el
  (gResEl_hrel h' a).trans h1

/-- **Two raw shapes at two stages are related below both when their indices and their shapes are.** -/
theorem sh_rel_of {s s' t : K.P} {hs : K.le s p} {hs' : K.le s' p} {z : Sec.{v, u} (wShL D) s hs}
    {z' : Sec.{v, u} (wShL D) s' hs'} (d : wDom D s hs z) (d' : wDom D s' hs' z') (kt : K.le t s)
    (kt' : K.le t s')
    (rI : HRel (D.I.code.res hs).top (D.I.code.res hs').top t kt kt' (rs (shI D hs z).val kt)
      (rs (shI D hs' z').val kt'))
    (rA : HRel (D.A.fam hs (shI D hs z)).code.top (D.A.fam hs' (shI D hs' z')).code.top t kt kt'
      (rs (shA D hs z d).val kt) (rs (shA D hs' z' d').val kt')) :
    Cd.rel (wShape D) (wShape D) t (K.trans kt hs) (K.trans kt' hs') (rs z kt) (rs z' kt') := by
  have dt : wDom D t (K.trans kt hs) (rs z kt) := Cd.el_mono _ d t kt
  have dt' : wDom D t (K.trans kt' hs') (rs z' kt') := Cd.el_mono _ d' t kt'
  have m : HRel D.I.code.top D.I.code.top t (K.trans kt hs) (K.trans kt' hs') (rs (Cd.sfst z) kt)
      (rs (Cd.sfst z') kt') :=
    (((GEl.ofRaw_hrel D.I.code hs (Cd.sfst z) (Cd.sfst_dom z)).mono t kt).trans rI).trans
      ((GEl.ofRaw_hrel D.I.code hs' (Cd.sfst z') (Cd.sfst_dom z')).symm.mono t kt')
  have r₁ : Cd.rel D.I.code.top.code D.I.code.top.code t (K.trans kt hs) (K.trans kt' hs') (Cd.sfst (rs z kt))
      (Cd.sfst (rs z' kt')) :=
    Cd.rel_trans_self (wI_ok D) (Cd.rel_symm _ _ (Cd.sfst_res d t kt))
      (Cd.rel_trans_self (wI_ok D) m.2 (Cd.sfst_res d' t kt'))
  have h1 : HRel (famU D.A s hs (Cd.sfst z) (Cd.sfst_dom z))
      (famU D.A t (K.trans kt hs) (Cd.sfst (rs z kt)) (Cd.sfst_dom (rs z kt))) t kt (K.refl t)
      (rs (Cd.ssnd z) kt) (Cd.ssnd (rs z kt)) :=
    ⟨fam_coh D.A s hs (Cd.sfst z) (Cd.sfst_dom z) t kt (Cd.sfst (rs z kt)) (Cd.sfst_dom (rs z kt))
      (Cd.sfst_res d t kt), Cd.ssnd_res d t kt⟩
  have h1' : HRel (famU D.A s' hs' (Cd.sfst z') (Cd.sfst_dom z'))
      (famU D.A t (K.trans kt' hs') (Cd.sfst (rs z' kt')) (Cd.sfst_dom (rs z' kt'))) t kt' (K.refl t)
      (rs (Cd.ssnd z') kt') (Cd.ssnd (rs z' kt')) :=
    ⟨fam_coh D.A s' hs' (Cd.sfst z') (Cd.sfst_dom z') t kt' (Cd.sfst (rs z' kt')) (Cd.sfst_dom (rs z' kt'))
      (Cd.sfst_res d' t kt'), Cd.ssnd_res d' t kt'⟩
  have rA' : HRel (famU D.A s hs (Cd.sfst z) (Cd.sfst_dom z)) (famU D.A s' hs' (Cd.sfst z') (Cd.sfst_dom z')) t
      kt kt' (rs (Cd.ssnd z) kt) (rs (Cd.ssnd z') kt') := rA
  exact Cd.srel_intro (wShape_ok D) dt dt' r₁ ((h1.symm.trans (rA'.trans h1')).2)

/-- **A raw shape of the translated signature presents an index and a shape of the signature at a later stage**:
its index and its shape are related to them. -/
structure ShAt {s : K.P} (hs : K.le s p) (z : Sec.{v, u} (wShL D) s hs) (d : wDom D s hs z) {u : K.P}
    (ku : K.le u s) (i' : GEl (D.I.code.res (K.trans ku hs))) (a' : GEl (D.A.fam (K.trans ku hs) i').code) :
    Prop where
  I : HRel (D.I.code.res hs).top (D.I.code.res (K.trans ku hs)).top u ku (K.refl u) (rs (shI D hs z).val ku)
    i'.val
  A : HRel (D.A.fam hs (shI D hs z)).code.top (D.A.fam (K.trans ku hs) i').code.top u ku (K.refl u)
    (rs (shA D hs z d).val ku) a'.val

namespace ShAt

variable {D} {s : K.P} {hs : K.le s p} {z : Sec.{v, u} (wShL D) s hs} {d : wDom D s hs z} {u : K.P}
  {ku : K.le u s} {i' : GEl (D.I.code.res (K.trans ku hs))} {a' : GEl (D.A.fam (K.trans ku hs) i').code}
  (S : ShAt D hs z d ku i' a')

include S

/-- The code of the positions of the raw shape is the code of the positions of the signature. -/
theorem posEq : Cd.eq (wPos D s hs z d) (D.B (K.trans ku hs) i' a').code.top.code u ku (K.refl u) :=
  D.B_eq hs ku (shI D hs z) (shA D hs z d) i' a' S.I S.A

/-- A raw position as a position of the signature: the cast. -/
def pos (y : Sec.{v, u} (wPosU D s hs z d).L u ku) (e : Cd.el (wPos D s hs z d) u ku y) :
    GEl (D.B (K.trans ku hs) i' a').code :=
  ⟨Cd.coe X.am (wPosU D s hs z d).ok (D.B (K.trans ku hs) i' a').code.top.ok S.posEq y e,
    Cd.coe_el X.am (wPosU D s hs z d).ok (D.B (K.trans ku hs) i' a').code.top.ok S.posEq e⟩

theorem pos_hrel (y : Sec.{v, u} (wPosU D s hs z d).L u ku) (e : Cd.el (wPos D s hs z d) u ku y) :
    HRel (wPosU D s hs z d) (D.B (K.trans ku hs) i' a').code.top u ku (K.refl u) y (S.pos y e).val :=
  HRel.coe X.am S.posEq e

/-- A position of the signature as a raw position: the cast back. -/
def raw (b : GEl (D.B (K.trans ku hs) i' a').code) : Sec.{v, u} (wPosU D s hs z d).L u ku :=
  Cd.coe X.am (D.B (K.trans ku hs) i' a').code.top.ok (wPosU D s hs z d).ok (Cd.eq_symm _ _ S.posEq) b.val b.el

theorem raw_el (b : GEl (D.B (K.trans ku hs) i' a').code) : Cd.el (wPos D s hs z d) u ku (S.raw b) :=
  Cd.coe_el X.am (D.B (K.trans ku hs) i' a').code.top.ok (wPosU D s hs z d).ok (Cd.eq_symm _ _ S.posEq) b.el

theorem raw_hrel (b : GEl (D.B (K.trans ku hs) i' a').code) :
    HRel (D.B (K.trans ku hs) i' a').code.top (wPosU D s hs z d) u (K.refl u) ku b.val (S.raw b) :=
  HRel.coe X.am (Cd.eq_symm _ _ S.posEq) b.el

/-- The input index of a raw position is the index of the subtree at the position of the signature. -/
theorem inp (y : Sec.{v, u} (wPosU D s hs z d).L u ku) (e : Cd.el (wPos D s hs z d) u ku y) :
    HRel (D.I.code.res (K.trans ku hs)).top (D.I.code.res (K.trans ku hs)).top u (K.refl u) (K.refl u)
      (wInp D hs z d ku y e).val (D.src (K.trans ku hs) i' a' (S.pos y e)).val :=
  have rz := Cd.rel_mono _ _ s hs hs z z (Cd.el_rel _ d) u ku
  have ri := (shI_res D hs ku d (Cd.el_mono _ d u ku) rz).symm.trans S.I
  have ra := (shA_res D hs ku d (Cd.el_mono _ d u ku) rz).symm.trans S.A
  D.src_hrel (K.trans ku hs) (K.refl u) _ _ (wPosAt D hs z d ku y e) i' a' (S.pos y e) ri ra
    ((wPosAt_hrel D hs z d ku y e).symm.trans (S.pos_hrel y e))

/-- The presentation at a later stage, at the transports. -/
theorem res {w : K.P} (kw : K.le w u) :
    ShAt D hs z d (K.trans kw ku) (resR (glueCore X) (A := D.I) (K.trans ku hs) kw i')
      (D.resA (K.trans ku hs) kw i' a') :=
  ⟨(S.I.mono w kw).trans (resR_hrel (K.trans ku hs) kw i'),
    (S.A.mono w kw).trans (resA_hrel D (K.trans ku hs) kw i' a')⟩

omit S

/-- The presentation by the restriction of the raw shape. -/
theorem down {s' : K.P} {k : K.le s' s} {u : K.P} {ku' : K.le u s'}
    {i' : GEl (D.I.code.res (K.trans (K.trans ku' k) hs))}
    {a' : GEl (D.A.fam (K.trans (K.trans ku' k) hs) i').code} (S : ShAt D hs z d (K.trans ku' k) i' a') :
    ShAt D (K.trans k hs) (rs z k) (Cd.el_mono _ d s' k) ku' i' a' :=
  have rz := Cd.rel_mono _ _ s hs hs z z (Cd.el_rel _ d) s' k
  ⟨((shI_res D hs k d (Cd.el_mono _ d s' k) rz).symm.mono u ku').trans S.I,
    ((shA_res D hs k d (Cd.el_mono _ d s' k) rz).symm.mono u ku').trans S.A⟩

end ShAt

end Shapes

/-! ## The node -/

section Node

variable {p : K.P} {ℓI ℓA ℓB ℓW : Nat} (lv : WLevel ℓI ℓA ℓB ℓW) (D : WSig (glueCore X) p ℓI ℓA ℓB) {q : K.P}
  (h : K.le q p) (i : GEl (D.I.code.res h)) (a : GEl (D.A.fam h i).code)

/-- The code of the shapes at an index is the code of the shapes at its cast back. -/
theorem aEq : Cd.eq (D.A.fam h i).code.top.code (famU D.A q h i.raw i.raw_el).code q (K.refl q) (K.refl q) :=
  fam_eq D.A h h (K.refl q) i (GEl.ofRaw D.I.code h i.raw i.raw_el) (GEl.ofRaw_raw D.I.code i).symm

/-- **The raw shape of an index and a shape**: the pair of the cast back of the index and the cast of the shape. -/
def nx : Sec.{v, u} (wShL D) q h :=
  Cd.spair X.am (wShape_ok D) i.raw i.raw_el
    (Cd.coe X.am (D.A.fam h i).code.top.ok (famU D.A q h i.raw i.raw_el).ok (aEq D h i) a.val a.el)
    (Cd.coe_el X.am (D.A.fam h i).code.top.ok (famU D.A q h i.raw i.raw_el).ok (aEq D h i) a.el)

theorem nx_el : wDom D q h (nx D h i a) :=
  Cd.spair_el X.am (wShape_ok D) _ _ _ _

theorem nx_I : HRel (D.I.code.res h).top (D.I.code.res h).top q (K.refl q) (K.refl q) (shI D h (nx D h i a)).val
    i.val :=
  GEl.ofRaw_raw D.I.code i

theorem nx_A : HRel (D.A.fam h (shI D h (nx D h i a))).code.top (D.A.fam h i).code.top q (K.refl q) (K.refl q)
    (shA D h (nx D h i a) (nx_el D h i a)).val a.val :=
  have h1 : HRel (famU D.A q h i.raw i.raw_el) (famU D.A q h i.raw i.raw_el) q (K.refl q) (K.refl q)
      (Cd.ssnd (nx D h i a))
      (Cd.coe X.am (D.A.fam h i).code.top.ok (famU D.A q h i.raw i.raw_el).ok (aEq D h i) a.val a.el) :=
    ⟨Cd.ok_refl _ (famU D.A q h i.raw i.raw_el).ok _ _, Cd.ssnd_spair X.am (wShape_ok D) _ _ _ _⟩
  h1.trans (HRel.coe X.am (aEq D h i) a.el).symm

/-- The raw shape presents the index and the shape. -/
theorem nxAt : ShAt D h (nx D h i a) (nx_el D h i a) (K.refl q) i a :=
  ⟨nx_I D h i a, nx_A D h i a⟩

/-- The transport of the index to a later stage. -/
abbrev iR {u : K.P} (hu : K.le u q) : GEl (D.I.code.res (K.trans hu h)) :=
  resR (glueCore X) (A := D.I) h hu i

/-- The transport of the shape to a later stage. -/
abbrev aR {u : K.P} (hu : K.le u q) : GEl (D.A.fam (K.trans hu h) (iR D h i hu)).code :=
  D.resA h hu i a

/-- The code of the positions of the shape at a later stage. -/
abbrev PB {u : K.P} (hu : K.le u q) : GU X u ℓB :=
  D.B (K.trans hu h) (iR D h i hu) (aR D h i a hu)

/-- The restrictions of the raw shape present the transports of the index and the shape. -/
theorem nxS {s : K.P} (k : K.le s q) {u : K.P} (ku : K.le u s) :
    ShAt D (K.trans k h) (rs (nx D h i a) k) (Cd.el_mono _ (nx_el D h i a) s k) ku (iR D h i (K.trans ku k))
      (aR D h i a (K.trans ku k)) :=
  have S : ShAt D h (nx D h i a) (nx_el D h i a) (K.trans ku k) (iR D h i (K.trans ku k))
      (aR D h i a (K.trans ku k)) := (nxAt D h i a).res (K.trans ku k)
  ShAt.down (k := k) (ku' := ku) S

/-- The codes of the positions at two later stages are equal. -/
theorem bEq {u w : K.P} (hu : K.le u q) (kw : K.le w u) :
    Cd.eq (PB D h i a hu).code.top.code (PB D h i a (K.trans kw hu)).code.top.code w kw (K.refl w) :=
  D.B_eq (K.trans hu h) kw (iR D h i hu) (aR D h i a hu) (iR D h i (K.trans kw hu)) (aR D h i a (K.trans kw hu))
    (((resR_hrel h hu i).symm.mono w kw).trans (resR_hrel h (K.trans kw hu) i))
    (((resA_hrel D h hu i a).symm.mono w kw).trans (resA_hrel D h (K.trans kw hu) i a))

/-- The restriction of a position, a position at the later stage: the cast. -/
def bRes {u w : K.P} (hu : K.le u q) (kw : K.le w u) (b : GEl (PB D h i a hu).code) :
    GEl (PB D h i a (K.trans kw hu)).code :=
  ⟨Cd.coe X.am (PB D h i a hu).code.top.ok (PB D h i a (K.trans kw hu)).code.top.ok (bEq D h i a hu kw)
      (rs b.val kw) (Cd.el_mono _ b.el w kw),
    Cd.coe_el X.am (PB D h i a hu).code.top.ok (PB D h i a (K.trans kw hu)).code.top.ok (bEq D h i a hu kw)
      (Cd.el_mono _ b.el w kw)⟩

theorem bRes_hrel {u w : K.P} (hu : K.le u q) (kw : K.le w u) (b : GEl (PB D h i a hu).code) :
    HRel (PB D h i a hu).code.top (PB D h i a (K.trans kw hu)).code.top w kw (K.refl w) (rs b.val kw)
      (bRes D h i a hu kw b).val :=
  HRel.coe X.am (bEq D h i a hu kw) (Cd.el_mono _ b.el w kw)

/-- The value of the family at the index of the subtree at a position. -/
abbrev CF {u : K.P} (hu : K.le u q) (b : GEl (PB D h i a hu).code) : GU X u ℓW :=
  (gW lv D).fam (K.trans hu h) (D.src (K.trans hu h) (iR D h i hu) (aR D h i a hu) b)

variable (c : WChildren (glueCore X) D (gW lv D) h i a)

/-- The subtrees at a position and at a related position of a later stage are related. -/
theorem cf_hrel {u w : K.P} (hu : K.le u q) (kw : K.le w u) (b : GEl (PB D h i a hu).code)
    (b' : GEl (PB D h i a (K.trans kw hu)).code)
    (rb : HRel (PB D h i a hu).code.top (PB D h i a (K.trans kw hu)).code.top w kw (K.refl w) (rs b.val kw)
      b'.val) :
    HRel (CF lv D h i a hu b).code.top (CF lv D h i a (K.trans kw hu) b').code.top w kw (K.refl w)
      (rs (c.f hu b).val kw) (c.f (K.trans kw hu) b').val :=
  ofAlong (c.coh hu kw b b' (toAlong rb))

/-- **The sections of subtrees of the node**: at a raw position, the tree of the subtree at the position. -/
def nF : Cd.WFam (wCd_ok D) (nx D h i a) (nx_el D h i a) :=
  fun _ k _ ku y e => tr (c.f (K.trans ku k) ((nxS D h i a k ku).pos y e))

/-- The restrictions of the raw shape are in the domain. -/
theorem nD {s : K.P} (k : K.le s q) : wDom D s (K.trans k h) (rs (nx D h i a) k) :=
  Cd.el_mono _ (nx_el D h i a) s k

/-- The code of the raw positions of a restriction of the raw shape. -/
abbrev NP {s : K.P} (k : K.le s q) : UCode X.Bs s :=
  wPosU D s (K.trans k h) (rs (nx D h i a) k) (nD D h i a k)

end Node

/-! ## Two nodes -/

section Cross

variable {p p' : K.P} {ℓI ℓA ℓB ℓW : Nat} {lv : WLevel ℓI ℓA ℓB ℓW} {D : WSig (glueCore X) p ℓI ℓA ℓB}
  {D' : WSig (glueCore X) p' ℓI ℓA ℓB} {q q' : K.P} {h : K.le q p} {h' : K.le q' p'}
  {i : GEl (D.I.code.res h)} {a : GEl (D.A.fam h i).code} {i' : GEl (D'.I.code.res h')}
  {a' : GEl (D'.A.fam h' i').code} (c : WChildren (glueCore X) D (gW lv D) h i a)
  (c' : WChildren (glueCore X) D' (gW lv D') h' i' a')

/-- Two families of subtrees are related at related positions of every stage below both. -/
def CRel : Prop :=
  ∀ {w : K.P} (wq : K.le w q) (wq' : K.le w q') (b : GEl (PB D h i a wq).code)
    (b' : GEl (PB D' h' i' a' wq').code),
    HRel (PB D h i a wq).code.top (PB D' h' i' a' wq').code.top w (K.refl w) (K.refl w) b.val b'.val →
    HRel (CF lv D h i a wq b).code.top (CF lv D' h' i' a' wq' b').code.top w (K.refl w) (K.refl w)
      (c.f wq b).val (c'.f wq' b').val

/-- A family of subtrees is related to itself. -/
theorem CRel.self : CRel c c :=
  fun wq _ b b' r => cf_hrel lv D h i a c wq (K.refl _) b b' r

variable {c c'}

/-- **The trees of the subtrees of two related families, at positions of two stages related below both, are
related.** -/
theorem cTr_cross (Hc : CRel c c') {u u' w : K.P} (hu : K.le u q) (hu' : K.le u' q') (kw : K.le w u)
    (kw' : K.le w u') (b : GEl (PB D h i a hu).code) (b' : GEl (PB D' h' i' a' hu').code)
    (rb : HRel (PB D h i a hu).code.top (PB D' h' i' a' hu').code.top w kw kw' (rs b.val kw) (rs b'.val kw')) :
    HRel (WU D) (WU D') w (K.trans kw (K.trans hu h)) (K.trans kw' (K.trans hu' h')) (rs (tr (c.f hu b)) kw)
      (rs (tr (c'.f hu' b')) kw') :=
  have r₂ : HRel (PB D h i a (K.trans kw hu)).code.top (PB D' h' i' a' (K.trans kw' hu')).code.top w (K.refl w)
      (K.refl w) (bRes D h i a hu kw b).val (bRes D' h' i' a' hu' kw' b').val :=
    (bRes_hrel D h i a hu kw b).symm.trans (rb.trans (bRes_hrel D' h' i' a' hu' kw' b'))
  tr_of_hrel (c.f hu b) (c'.f hu' b') kw kw'
    ((cf_hrel lv D h i a c hu kw b (bRes D h i a hu kw b) (bRes_hrel D h i a hu kw b)).trans
      ((Hc (K.trans kw hu) (K.trans kw' hu') (bRes D h i a hu kw b) (bRes D' h' i' a' hu' kw' b') r₂).trans
        (cf_hrel lv D' h' i' a' c' hu' kw' b' (bRes D' h' i' a' hu' kw' b')
          (bRes_hrel D' h' i' a' hu' kw' b')).symm))

/-- The sections of subtrees of two nodes at related raw positions are related. -/
theorem nF_rel (Hc : CRel c c') {s : K.P} (k : K.le s q) {u : K.P} (ku : K.le u s)
    (y : Sec.{v, u} (NP D h i a k).L u ku) (e : Cd.el (NP D h i a k).code u ku y) {s' : K.P} (k' : K.le s' q')
    {u' : K.P} (ku' : K.le u' s') (y' : Sec.{v, u} (NP D' h' i' a' k').L u' ku')
    (e' : Cd.el (NP D' h' i' a' k').code u' ku' y') {w : K.P} (kw : K.le w u) (kw' : K.le w u')
    (E : Cd.eq (NP D h i a k).code (NP D' h' i' a' k').code w (K.trans kw ku) (K.trans kw' ku'))
    (ry : Cd.rel (NP D h i a k).code (NP D' h' i' a' k').code w (K.trans kw ku) (K.trans kw' ku') (rs y kw)
      (rs y' kw')) :
    Cd.rel (WU D).code (WU D').code w (K.trans kw (K.trans ku (K.trans k h)))
      (K.trans kw' (K.trans ku' (K.trans k' h'))) (rs (nF lv D h i a c s k u ku y e) kw)
      (rs (nF lv D' h' i' a' c' s' k' u' ku' y' e') kw') :=
  have m : HRel (NP D h i a k) (NP D' h' i' a' k') w (K.trans kw ku) (K.trans kw' ku') (rs y kw) (rs y' kw') :=
    ⟨E, ry⟩
  (cTr_cross Hc (K.trans ku k) (K.trans ku' k') kw kw' ((nxS D h i a k ku).pos y e)
    ((nxS D' h' i' a' k' ku').pos y' e')
    ((((nxS D h i a k ku).pos_hrel y e).symm.mono w kw).trans
      (m.trans (((nxS D' h' i' a' k' ku').pos_hrel y' e').mono w kw')))).2

end Cross

section Sup

variable {p : K.P} {ℓI ℓA ℓB ℓW : Nat} (lv : WLevel ℓI ℓA ℓB ℓW) (D : WSig (glueCore X) p ℓI ℓA ℓB) {q : K.P}
  (h : K.le q p) (i : GEl (D.I.code.res h)) (a : GEl (D.A.fam h i).code)
  (c : WChildren (glueCore X) D (gW lv D) h i a)

/-- The sections of subtrees of the node are elements and are related at related positions. -/
theorem nC : Cd.WCoh (wCd_ok D) (nx D h i a) (nx_el D h i a) (nF lv D h i a c) :=
  ⟨fun _ _ _ _ _ _ => tr_el _, fun _ k _ ku y e _ k' _ ku' y' e' w kw kw' ry =>
    nF_rel (CRel.self c) k ku y e k' ku' y' e' kw kw'
      (wPos_eq2 D _ _ _ _ _ _ (K.trans kw ku) (K.trans kw' ku')
        (Cd.rel_mono _ _ q h h _ _ (Cd.el_rel _ (nx_el D h i a)) w (K.trans (K.trans kw ku) k))) ry⟩

/-- The sections of subtrees of the node are well-indexed at the input indices of their positions. -/
theorem nH : Cd.WInp (wIdx D) (wCd_ok D) (nx D h i a) (nx_el D h i a) (nF lv D h i a c) :=
  fun _ k u ku y e =>
    Cd.WIS_resp (wI_ok D) (wCd_ok D) (tr_el _) (tr_el _) (Cd.el_rel _ (tr_el _))
      (GEl.raw_raw D.I.code (K.trans (K.trans ku k) h) (K.trans ku (K.trans k h)) (K.refl u)
        (D.src (K.trans (K.trans ku k) h) (iR D h i (K.trans ku k)) (aR D h i a (K.trans ku k))
          ((nxS D h i a k ku).pos y e))
        (wInp D (K.trans k h) (rs (nx D h i a) k) (nD D h i a k) ku y e) ((nxS D h i a k ku).inp y e).symm)
      (tr_wis (c.f (K.trans ku k) ((nxS D h i a k ku).pos y e)))

/-- The tree of the node: the node of the W-type of the universe. -/
def node : Sec.{v, u} (WT D) q h :=
  Cd.wsup (wCd_ok D) (nx D h i a) (nx_el D h i a) (nF lv D h i a c)

theorem node_el : Cd.el (WU D).code q h (node lv D h i a c) :=
  Cd.wsup_el (wCd_ok D) (nx D h i a) (nx_el D h i a) (nF lv D h i a c) (nC lv D h i a c).1 (nC lv D h i a c).2

theorem node_wis : Cd.WIS (wIdx D) (node lv D h i a c) i.raw :=
  Cd.WIS_wsup (wI_ok D) (wCd_ok D) (nx D h i a) (nx_el D h i a) (nF lv D h i a c) (Cd.el_rel _ i.raw_el)
    (nH lv D h i a c)

/-- **The node of the indexed W-type of the model.** -/
def sup : GEl ((gW lv D).fam h i).code :=
  ofTr lv h i (node lv D h i a c) (node_el lv D h i a c) (node_wis lv D h i a c) i.raw_hrel.symm.2

/-- The tree of the node of the model is the node of the universe. -/
theorem sup_tr : HRel (WU D) (WU D) q h h (tr (sup lv D h i a c)) (node lv D h i a c) :=
  tr_ofTr _ _ _ _

end Sup

/-! ## The clauses of the node -/

section NodeRel

variable {p p' : K.P} {ℓI ℓA ℓB ℓW : Nat} {lv : WLevel ℓI ℓA ℓB ℓW} {D : WSig (glueCore X) p ℓI ℓA ℓB}
  {D' : WSig (glueCore X) p' ℓI ℓA ℓB} {q q' : K.P} {h : K.le q p} {h' : K.le q' p'}
  {i : GEl (D.I.code.res h)} {a : GEl (D.A.fam h i).code} {i' : GEl (D'.I.code.res h')}
  {a' : GEl (D'.A.fam h' i').code} {c : WChildren (glueCore X) D (gW lv D) h i a}
  {c' : WChildren (glueCore X) D' (gW lv D') h' i' a'}

/-- **Two nodes of two signatures are related below both** when the W-types are equal there, the raw shapes are
related, the codes of positions of the restrictions of the raw shapes are equal, and the families of subtrees are
related. -/
theorem node_rel (Hc : CRel c c') {t : K.P} (kt : K.le t q) (kt' : K.le t q')
    (e : Cd.eq (WU D).code (WU D').code t (K.trans kt h) (K.trans kt' h'))
    (rx : Cd.rel (wShape D) (wShape D') t (K.trans kt h) (K.trans kt' h') (rs (nx D h i a) kt)
      (rs (nx D' h' i' a') kt'))
    (PE : ∀ s (k : K.le s t) s' (k' : K.le s' t) w (kw : K.le w s) (kw' : K.le w s'),
      Cd.eq (NP D h i a (K.trans k kt)).code (NP D' h' i' a' (K.trans k' kt')).code w kw kw') :
    Cd.rel (WU D).code (WU D').code t (K.trans kt h) (K.trans kt' h') (rs (node lv D h i a c) kt)
      (rs (node lv D' h' i' a' c') kt') :=
  Cd.wsup_rel_het (wCd_ok D) (wCd_ok D') e (K.refl t) (rs (nx D h i a) kt) (nD D h i a kt)
    (fun s k => nF lv D h i a c s (K.trans k kt)) (rs (nx D' h' i' a') kt') (nD D' h' i' a' kt')
    (fun s k => nF lv D' h' i' a' c' s (K.trans k kt')) (fun _ _ _ _ _ _ => tr_el _) (fun _ _ _ _ _ _ => tr_el _)
    rx
    (fun s k _ ku y e s' k' _ ku' y' e' w kw kw' ry =>
      nF_rel Hc (K.trans k kt) ku y e (K.trans k' kt') ku' y' e' kw kw'
        (PE s k s' k' w (K.trans kw ku) (K.trans kw' ku')) ry)

end NodeRel

section Clauses

variable {p : K.P} {ℓI ℓA ℓB ℓW : Nat} (lv : WLevel ℓI ℓA ℓB ℓW)

/-- **The clause `WFormer.sup_res`**: the restriction of a node is the node of the restricted shape and
subtrees. -/
theorem sup_res (D : WSig (glueCore X) p ℓI ℓA ℓB) {q s : K.P} (h : K.le q p) (h' : K.le s q)
    (i : GEl (D.I.code.res h)) (a : GEl (D.A.fam h i).code) (c : WChildren (glueCore X) D (gW lv D) h i a)
    (i' : GEl (D.I.code.res (K.trans h' h))) (a' : GEl (D.A.fam (K.trans h' h) i').code)
    (c' : WChildren (glueCore X) D (gW lv D) (K.trans h' h) i' a')
    (ri : Related (glueSetoid X s) (A := (D.I.res h).res h') (B := D.I.res (K.trans h' h)) (gResEl h' i) i')
    (ra : Related (glueSetoid X s) (A := (D.A.fam h i).res h') (B := D.A.fam (K.trans h' h) i') (gResEl h' a) a')
    (rc : ∀ {t : K.P} (h'' : K.le t s) (b : GEl (PB D h i a (K.trans h'' h')).code)
      (b' : GEl (PB D (K.trans h' h) i' a' h'').code),
      Related (glueSetoid X t) (A := PB D h i a (K.trans h'' h')) (B := PB D (K.trans h' h) i' a' h'') b b' →
      Related (glueSetoid X t) (A := CF lv D h i a (K.trans h'' h') b) (B := CF lv D (K.trans h' h) i' a' h'' b')
        (c.f (K.trans h'' h') b) (c'.f h'' b')) :
    Related (glueSetoid X s) (A := ((gW lv D).fam h i).res h') (B := (gW lv D).fam (K.trans h' h) i')
      (gResEl h' (sup lv D h i a c)) (sup lv D (K.trans h' h) i' a' c') := by
  have Ri : HRel (D.I.code.res h).top (D.I.code.res (K.trans h' h)).top s h' (K.refl s) (rs i.val h') i'.val :=
    ofAlong ri
  have Ra : HRel (D.A.fam h i).code.top (D.A.fam (K.trans h' h) i').code.top s h' (K.refl s) (rs a.val h')
      a'.val := ofAlong ra
  have E₀ := fam_eq (gW lv D) h (K.trans h' h) h' i i' Ri
  have Hc : CRel c c' := fun wq wq' b b' r => ofRel (rc wq' b b' (toRel r))
  have rI : HRel (D.I.code.res h).top (D.I.code.res (K.trans h' h)).top s h' (K.refl s)
      (rs (shI D h (nx D h i a)).val h') (rs (shI D (K.trans h' h) (nx D (K.trans h' h) i' a')).val (K.refl s)) :=
    ((nx_I D h i a).mono s h').trans (Ri.trans (nx_I D (K.trans h' h) i' a').symm)
  have rA : HRel (D.A.fam h (shI D h (nx D h i a))).code.top
      (D.A.fam (K.trans h' h) (shI D (K.trans h' h) (nx D (K.trans h' h) i' a'))).code.top s h' (K.refl s)
      (rs (shA D h (nx D h i a) (nx_el D h i a)).val h')
      (rs (shA D (K.trans h' h) (nx D (K.trans h' h) i' a') (nx_el D (K.trans h' h) i' a')).val (K.refl s)) :=
    ((nx_A D h i a).mono s h').trans (Ra.trans (nx_A D (K.trans h' h) i' a').symm)
  have rx : Cd.rel (wShape D) (wShape D) s (K.trans h' h) (K.trans (K.refl s) (K.trans h' h))
      (rs (nx D h i a) h') (rs (nx D (K.trans h' h) i' a') (K.refl s)) :=
    sh_rel_of D (nx_el D h i a) (nx_el D (K.trans h' h) i' a') h' (K.refl s) rI rA
  have e : Cd.eq (WU D).code (WU D).code s (K.trans h' h) (K.trans (K.refl s) (K.trans h' h)) :=
    Cd.ok_refl _ (wCd_ok D) s _
  have N := node_rel Hc h' (K.refl s) e rx (fun s₁ k s₁' k' w kw kw' =>
    wPos_eq2 D _ _ _ _ _ _ kw kw' (Cd.rel_mono _ _ s _ _ _ _ rx w (K.trans kw k)))
  have m : HRel (WU D) (WU D) s (K.trans h' h) (K.trans (K.refl s) (K.trans h' h))
      (rs (node lv D h i a c) h') (rs (node lv D (K.trans h' h) i' a' c') (K.refl s)) := ⟨e, N⟩
  have R : HRel (WU D) (WU D) s (K.trans h' h) (K.trans (K.refl s) (K.trans h' h))
      (rs (tr (sup lv D h i a c)) h') (rs (tr (sup lv D (K.trans h' h) i' a' c')) (K.refl s)) :=
    ((sup_tr lv D h i a c).mono s h').trans (m.trans ((sup_tr lv D (K.trans h' h) i' a' c').symm.mono s (K.refl s)))
  exact toAlong (hrel_of_tr (sup lv D h i a c) (sup lv D (K.trans h' h) i' a' c') h' (K.refl s) E₀ R)

/-- **The clause `WFormer.sup_along`**: the nodes of two signatures related along an arrow, at related arguments,
are related. -/
theorem sup_along {q : K.P} (h : K.le q p) {D : WSig (glueCore X) p ℓI ℓA ℓB} {D₁ : WSig (glueCore X) q ℓI ℓA ℓB}
    (H : WSig.Along h D D₁) {s : K.P} (h' : K.le s q) (i : GEl (D.I.code.res (K.trans h' h)))
    (a : GEl (D.A.fam (K.trans h' h) i).code) (c : WChildren (glueCore X) D (gW lv D) (K.trans h' h) i a)
    (i₁ : GEl (D₁.I.code.res h')) (a₁ : GEl (D₁.A.fam h' i₁).code)
    (c₁ : WChildren (glueCore X) D₁ (gW lv D₁) h' i₁ a₁)
    (ri : Related (glueSetoid X s) (A := D.I.res (K.trans h' h)) (B := D₁.I.res h') i i₁)
    (ra : Related (glueSetoid X s) (A := D.A.fam (K.trans h' h) i) (B := D₁.A.fam h' i₁) a a₁)
    (rc : ∀ {t : K.P} (h'' : K.le t s) (b : GEl (PB D (K.trans h' h) i a h'').code)
      (b₁ : GEl (PB D₁ h' i₁ a₁ h'').code),
      Related (glueSetoid X t) (A := PB D (K.trans h' h) i a h'') (B := PB D₁ h' i₁ a₁ h'') b b₁ →
      Related (glueSetoid X t) (A := CF lv D (K.trans h' h) i a h'' b) (B := CF lv D₁ h' i₁ a₁ h'' b₁)
        (c.f h'' b) (c₁.f h'' b₁)) :
    Related (glueSetoid X s) (A := (gW lv D).fam (K.trans h' h) i) (B := (gW lv D₁).fam h' i₁)
      (sup lv D (K.trans h' h) i a c) (sup lv D₁ h' i₁ a₁ c₁) := by
  have E₀ : Cd.eq ((gW lv D).fam (K.trans h' h) i).code.top.code ((gW lv D₁).fam h' i₁).code.top.code s
      (K.refl s) (K.refl s) := gW_along h lv H h' i i₁ ri
  have e : Cd.eq (WU D).code (WU D₁).code s (K.trans (K.refl s) (K.trans h' h)) (K.trans (K.refl s) h') :=
    Cd.eq_mono _ _ q h (K.refl q) H.w_eq s h'
  have Es : Cd.eq (wShape D) (wShape D₁) s (K.trans h' h) h' := Cd.eq_mono _ _ q h (K.refl q) H.shape_eq s h'
  have d := nx_el D (K.trans h' h) i a
  have d₁ := nx_el D₁ h' i₁ a₁
  have hz : wDom D₁ s h' (Cd.coe X.am (wShape_ok D) (wShape_ok D₁) Es (nx D (K.trans h' h) i a) d) :=
    Cd.coe_el X.am (wShape_ok D) (wShape_ok D₁) Es d
  have r0 := Cd.coe_rel X.am (wShape_ok D) (wShape_ok D₁) Es d
  have Sh := H.sh h' d hz r0
  have rI := (ofRel Sh.1).symm.trans ((nx_I D (K.trans h' h) i a).trans ((ofRel ri).trans (nx_I D₁ h' i₁ a₁).symm))
  have rA := (ofRel Sh.2).symm.trans ((nx_A D (K.trans h' h) i a).trans ((ofRel ra).trans (nx_A D₁ h' i₁ a₁).symm))
  have r1 := sh_rel_of D₁ hz d₁ (K.refl s) (K.refl s) rI rA
  have rx : Cd.rel (wShape D) (wShape D₁) s (K.trans (K.refl s) (K.trans h' h)) (K.trans (K.refl s) h')
      (rs (nx D (K.trans h' h) i a) (K.refl s)) (rs (nx D₁ h' i₁ a₁) (K.refl s)) :=
    Cd.rel_trans _ _ _ Es (Cd.ok_refl _ (wShape_ok D₁) s h') r0 r1
  have Hc : CRel c c₁ := fun wq wq' b b' r => ofRel (rc wq' b b' (toRel r))
  have N := node_rel Hc (K.refl s) (K.refl s) e rx (fun s₁ k s₁' k' w kw kw' =>
    Cd.pos_eq_het (wCd_ok D) (wCd_ok D₁) (q₀ := q) (h₀ := h) (h₀' := K.refl q) H.pos_eq w
      (K.trans (K.trans kw k) h') s₁ _ _ _ s₁' _ _ _ kw kw' (Cd.rel_mono _ _ s _ _ _ _ rx w (K.trans kw k)))
  have m : HRel (WU D) (WU D₁) s (K.trans (K.refl s) (K.trans h' h)) (K.trans (K.refl s) h')
      (rs (node lv D (K.trans h' h) i a c) (K.refl s)) (rs (node lv D₁ h' i₁ a₁ c₁) (K.refl s)) := ⟨e, N⟩
  have R : HRel (WU D) (WU D₁) s (K.trans (K.refl s) (K.trans h' h)) (K.trans (K.refl s) h')
      (rs (tr (sup lv D (K.trans h' h) i a c)) (K.refl s)) (rs (tr (sup lv D₁ h' i₁ a₁ c₁)) (K.refl s)) :=
    (sup_tr lv D (K.trans h' h) i a c).trans (m.trans (sup_tr lv D₁ h' i₁ a₁ c₁).symm)
  exact toRel (hrel_of_tr (sup lv D (K.trans h' h) i a c) (sup lv D₁ h' i₁ a₁ c₁) (K.refl s) (K.refl s) E₀ R)

end Clauses

end WModel

/-- **The former and the constructor of indexed W-types in the sheaf model.** -/
def glueWFormer {K : Sheaf.BasePreorder.{v}} [Sheaf.Topology K] (X : Sheaf.Glue.Level.{v, u} K) :
    WFormer (glueCore X) where
  w := gW
  sup := WModel.sup
  w_along := fun {_ _} h {_ _ _ _} lv {_ _} H => gW_along h lv H
  sup_res := fun {_ _ _ _ _} lv D {_ _} h h' i a c i' a' c' ri ra rc =>
    WModel.sup_res lv D h h' i a c i' a' c' ri ra rc
  sup_along := fun {_ _} h {_ _ _ _} lv {_ _} H {_} h' i a c i₁ a₁ c₁ ri ra rc =>
    WModel.sup_along lv h H h' i a c i₁ a₁ c₁ ri ra rc

namespace WModel

end WModel

end SheafModel
