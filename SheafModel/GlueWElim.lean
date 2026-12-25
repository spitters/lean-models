/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.GlueWSup

/-!
# Indexed W-types in the sheaf model: the recursor

The recursor of the indexed W-type of the sheaf model (`FullW`), from the eliminator `Cd.iwelim` of the indexed
W-type of the universe of sheaves with gluing.

* `mot_eq`, `mot_eq3`: the codes of a Kripke motive at related arguments are equal.
* `zI`, `zT`: the index and the element of the family of a well-indexed tree; `mU`: the motive of the universe, the
  code of the Kripke motive at them; `mC`: it is a motive (`Cd.IWMot`).
* `cOf`, `ihOf`: the subtrees and the induction hypotheses of the class, from the sections of subtrees and the
  hypotheses of a node of the universe; `stp`: the step, the cast of the algebra of the class; `alg`: the algebra
  of the universe (`Cd.IWAlg`).
* `elim`: the recursor, the cast of `Cd.iwelim` at the tree of the element; `elim_res`, `elim_sup`, `elim_along`:
  the clauses of the class.
* `glueFullW`: indexed W-types with the recursor into every level, in the sheaf model.
-/

set_option autoImplicit false

universe v u

namespace SheafModel

namespace WModel

open Sheaf Sheaf.Glue

variable {K : BasePreorder.{v}} [Topology K] {X : Glue.Level.{v, u} K}

/-! ## The codes of a Kripke motive at related arguments -/

section Mot

variable {p : K.P} {ℓ ℓ₀ ℓ' : Nat} {A : GU X p ℓ} {F : KripkeFamily (glueCore X) A ℓ₀}
  (M : KripkeMotive (glueCore X) F ℓ')

/-- The codes of a motive at arguments of two stages that are related below are equal. -/
theorem mot_eq {s t : K.P} (hs : K.le s p) (kt : K.le t s) (i : GEl (A.code.res hs)) (x : GEl (F.fam hs i).code)
    (i' : GEl (A.code.res (K.trans kt hs))) (x' : GEl (F.fam (K.trans kt hs) i').code)
    (ri : HRel (A.code.res hs).top (A.code.res (K.trans kt hs)).top t kt (K.refl t) (rs i.val kt) i'.val)
    (rx : HRel (F.fam hs i).code.top (F.fam (K.trans kt hs) i').code.top t kt (K.refl t) (rs x.val kt) x'.val) :
    Cd.eq (M.M hs i x).code.top.code (M.M (K.trans kt hs) i' x').code.top.code t kt (K.refl t) :=
  Cd.eq_trans _ _ _ ((M.M hs i x).code.coh_top kt) (M.coh hs kt i x i' x' (toAlong ri) (toAlong rx))

/-- The codes of a motive at arguments of two stages that are related below both are equal there. -/
theorem mot_eq3 {s s' t : K.P} (hs : K.le s p) (hs' : K.le s' p) (kt : K.le t s) (kt' : K.le t s')
    (i : GEl (A.code.res hs)) (x : GEl (F.fam hs i).code) (i' : GEl (A.code.res hs'))
    (x' : GEl (F.fam hs' i').code)
    (ri : HRel (A.code.res hs).top (A.code.res hs').top t kt kt' (rs i.val kt) (rs i'.val kt'))
    (rx : HRel (F.fam hs i).code.top (F.fam hs' i').code.top t kt kt' (rs x.val kt) (rs x'.val kt')) :
    Cd.eq (M.M hs i x).code.top.code (M.M hs' i' x').code.top.code t kt kt' := by
  have e := fam_eq F hs (K.trans kt hs) kt i (gResEl kt i) (gResEl_hrel kt i)
  have hx := Cd.el_mono _ x.el t kt
  obtain ⟨x₂, r₂⟩ : ∃ x₂ : GEl (F.fam (K.trans kt hs) (gResEl kt i)).code,
      HRel (F.fam hs i).code.top (F.fam (K.trans kt hs) (gResEl kt i)).code.top t kt (K.refl t) (rs x.val kt)
        x₂.val :=
    ⟨⟨Cd.coe X.am (F.fam hs i).code.top.ok (F.fam (K.trans kt hs) (gResEl kt i)).code.top.ok e (rs x.val kt) hx,
      Cd.coe_el X.am (F.fam hs i).code.top.ok (F.fam (K.trans kt hs) (gResEl kt i)).code.top.ok e hx⟩,
      HRel.coe X.am e hx⟩
  exact Cd.eq_trans _ _ _ (mot_eq M hs kt i x (gResEl kt i) x₂ (gResEl_hrel kt i) r₂)
    (Cd.eq_symm _ _ (mot_eq M hs' kt' i' x' (gResEl kt i) x₂ (ri.symm.trans (gResEl_hrel kt i))
      (rx.symm.trans r₂)))

end Mot

/-! ## The index and the element of a well-indexed tree -/

section Z

variable {p : K.P} {ℓI ℓA ℓB ℓW : Nat} (lv : WLevel ℓI ℓA ℓB ℓW) (D : WSig (glueCore X) p ℓI ℓA ℓB)

/-- The index of an element of the W-type of the signature, as an element of the restricted section. -/
def zI {q : K.P} {h : K.le q p} (z : Sec.{v, u} (WT D) q h) (hz : Cd.el (WU D).code q h z) :
    GEl (D.I.code.res h) :=
  GEl.ofRaw D.I.code h (Cd.widx (wIdx D) X.am (wI_ok D) z hz) (Cd.widx_el (wIdx D) X.am (wI_ok D) z hz)

/-- An index at which a tree is well-indexed is related to the index of the tree. -/
theorem zI_rel {q : K.P} {h : K.le q p} {z : Sec.{v, u} (WT D) q h} (hz : Cd.el (WU D).code q h z)
    {j : Sec.{v, u} D.I.code.top.L q h} (H : Cd.WIS (wIdx D) z j) :
    Cd.rel D.I.code.top.code (D.I.code.res h).top.code q h (K.refl q) j (zI D z hz).val :=
  have m : HRel D.I.code.top D.I.code.top q h h j (Cd.widx (wIdx D) X.am (wI_ok D) z hz) :=
    ⟨Cd.ok_refl _ (wI_ok D) q h, Cd.widx_of_WIS (wIdx D) X.am (wI_ok D) (wCd_ok D) hz H⟩
  (m.trans (GEl.ofRaw_hrel D.I.code h _ _)).2

/-- The element of the family of a well-indexed tree, at the index of the tree. -/
def zT {q : K.P} {h : K.le q p} (z : Sec.{v, u} (WT D) q h) (hz : Cd.el (WU D).code q h z)
    {j : Sec.{v, u} D.I.code.top.L q h} (H : Cd.WIS (wIdx D) z j) : GEl ((gW lv D).fam h (zI D z hz)).code :=
  ofTr lv h (zI D z hz) z hz H (zI_rel D hz H)

/-- The indices of two trees at two stages that are related below both are related there. -/
theorem zI_hrel {s s' t : K.P} {hs : K.le s p} {hs' : K.le s' p} {z : Sec.{v, u} (WT D) s hs}
    {z' : Sec.{v, u} (WT D) s' hs'} (hz : Cd.el (WU D).code s hs z) (hz' : Cd.el (WU D).code s' hs' z')
    (kt : K.le t s) (kt' : K.le t s')
    (R : Cd.rel (WU D).code (WU D).code t (K.trans kt hs) (K.trans kt' hs') (rs z kt) (rs z' kt')) :
    HRel (D.I.code.res hs).top (D.I.code.res hs').top t kt kt' (rs (zI D z hz).val kt) (rs (zI D z' hz').val kt') :=
  have m : HRel D.I.code.top D.I.code.top t (K.trans kt hs) (K.trans kt' hs')
      (rs (Cd.widx (wIdx D) X.am (wI_ok D) z hz) kt) (rs (Cd.widx (wIdx D) X.am (wI_ok D) z' hz') kt') :=
    ⟨Cd.ok_refl _ (wI_ok D) t _, Cd.widx_rel_res (wIdx D) X.am (wI_ok D) hz hz' kt kt' R⟩
  (((GEl.ofRaw_hrel D.I.code hs _ _).symm.mono t kt).trans m).trans ((GEl.ofRaw_hrel D.I.code hs' _ _).mono t kt')

end Z

section OfTr

variable {p p' : K.P} {ℓI ℓA ℓB ℓW : Nat} {lv : WLevel ℓI ℓA ℓB ℓW} {D : WSig (glueCore X) p ℓI ℓA ℓB}
  {D' : WSig (glueCore X) p' ℓI ℓA ℓB}

/-- **The elements of two related trees are related**, when the values of the families are equal codes. -/
theorem ofTr_hrel {s s' t : K.P} {hs : K.le s p} {hs' : K.le s' p'} {i : GEl (D.I.code.res hs)}
    {i' : GEl (D'.I.code.res hs')} {z : Sec.{v, u} (WT D) s hs} {z' : Sec.{v, u} (WT D') s' hs'}
    (hz : Cd.el (WU D).code s hs z) (hz' : Cd.el (WU D').code s' hs' z') {j : Sec.{v, u} D.I.code.top.L s hs}
    {j' : Sec.{v, u} D'.I.code.top.L s' hs'} (H : Cd.WIS (wIdx D) z j) (H' : Cd.WIS (wIdx D') z' j')
    (rj : Cd.rel D.I.code.top.code (D.I.code.res hs).top.code s hs (K.refl s) j i.val)
    (rj' : Cd.rel D'.I.code.top.code (D'.I.code.res hs').top.code s' hs' (K.refl s') j' i'.val)
    (kt : K.le t s) (kt' : K.le t s')
    (E₀ : Cd.eq ((gW lv D).fam hs i).code.top.code ((gW lv D').fam hs' i').code.top.code t kt kt')
    (R : HRel (WU D) (WU D') t (K.trans kt hs) (K.trans kt' hs') (rs z kt) (rs z' kt')) :
    HRel ((gW lv D).fam hs i).code.top ((gW lv D').fam hs' i').code.top t kt kt'
      (rs (ofTr lv hs i z hz H rj).val kt) (rs (ofTr lv hs' i' z' hz' H' rj').val kt') :=
  hrel_of_tr (ofTr lv hs i z hz H rj) (ofTr lv hs' i' z' hz' H' rj') kt kt' E₀
    (((tr_ofTr z hz H rj).mono t kt).trans (R.trans ((tr_ofTr z' hz' H' rj').symm.mono t kt')))

end OfTr

section ZT

variable {p : K.P} {ℓI ℓA ℓB ℓW : Nat} (lv : WLevel ℓI ℓA ℓB ℓW) (D : WSig (glueCore X) p ℓI ℓA ℓB)

/-- The elements of two trees at two stages that are related below both are related there. -/
theorem zT_hrel {s s' t : K.P} {hs : K.le s p} {hs' : K.le s' p} {z : Sec.{v, u} (WT D) s hs}
    {z' : Sec.{v, u} (WT D) s' hs'} (hz : Cd.el (WU D).code s hs z) (hz' : Cd.el (WU D).code s' hs' z')
    {j : Sec.{v, u} D.I.code.top.L s hs} {j' : Sec.{v, u} D.I.code.top.L s' hs'} (H : Cd.WIS (wIdx D) z j)
    (H' : Cd.WIS (wIdx D) z' j') (kt : K.le t s) (kt' : K.le t s')
    (R : Cd.rel (WU D).code (WU D).code t (K.trans kt hs) (K.trans kt' hs') (rs z kt) (rs z' kt')) :
    HRel ((gW lv D).fam hs (zI D z hz)).code.top ((gW lv D).fam hs' (zI D z' hz')).code.top t kt kt'
      (rs (zT lv D z hz H).val kt) (rs (zT lv D z' hz' H').val kt') :=
  have m : HRel (WU D) (WU D) t (K.trans kt hs) (K.trans kt' hs') (rs z kt) (rs z' kt') :=
    ⟨Cd.ok_refl _ (wCd_ok D) t _, R⟩
  ofTr_hrel hz hz' H H' (zI_rel D hz H) (zI_rel D hz' H') kt kt'
    (fam_eq3 (gW lv D) hs hs' kt kt' (zI D z hz) (zI D z' hz') (zI_hrel D hz hz' kt kt' R)) m

variable {lv D} {q : K.P} {h : K.le q p} {i : GEl (D.I.code.res h)}

/-- The index of the tree of an element is the index of the element. -/
theorem zI_tr (x : GEl ((gW lv D).fam h i).code) :
    HRel (D.I.code.res h).top (D.I.code.res h).top q (K.refl q) (K.refl q) (zI D (tr x) (tr_el x)).val i.val :=
  have m : HRel D.I.code.top (D.I.code.res h).top q h (K.refl q) i.raw (zI D (tr x) (tr_el x)).val :=
    ⟨D.I.code.coh_top h, zI_rel D (tr_el x) (tr_wis x)⟩
  (i.raw_hrel.trans m).symm

/-- The element of the tree of an element is the element. -/
theorem zT_tr (x : GEl ((gW lv D).fam h i).code) :
    HRel ((gW lv D).fam h (zI D (tr x) (tr_el x))).code.top ((gW lv D).fam h i).code.top q (K.refl q) (K.refl q)
      (zT lv D (tr x) (tr_el x) (tr_wis x)).val x.val :=
  hrel_of_tr (zT lv D (tr x) (tr_el x) (tr_wis x)) x (K.refl q) (K.refl q)
    (fam_eq (gW lv D) h h (K.refl q) _ _ (zI_tr x)) (tr_ofTr _ _ _ _)

end ZT

/-! ## The motive of the universe -/

section Motive

variable {p : K.P} {ℓI ℓA ℓB ℓW ℓ' : Nat} (lv : WLevel ℓI ℓA ℓB ℓW) (D : WSig (glueCore X) p ℓI ℓA ℓB)
  (M : KripkeMotive (glueCore X) (gW lv D) ℓ')

/-- **The motive of the universe**: at a well-indexed tree, the code of the motive of the class at the index and
the element of the tree. -/
abbrev mU {q : K.P} {h : K.le q p} (z : Sec.{v, u} (WT D) q h) (j : Sec.{v, u} D.I.code.top.L q h)
    (d : Cd.IWD (wIdx D) q h z j) : UCode X.Bs q :=
  (M.M h (zI D z d.1) (zT lv D z d.1 d.2)).code.top

/-- The codes of the motive of the universe at two trees of two stages that are related below both are equal. -/
theorem mU_eq {s s' t : K.P} {hs : K.le s p} {hs' : K.le s' p} {z : Sec.{v, u} (WT D) s hs}
    {z' : Sec.{v, u} (WT D) s' hs'} {j : Sec.{v, u} D.I.code.top.L s hs} {j' : Sec.{v, u} D.I.code.top.L s' hs'}
    (d : Cd.IWD (wIdx D) s hs z j) (d' : Cd.IWD (wIdx D) s' hs' z' j') (kt : K.le t s) (kt' : K.le t s')
    (R : Cd.rel (WU D).code (WU D).code t (K.trans kt hs) (K.trans kt' hs') (rs z kt) (rs z' kt')) :
    Cd.eq (mU lv D M z j d).code (mU lv D M z' j' d').code t kt kt' :=
  mot_eq3 M hs hs' kt kt' _ _ _ _ (zI_hrel D d.1 d'.1 kt kt' R) (zT_hrel lv D d.1 d'.1 d.2 d'.2 kt kt' R)

/-- The motive of the universe is a motive. -/
theorem mC : Cd.IWMot (wIdx D) (fun q h z j d => (mU lv D M (q := q) (h := h) z j d).code) :=
  ⟨fun _ _ z j d => (mU lv D M z j d).ok, fun _ _ _ _ d t kt _ _ d' r _ => mU_eq lv D M d d' kt (K.refl t) r⟩

end Motive

/-! ## Transports of the arguments, positions of a raw shape -/

section Args

variable {p : K.P} {ℓI ℓA ℓB ℓW : Nat} (lv : WLevel ℓI ℓA ℓB ℓW) (D : WSig (glueCore X) p ℓI ℓA ℓB)

/-- A position of the signature and its cast back have the same index of the subtree. -/
theorem ShAt.inp_raw {D : WSig (glueCore X) p ℓI ℓA ℓB} {s : K.P} {hs : K.le s p} {z : Sec.{v, u} (wShL D) s hs}
    {d : wDom D s hs z} {u : K.P} {ku : K.le u s} {i' : GEl (D.I.code.res (K.trans ku hs))}
    {a' : GEl (D.A.fam (K.trans ku hs) i').code} (S : ShAt D hs z d ku i' a')
    (b : GEl (D.B (K.trans ku hs) i' a').code) :
    Cd.rel D.I.code.top.code (D.I.code.res (K.trans ku hs)).top.code u (K.trans ku hs) (K.refl u)
      (wInp D hs z d ku (S.raw b) (S.raw_el b)).raw (D.src (K.trans ku hs) i' a' b).val :=
  have r1 := (wInp D hs z d ku (S.raw b) (S.raw_el b)).raw_hrel.symm
  have r2 := S.inp (S.raw b) (S.raw_el b)
  have r3 : HRel (D.I.code.res (K.trans ku hs)).top (D.I.code.res (K.trans ku hs)).top u (K.refl u) (K.refl u)
      (D.src (K.trans ku hs) i' a' (S.pos (S.raw b) (S.raw_el b))).val (D.src (K.trans ku hs) i' a' b).val :=
    D.src_hrel (K.trans ku hs) (K.refl u) i' a' (S.pos (S.raw b) (S.raw_el b)) i' a' b (HRel.refl i'.el)
      (HRel.refl a'.el) ((S.pos_hrel (S.raw b) (S.raw_el b)).symm.trans (S.raw_hrel b).symm)
  ((r1.trans r2).trans r3).2

variable {s : K.P} {hs : K.le s p} (x : Sec.{v, u} (wShL D) s hs) (hx : wDom D s hs x)

/-- A raw shape presents its index and its shape. -/
theorem xAt : ShAt D hs x hx (K.refl s) (shI D hs x) (shA D hs x hx) :=
  ⟨HRel.refl (shI D hs x).el, HRel.refl (shA D hs x hx).el⟩

/-- A raw shape presents the transports of its index and its shape. -/
theorem xT {u : K.P} (hu : K.le u s) :
    ShAt D hs x hx hu (iR D hs (shI D hs x) hu) (aR D hs (shI D hs x) (shA D hs x hx) hu) :=
  (xAt D x hx).res hu

end Args

/-- The local values of the motive of the universe. -/
abbrev NCm {p : K.P} {ℓI ℓA ℓB ℓW ℓ' : Nat} (lv : WLevel ℓI ℓA ℓB ℓW) (D : WSig (glueCore X) p ℓI ℓA ℓB)
    (M : KripkeMotive (glueCore X) (gW lv D) ℓ') :
    ∀ q (h : K.le q p) (z : Sec.{v, u} (WT D) q h) (j : Sec.{v, u} D.I.code.top.L q h),
      Cd.IWD (wIdx D) q h z j → ∀ s, K.le s q → Type (max v u) :=
  fun _ _ z j d => (mU lv D M z j d).L

/-- The codes of the motive of the universe. -/
abbrev Cm {p : K.P} {ℓI ℓA ℓB ℓW ℓ' : Nat} (lv : WLevel ℓI ℓA ℓB ℓW) (D : WSig (glueCore X) p ℓI ℓA ℓB)
    (M : KripkeMotive (glueCore X) (gW lv D) ℓ') :
    ∀ q (h : K.le q p) (z : Sec.{v, u} (WT D) q h) (j : Sec.{v, u} D.I.code.top.L q h)
      (d : Cd.IWD (wIdx D) q h z j), Cd X.Bs q (NCm lv D M q h z j d) :=
  fun _ _ z j d => (mU lv D M z j d).code

/-! ## Values of the motive at the element of a tree -/

section HEl

variable {p : K.P} {ℓI ℓA ℓB ℓW ℓ' : Nat} (lv : WLevel ℓI ℓA ℓB ℓW) (D : WSig (glueCore X) p ℓI ℓA ℓB)
  (M : KripkeMotive (glueCore X) (gW lv D) ℓ') {q : K.P} {h : K.le q p} {z : Sec.{v, u} (WT D) q h}
  {j : Sec.{v, u} D.I.code.top.L q h} (d : Cd.IWD (wIdx D) q h z j) (i : GEl (D.I.code.res h))
  (rj : Cd.rel D.I.code.top.code (D.I.code.res h).top.code q h (K.refl q) j i.val)

include rj in
theorem zI_of : HRel (D.I.code.res h).top (D.I.code.res h).top q (K.refl q) (K.refl q) (zI D z d.1).val i.val :=
  have m : HRel D.I.code.top (D.I.code.res h).top q h (K.refl q) j (zI D z d.1).val :=
    ⟨D.I.code.coh_top h, zI_rel D d.1 d.2⟩
  have m' : HRel D.I.code.top (D.I.code.res h).top q h (K.refl q) j i.val := ⟨D.I.code.coh_top h, rj⟩
  m.symm.trans m'

theorem zT_of : HRel ((gW lv D).fam h (zI D z d.1)).code.top ((gW lv D).fam h i).code.top q (K.refl q) (K.refl q)
    (zT lv D z d.1 d.2).val (ofTr lv h i z d.1 d.2 rj).val :=
  ofTr_hrel d.1 d.1 d.2 d.2 (zI_rel D d.1 d.2) rj (K.refl q) (K.refl q)
    (fam_eq (gW lv D) h h (K.refl q) _ _ (zI_of D d i rj)) (HRel.refl d.1)

/-- The code of the motive of the universe at a tree is the code of the motive at the element of the tree. -/
theorem mU_ofTr :
    Cd.eq (mU lv D M z j d).code (M.M h i (ofTr lv h i z d.1 d.2 rj)).code.top.code q (K.refl q) (K.refl q) :=
  mot_eq3 M h h (K.refl q) (K.refl q) _ _ _ _ (zI_of D d i rj) (zT_of lv D d i rj)

/-- A raw value of the motive of the universe as a value of the motive at the element of the tree: the cast. -/
def hEl (w : Sec.{v, u} (mU lv D M z j d).L q (K.refl q)) (hw : Cd.el (mU lv D M z j d).code q (K.refl q) w) :
    GEl (M.M h i (ofTr lv h i z d.1 d.2 rj)).code :=
  ⟨Cd.coe X.am (mU lv D M z j d).ok (M.M h i (ofTr lv h i z d.1 d.2 rj)).code.top.ok (mU_ofTr lv D M d i rj) w hw,
    Cd.coe_el X.am (mU lv D M z j d).ok (M.M h i (ofTr lv h i z d.1 d.2 rj)).code.top.ok (mU_ofTr lv D M d i rj)
      hw⟩

theorem hEl_hrel (w : Sec.{v, u} (mU lv D M z j d).L q (K.refl q))
    (hw : Cd.el (mU lv D M z j d).code q (K.refl q) w) :
    HRel (mU lv D M z j d) (M.M h i (ofTr lv h i z d.1 d.2 rj)).code.top q (K.refl q) (K.refl q) w
      (hEl lv D M d i rj w hw).val :=
  HRel.coe X.am (mU_ofTr lv D M d i rj) hw

end HEl

/-! ## The subtrees and the induction hypotheses of the class, from a node of the universe -/

section Alg

variable {p : K.P} {ℓI ℓA ℓB ℓW ℓ' : Nat} (lv : WLevel ℓI ℓA ℓB ℓW) (D : WSig (glueCore X) p ℓI ℓA ℓB)
  (M : KripkeMotive (glueCore X) (gW lv D) ℓ') {s : K.P} {hs : K.le s p} (x : Sec.{v, u} (wShL D) s hs)
  (hx : wDom D s hs x) (F : Cd.WFam (wCd_ok D) x hx) (Cc : Cd.WCoh (wCd_ok D) x hx F)
  (HF : Cd.WInp (wIdx D) (wCd_ok D) x hx F)

/-- The tree at a position of the signature. -/
abbrev fAt {u : K.P} (hu : K.le u s) (b : GEl (PB D hs (shI D hs x) (shA D hs x hx) hu).code) :
    Sec.{v, u} (WT D) u (K.trans hu hs) :=
  F s (K.refl s) u hu ((xT D x hx hu).raw b) ((xT D x hx hu).raw_el b)

include Cc HF in
/-- The tree at a position of the signature is in the domain of the motive. -/
theorem fAt_d {u : K.P} (hu : K.le u s) (b : GEl (PB D hs (shI D hs x) (shA D hs x hx) hu).code) :
    Cd.IWD (wIdx D) u (K.trans hu hs) (fAt D x hx F hu b)
      (wInp D hs x hx hu ((xT D x hx hu).raw b) ((xT D x hx hu).raw_el b)).raw :=
  ⟨Cc.1 s (K.refl s) u hu _ _, HF s (K.refl s) u hu _ _⟩

/-- The positions of a raw shape at two stages, from related positions of the signature, are related. -/
theorem xraw_rel {u w : K.P} (hu : K.le u s) (kw : K.le w u)
    (b : GEl (PB D hs (shI D hs x) (shA D hs x hx) hu).code)
    (b' : GEl (PB D hs (shI D hs x) (shA D hs x hx) (K.trans kw hu)).code)
    (rb : HRel (PB D hs (shI D hs x) (shA D hs x hx) hu).code.top
      (PB D hs (shI D hs x) (shA D hs x hx) (K.trans kw hu)).code.top w kw (K.refl w) (rs b.val kw) b'.val) :
    HRel (wPosU D s hs x hx) (wPosU D s hs x hx) w (K.trans kw hu) (K.trans kw hu) (rs ((xT D x hx hu).raw b) kw)
      ((xT D x hx (K.trans kw hu)).raw b') :=
  (((xT D x hx hu).raw_hrel b).symm.mono w kw).trans (rb.trans ((xT D x hx (K.trans kw hu)).raw_hrel b'))

/-- The indices of the subtrees at a position and at a related position of a later stage are related. -/
theorem srcR_hrel {q : K.P} (h : K.le q p) (i : GEl (D.I.code.res h)) (a : GEl (D.A.fam h i).code) {u w : K.P}
    (hu : K.le u q) (kw : K.le w u) (b : GEl (PB D h i a hu).code) (b' : GEl (PB D h i a (K.trans kw hu)).code)
    (rb : HRel (PB D h i a hu).code.top (PB D h i a (K.trans kw hu)).code.top w kw (K.refl w) (rs b.val kw)
      b'.val) :
    HRel (D.I.code.res (K.trans hu h)).top (D.I.code.res (K.trans (K.trans kw hu) h)).top w kw (K.refl w)
      (rs (D.src (K.trans hu h) (iR D h i hu) (aR D h i a hu) b).val kw)
      (D.src (K.trans (K.trans kw hu) h) (iR D h i (K.trans kw hu)) (aR D h i a (K.trans kw hu)) b').val :=
  D.src_hrel (K.trans hu h) kw (iR D h i hu) (aR D h i a hu) b (iR D h i (K.trans kw hu))
    (aR D h i a (K.trans kw hu)) b'
    (((resR_hrel h hu i).symm.mono w kw).trans (resR_hrel h (K.trans kw hu) i))
    (((resA_hrel D h hu i a).symm.mono w kw).trans (resA_hrel D h (K.trans kw hu) i a)) rb

/-- **The subtrees of the class of a node of the universe**: at a position, the element of the tree at its cast
back. -/
def cOf : WChildren (glueCore X) D (gW lv D) hs (shI D hs x) (shA D hs x hx) where
  f := fun {_} hu b => ofTr lv (K.trans hu hs) _ (fAt D x hx F hu b) (fAt_d D x hx F Cc HF hu b).1
    (fAt_d D x hx F Cc HF hu b).2 ((xT D x hx hu).inp_raw b)
  coh := fun {u w} h' h'' b b' rb =>
    have Rb := ofAlong rb
    have m : HRel (WU D) (WU D) w (K.trans h'' (K.trans h' hs)) (K.trans (K.refl w) (K.trans (K.trans h'' h') hs))
        (rs (fAt D x hx F h' b) h'') (rs (fAt D x hx F (K.trans h'' h') b') (K.refl w)) :=
      ⟨Cd.ok_refl _ (wCd_ok D) w _, Cc.2 s (K.refl s) u h' _ _ s (K.refl s) w (K.trans h'' h') _ _ w h'' (K.refl w)
        (xraw_rel D x hx h' h'' b b' Rb).2⟩
    toAlong (ofTr_hrel (fAt_d D x hx F Cc HF h' b).1 (fAt_d D x hx F Cc HF (K.trans h'' h') b').1
      (fAt_d D x hx F Cc HF h' b).2 (fAt_d D x hx F Cc HF (K.trans h'' h') b').2 ((xT D x hx h').inp_raw b)
      ((xT D x hx (K.trans h'' h')).inp_raw b') h'' (K.refl w)
      (fam_eq (gW lv D) (K.trans h' hs) (K.trans (K.trans h'' h') hs) h'' _ _
        (srcR_hrel D hs (shI D hs x) (shA D hs x hx) h' h'' b b' Rb)) m)

variable (ψ : Cd.IWHyp (wIdx D) (NCm lv D M) (wCd_ok D) x hx F Cc HF)
  (gd : Cd.IWGood (wIdx D) (Cm lv D M) (wCd_ok D) x hx F Cc HF ψ)

/-- The hypothesis at a position of the signature. -/
abbrev pAt {u : K.P} (hu : K.le u s) (b : GEl (PB D hs (shI D hs x) (shA D hs x hx) hu).code) :
    Sec.{v, u} (mU lv D M (fAt D x hx F hu b) _ (fAt_d D x hx F Cc HF hu b)).L u (K.refl u) :=
  ψ s (K.refl s) u hu ((xT D x hx hu).raw b) ((xT D x hx hu).raw_el b)

/-- **The induction hypotheses of the class of a node of the universe**: the casts of the hypotheses. -/
def ihOf : WHyps (glueCore X) (glueWFormer X) lv D M hs (shI D hs x) (shA D hs x hx) (cOf lv D x hx F Cc HF) where
  f := fun {_} hu b => hEl lv D M (fAt_d D x hx F Cc HF hu b) _ ((xT D x hx hu).inp_raw b)
    (pAt lv D M x hx F Cc HF ψ hu b) (gd.1 s (K.refl s) _ hu _ _)
  coh := fun {u w} h' h'' b b' rb =>
    have Rb := ofAlong rb
    have rp := xraw_rel D x hx h' h'' b b' Rb
    have m : HRel (mU lv D M (fAt D x hx F h' b) _ (fAt_d D x hx F Cc HF h' b))
        (mU lv D M (fAt D x hx F (K.trans h'' h') b') _ (fAt_d D x hx F Cc HF (K.trans h'' h') b')) w h''
        (K.refl w) (rs (pAt lv D M x hx F Cc HF ψ h' b) h'')
        (rs (pAt lv D M x hx F Cc HF ψ (K.trans h'' h') b') (K.refl w)) :=
      ⟨mU_eq lv D M _ _ h'' (K.refl w)
          (Cc.2 s (K.refl s) u h' _ _ s (K.refl s) w (K.trans h'' h') _ _ w h'' (K.refl w) rp.2),
        gd.2 s (K.refl s) u h' _ _ s (K.refl s) w (K.trans h'' h') _ _ w h'' (K.refl w) rp.2⟩
    toAlong ((((hEl_hrel lv D M (fAt_d D x hx F Cc HF h' b) _ ((xT D x hx h').inp_raw b)
      (pAt lv D M x hx F Cc HF ψ h' b) (gd.1 s (K.refl s) _ h' _ _)).symm.mono w h'').trans m).trans
      (hEl_hrel lv D M (fAt_d D x hx F Cc HF (K.trans h'' h') b') _ ((xT D x hx (K.trans h'' h')).inp_raw b')
        (pAt lv D M x hx F Cc HF ψ (K.trans h'' h') b') (gd.1 s (K.refl s) _ (K.trans h'' h') _ _)))

include Cc HF in
/-- **The node of the model at the subtrees of a node of the universe is the node of the universe.** -/
theorem node_cOf : HRel (WU D) (WU D) s hs hs (Cd.wsup (wCd_ok D) x hx F)
    (node lv D hs (shI D hs x) (shA D hs x hx) (cOf lv D x hx F Cc HF)) := by
  have rx : Cd.rel (wShape D) (wShape D) s (K.trans (K.refl s) hs) (K.trans (K.refl s) hs) (rs x (K.refl s))
      (rs (nx D hs (shI D hs x) (shA D hs x hx)) (K.refl s)) :=
    sh_rel_of D hx (nx_el D hs _ _) (K.refl s) (K.refl s) (nx_I D hs _ _).symm (nx_A D hs _ _).symm
  refine ⟨Cd.ok_refl _ (wCd_ok D) s hs, Cd.wsup_rel (wCd_ok D) x hx F (nx D hs _ _) (nx_el D hs _ _)
    (nF lv D hs _ _ (cOf lv D x hx F Cc HF)) Cc.1 (nC lv D hs _ _ (cOf lv D x hx F Cc HF)).1 rx ?_⟩
  intro s₁ k u ku y e s₂ k' u' ku' y' e' w kw kw' ry
  have ey : HRel (wPosU D s₁ (K.trans k hs) (rs x k) (Cd.el_mono _ hx s₁ k))
      (NP D hs (shI D hs x) (shA D hs x hx) k') w (K.trans kw ku) (K.trans kw' ku') (rs y kw) (rs y' kw') :=
    ⟨wPos_eq2 D _ _ _ _ _ _ (K.trans kw ku) (K.trans kw' ku')
      (Cd.rel_mono _ _ s _ _ _ _ rx w (K.trans (K.trans kw ku) k)), ry⟩
  have r2 := ((nxS D hs (shI D hs x) (shA D hs x hx) k' ku').pos_hrel y' e').mono w kw'
  have r3 := ((xT D x hx (K.trans ku' k')).raw_hrel
    ((nxS D hs (shI D hs x) (shA D hs x hx) k' ku').pos y' e')).mono w kw'
  have rp := ey.trans (r2.trans r3)
  have m1 : HRel (WU D) (WU D) w (K.trans kw (K.trans ku (K.trans k hs)))
      (K.trans kw' (K.trans (K.trans ku' k') hs)) (rs (F s₁ k u ku y e) kw)
      (rs (fAt D x hx F (K.trans ku' k') ((nxS D hs (shI D hs x) (shA D hs x hx) k' ku').pos y' e')) kw') :=
    ⟨Cd.ok_refl _ (wCd_ok D) w _, Cc.2 s₁ k u ku y e s (K.refl s) u' (K.trans ku' k') _ _ w kw kw' rp.2⟩
  have m2 : HRel (WU D) (WU D) u' (K.trans (K.trans ku' k') hs) (K.trans (K.trans ku' k') hs)
      (tr ((cOf lv D x hx F Cc HF).f (K.trans ku' k')
        ((nxS D hs (shI D hs x) (shA D hs x hx) k' ku').pos y' e')))
      (fAt D x hx F (K.trans ku' k') ((nxS D hs (shI D hs x) (shA D hs x hx) k' ku').pos y' e')) :=
    tr_ofTr _ (fAt_d D x hx F Cc HF (K.trans ku' k') _).1 (fAt_d D x hx F Cc HF (K.trans ku' k') _).2
      ((xT D x hx (K.trans ku' k')).inp_raw _)
  exact (m1.trans (m2.symm.mono w kw')).2

/-- The code of the motive of the universe at a node is the code of the motive at the node of the model. -/
theorem stp_eq :
    Cd.eq (mU lv D M (Cd.wsup (wCd_ok D) x hx F) _ (Cd.IWD.node (wI_ok D) (wCd_ok D) x hx F Cc HF)).code
      (M.M hs (shI D hs x) (sup lv D hs (shI D hs x) (shA D hs x hx) (cOf lv D x hx F Cc HF))).code.top.code s
      (K.refl s) (K.refl s) :=
  have dn := Cd.IWD.node (wI_ok D) (wCd_ok D) x hx F Cc HF
  have rj : Cd.rel D.I.code.top.code (D.I.code.res hs).top.code s hs (K.refl s) (Cd.sfst x) (shI D hs x).val :=
    (GEl.ofRaw_hrel D.I.code hs _ _).2
  have rI := zI_of D dn (shI D hs x) rj
  mot_eq3 M hs hs (K.refl s) (K.refl s) _ _ _ _ rI
    (ofTr_hrel dn.1 (node_el lv D hs _ _ (cOf lv D x hx F Cc HF)) dn.2
      (node_wis lv D hs _ _ (cOf lv D x hx F Cc HF)) (zI_rel D dn.1 dn.2) (shI D hs x).raw_hrel.symm.2 (K.refl s)
      (K.refl s) (fam_eq (gW lv D) hs hs (K.refl s) _ _ rI) (node_cOf lv D x hx F Cc HF))

variable (g : WAlg (glueCore X) (glueWFormer X) lv D M)

/-- The value of the algebra of the class at a node of the universe. -/
abbrev gAt : GEl (M.M hs (shI D hs x) (sup lv D hs (shI D hs x) (shA D hs x hx) (cOf lv D x hx F Cc HF))).code :=
  g.f hs (shI D hs x) (shA D hs x hx) (cOf lv D x hx F Cc HF) (ihOf lv D M x hx F Cc HF ψ gd)

/-- **The step of the algebra of the universe**: the cast of the value of the algebra of the class. -/
def stp : Sec.{v, u} (mU lv D M (Cd.wsup (wCd_ok D) x hx F) _
    (Cd.IWD.node (wI_ok D) (wCd_ok D) x hx F Cc HF)).L s (K.refl s) :=
  Cd.coe X.am (M.M hs (shI D hs x) (sup lv D hs (shI D hs x) (shA D hs x hx) (cOf lv D x hx F Cc HF))).code.top.ok
    (mU lv D M (Cd.wsup (wCd_ok D) x hx F) _ (Cd.IWD.node (wI_ok D) (wCd_ok D) x hx F Cc HF)).ok
    (Cd.eq_symm _ _ (stp_eq lv D M x hx F Cc HF)) (gAt lv D M x hx F Cc HF ψ gd g).val
    (gAt lv D M x hx F Cc HF ψ gd g).el

theorem stp_el : Cd.el (mU lv D M (Cd.wsup (wCd_ok D) x hx F) _
    (Cd.IWD.node (wI_ok D) (wCd_ok D) x hx F Cc HF)).code s (K.refl s) (stp lv D M x hx F Cc HF ψ gd g) :=
  Cd.coe_el X.am _ _ _ _

theorem stp_hrel :
    HRel (M.M hs (shI D hs x) (sup lv D hs (shI D hs x) (shA D hs x hx) (cOf lv D x hx F Cc HF))).code.top
      (mU lv D M (Cd.wsup (wCd_ok D) x hx F) _ (Cd.IWD.node (wI_ok D) (wCd_ok D) x hx F Cc HF)) s (K.refl s)
      (K.refl s) (gAt lv D M x hx F Cc HF ψ gd g).val (stp lv D M x hx F Cc HF ψ gd g) :=
  HRel.coe X.am (Cd.eq_symm _ _ (stp_eq lv D M x hx F Cc HF)) (gAt lv D M x hx F Cc HF ψ gd g).el

/-- **The steps at two nodes of two stages are related**, when the shapes are related and, at related positions of
one stage, the sections of subtrees and the hypotheses are related. Both `step_rel` and `step_res` are instances. -/
theorem stp_coh {t : K.P} (kt : K.le t s) (x' : Sec.{v, u} (wShL D) t (K.trans kt hs))
    (hx' : wDom D t (K.trans kt hs) x') (F' : Cd.WFam (wCd_ok D) x' hx') (Cc' : Cd.WCoh (wCd_ok D) x' hx' F')
    (HF' : Cd.WInp (wIdx D) (wCd_ok D) x' hx' F')
    (ψ' : Cd.IWHyp (wIdx D) (NCm lv D M) (wCd_ok D) x' hx' F' Cc' HF')
    (gd' : Cd.IWGood (wIdx D) (Cm lv D M) (wCd_ok D) x' hx' F' Cc' HF' ψ')
    (rx : Cd.rel (wShape D) (wShape D) t (K.trans kt hs) (K.trans kt hs) (rs x kt) x')
    (hh : ∀ w (hw : K.le w s) (hw' : K.le w t) (y : Sec.{v, u} (wPosU D s hs x hx).L w hw)
      (e : Cd.el (wPos D s hs x hx) w hw y) (y' : Sec.{v, u} (wPosU D t (K.trans kt hs) x' hx').L w hw')
      (e' : Cd.el (wPos D t (K.trans kt hs) x' hx') w hw' y'),
      Cd.rel (wPos D s hs x hx) (wPos D t (K.trans kt hs) x' hx') w hw hw' y y' →
      Cd.rel (WU D).code (WU D).code w (K.trans hw hs) (K.trans hw' (K.trans kt hs)) (F s (K.refl s) w hw y e)
          (F' t (K.refl t) w hw' y' e') ∧
        Cd.rel (mU lv D M (F s (K.refl s) w hw y e) _ ⟨Cc.1 s (K.refl s) w hw y e, HF s (K.refl s) w hw y e⟩).code
          (mU lv D M (F' t (K.refl t) w hw' y' e') _
            ⟨Cc'.1 t (K.refl t) w hw' y' e', HF' t (K.refl t) w hw' y' e'⟩).code w (K.refl w) (K.refl w)
          (ψ s (K.refl s) w hw y e) (ψ' t (K.refl t) w hw' y' e')) :
    HRel (mU lv D M (Cd.wsup (wCd_ok D) x hx F) _ (Cd.IWD.node (wI_ok D) (wCd_ok D) x hx F Cc HF))
      (mU lv D M (Cd.wsup (wCd_ok D) x' hx' F') _ (Cd.IWD.node (wI_ok D) (wCd_ok D) x' hx' F' Cc' HF')) t kt
      (K.refl t) (rs (stp lv D M x hx F Cc HF ψ gd g) kt) (stp lv D M x' hx' F' Cc' HF' ψ' gd' g) := by
  have ri := shI_res D hs kt hx hx' rx
  have ra := shA_res D hs kt hx hx' rx
  have G := g.coh hs kt (shI D hs x) (shA D hs x hx) (cOf lv D x hx F Cc HF) (ihOf lv D M x hx F Cc HF ψ gd)
    (shI D (K.trans kt hs) x') (shA D (K.trans kt hs) x' hx') (cOf lv D x' hx' F' Cc' HF')
    (ihOf lv D M x' hx' F' Cc' HF' ψ' gd') (toAlong ri) (toAlong ra) ?_
  · exact ((stp_hrel lv D M x hx F Cc HF ψ gd g).symm.mono t kt).trans
      ((ofAlong G).trans (stp_hrel lv D M x' hx' F' Cc' HF' ψ' gd' g))
  · intro w h'' b b' rb
    have Rb := ofRel rb
    have rpos : HRel (wPosU D s hs x hx) (wPosU D t (K.trans kt hs) x' hx') w (K.trans h'' kt) h''
        ((xT D x hx (K.trans h'' kt)).raw b) ((xT D x' hx' h'').raw b') :=
      ((xT D x hx (K.trans h'' kt)).raw_hrel b).symm.trans (Rb.trans ((xT D x' hx' h'').raw_hrel b'))
    have P := hh w (K.trans h'' kt) h'' _ ((xT D x hx (K.trans h'' kt)).raw_el b) _
      ((xT D x' hx' h'').raw_el b') rpos.2
    have rI' : HRel (D.I.code.res (K.trans (K.trans h'' kt) hs)).top
        (D.I.code.res (K.trans h'' (K.trans kt hs))).top w (K.refl w) (K.refl w)
        (iR D hs (shI D hs x) (K.trans h'' kt)).val (iR D (K.trans kt hs) (shI D (K.trans kt hs) x') h'').val :=
      (resR_hrel hs (K.trans h'' kt) (shI D hs x)).symm.trans
        ((ri.mono w h'').trans (resR_hrel (K.trans kt hs) h'' (shI D (K.trans kt hs) x')))
    have rA' : HRel (D.A.fam (K.trans (K.trans h'' kt) hs) (iR D hs (shI D hs x) (K.trans h'' kt))).code.top
        (D.A.fam (K.trans h'' (K.trans kt hs)) (iR D (K.trans kt hs) (shI D (K.trans kt hs) x') h'')).code.top w
        (K.refl w) (K.refl w) (aR D hs (shI D hs x) (shA D hs x hx) (K.trans h'' kt)).val
        (aR D (K.trans kt hs) (shI D (K.trans kt hs) x') (shA D (K.trans kt hs) x' hx') h'').val :=
      (resA_hrel D hs (K.trans h'' kt) (shI D hs x) (shA D hs x hx)).symm.trans
        ((ra.mono w h'').trans (resA_hrel D (K.trans kt hs) h'' (shI D (K.trans kt hs) x')
          (shA D (K.trans kt hs) x' hx')))
    have Esrc := D.src_hrel (K.trans (K.trans h'' kt) hs) (K.refl w) _ _ b _ _ b' rI' rA' Rb
    have mW : HRel (WU D) (WU D) w (K.trans (K.trans h'' kt) hs) (K.trans h'' (K.trans kt hs))
        (fAt D x hx F (K.trans h'' kt) b) (fAt D x' hx' F' h'' b') := ⟨Cd.ok_refl _ (wCd_ok D) w _, P.1⟩
    have RC := ofTr_hrel (fAt_d D x hx F Cc HF (K.trans h'' kt) b).1 (fAt_d D x' hx' F' Cc' HF' h'' b').1
      (fAt_d D x hx F Cc HF (K.trans h'' kt) b).2 (fAt_d D x' hx' F' Cc' HF' h'' b').2
      ((xT D x hx (K.trans h'' kt)).inp_raw b) ((xT D x' hx' h'').inp_raw b') (K.refl w) (K.refl w)
      (fam_eq (gW lv D) _ _ (K.refl w) _ _ Esrc) mW
    have m : HRel (mU lv D M (fAt D x hx F (K.trans h'' kt) b) _ (fAt_d D x hx F Cc HF (K.trans h'' kt) b))
        (mU lv D M (fAt D x' hx' F' h'' b') _ (fAt_d D x' hx' F' Cc' HF' h'' b')) w (K.refl w) (K.refl w)
        (pAt lv D M x hx F Cc HF ψ (K.trans h'' kt) b) (pAt lv D M x' hx' F' Cc' HF' ψ' h'' b') :=
      ⟨mU_eq lv D M _ _ (K.refl w) (K.refl w) P.1, P.2⟩
    exact ⟨toRel RC, toRel (((hEl_hrel lv D M (fAt_d D x hx F Cc HF (K.trans h'' kt) b) _
      ((xT D x hx (K.trans h'' kt)).inp_raw b) (pAt lv D M x hx F Cc HF ψ (K.trans h'' kt) b)
      (gd.1 s (K.refl s) _ (K.trans h'' kt) _ _)).symm.trans m).trans
      (hEl_hrel lv D M (fAt_d D x' hx' F' Cc' HF' h'' b') _ ((xT D x' hx' h'').inp_raw b')
        (pAt lv D M x' hx' F' Cc' HF' ψ' h'' b') (gd'.1 t (K.refl t) _ h'' _ _)))⟩

end Alg

/-! ## The algebra of the universe and the recursor -/

section Elim

variable {p : K.P} {ℓI ℓA ℓB ℓW ℓ' : Nat} (lv : WLevel ℓI ℓA ℓB ℓW) (D : WSig (glueCore X) p ℓI ℓA ℓB)
  (M : KripkeMotive (glueCore X) (gW lv D) ℓ') (g : WAlg (glueCore X) (glueWFormer X) lv D M)

/-- **The algebra of the universe of an algebra of the class.** -/
def alg : Cd.IWAlg (wIdx D) (Cm lv D M) (wI_ok D) (wCd_ok D) where
  step := fun _ _ x hx F Cc HF ψ gd => stp lv D M x hx F Cc HF ψ gd g
  step_el := fun _ _ x hx F Cc HF ψ gd => stp_el lv D M x hx F Cc HF ψ gd g
  step_rel := fun s _ x hx F Cc HF ψ x' hx' F' Cc' HF' ψ' gd gd' r hh =>
    (stp_coh lv D M x hx F Cc HF ψ gd g (K.refl s) x' hx' F' Cc' HF' ψ' gd' r
      (fun w hw hw' y e y' e' ry =>
        hh s (K.refl s) w hw y e s (K.refl s) w hw' y' e' w (K.refl w) (K.refl w) ry)).2
  step_res := fun s hs x hx F Cc HF ψ gd t kt =>
    (stp_coh lv D M x hx F Cc HF ψ gd g kt (rs x kt) (Cd.el_mono _ hx t kt) (fun s' k => F s' (K.trans k kt))
      (Cc.res kt) (HF.res kt) (fun s' k => ψ s' (K.trans k kt)) (gd.res kt)
      (Cd.rel_mono _ _ s hs hs x x (Cd.el_rel _ hx) t kt)
      (fun w hw hw' y e y' e' ry =>
        ⟨Cc.2 s (K.refl s) w hw y e t kt w hw' y' e' w (K.refl w) (K.refl w) ry,
          gd.2 s (K.refl s) w hw y e t kt w hw' y' e' w (K.refl w) (K.refl w) ry⟩)).2

variable {q : K.P} {h : K.le q p} {i : GEl (D.I.code.res h)}

/-- The tree of an element is in the domain of the motive. -/
theorem trD (x : GEl ((gW lv D).fam h i).code) : Cd.IWD (wIdx D) q h (tr x) i.raw :=
  ⟨tr_el x, tr_wis x⟩

/-- The eliminator of the universe at the tree of an element. -/
abbrev iw (x : GEl ((gW lv D).fam h i).code) : Sec.{v, u} (mU lv D M (tr x) i.raw (trD lv D x)).L q (K.refl q) :=
  Cd.iwelim X.am (wI_ok D) (wCd_ok D) (mC lv D M) (alg lv D M g) (tr x) (tr_el x) i.raw (tr_wis x)

theorem iw_el (x : GEl ((gW lv D).fam h i).code) :
    Cd.el (mU lv D M (tr x) i.raw (trD lv D x)).code q (K.refl q) (iw lv D M g x) :=
  Cd.iwelim_el X.am (wI_ok D) (wCd_ok D) (mC lv D M) (alg lv D M g) (tr x) (tr_el x) i.raw (tr_wis x)

/-- The code of the motive of the universe at the tree of an element is the code of the motive at the element. -/
theorem elim_eq (x : GEl ((gW lv D).fam h i).code) :
    Cd.eq (mU lv D M (tr x) i.raw (trD lv D x)).code (M.M h i x).code.top.code q (K.refl q) (K.refl q) :=
  mot_eq3 M h h (K.refl q) (K.refl q) _ _ _ _ (zI_tr x) (zT_tr x)

variable (h i) in
/-- **The recursor of the indexed W-type of the model**: the cast of the eliminator of the universe at the tree of
the element. -/
def elim (x : GEl ((gW lv D).fam h i).code) : GEl (M.M h i x).code :=
  ⟨Cd.coe X.am (mU lv D M (tr x) i.raw (trD lv D x)).ok (M.M h i x).code.top.ok (elim_eq lv D M x)
      (iw lv D M g x) (iw_el lv D M g x),
    Cd.coe_el X.am (mU lv D M (tr x) i.raw (trD lv D x)).ok (M.M h i x).code.top.ok (elim_eq lv D M x)
      (iw_el lv D M g x)⟩

theorem elim_hrel (x : GEl ((gW lv D).fam h i).code) :
    HRel (mU lv D M (tr x) i.raw (trD lv D x)) (M.M h i x).code.top q (K.refl q) (K.refl q) (iw lv D M g x)
      (elim lv D M g h i x).val :=
  HRel.coe X.am (elim_eq lv D M x) (iw_el lv D M g x)

end Elim

section ElimRes

variable {p : K.P} {ℓI ℓA ℓB ℓW ℓ' : Nat} (lv : WLevel ℓI ℓA ℓB ℓW) (D : WSig (glueCore X) p ℓI ℓA ℓB)
  (M : KripkeMotive (glueCore X) (gW lv D) ℓ') (g : WAlg (glueCore X) (glueWFormer X) lv D M)

/-- **The recursor at two related elements of two stages**: the values are related below both. -/
theorem elim_hrel2 {s s' t : K.P} {hs : K.le s p} {hs' : K.le s' p} {i : GEl (D.I.code.res hs)}
    {i' : GEl (D.I.code.res hs')} (x : GEl ((gW lv D).fam hs i).code) (x' : GEl ((gW lv D).fam hs' i').code)
    (kt : K.le t s) (kt' : K.le t s')
    (R : HRel ((gW lv D).fam hs i).code.top ((gW lv D).fam hs' i').code.top t kt kt' (rs x.val kt)
      (rs x'.val kt')) :
    HRel (M.M hs i x).code.top (M.M hs' i' x').code.top t kt kt' (rs (elim lv D M g hs i x).val kt)
      (rs (elim lv D M g hs' i' x').val kt') :=
  have Rt := (tr_of_hrel x x' kt kt' R).2
  have m : HRel (mU lv D M (tr x) i.raw (trD lv D x)) (mU lv D M (tr x') i'.raw (trD lv D x')) t kt kt'
      (rs (iw lv D M g x) kt) (rs (iw lv D M g x') kt') :=
    ⟨mU_eq lv D M (trD lv D x) (trD lv D x') kt kt' Rt,
      Cd.iwelim_rel_res X.am (wI_ok D) (wCd_ok D) (mC lv D M) (alg lv D M g) (tr_el x) (tr_el x') (tr_wis x)
        (tr_wis x') kt kt' Rt⟩
  (((elim_hrel lv D M g x).symm.mono t kt).trans m).trans ((elim_hrel lv D M g x').mono t kt')

/-- **The clause `FullW.elim_res`.** -/
theorem elim_res {q s : K.P} (h : K.le q p) (h' : K.le s q) (i : GEl (D.I.code.res h))
    (x : GEl ((gW lv D).fam h i).code) (i' : GEl (D.I.code.res (K.trans h' h)))
    (x' : GEl ((gW lv D).fam (K.trans h' h) i').code)
    (rx : Related (glueSetoid X s) (A := ((gW lv D).fam h i).res h') (B := (gW lv D).fam (K.trans h' h) i')
      (gResEl h' x) x') :
    Related (glueSetoid X s) (A := (M.M h i x).res h') (B := M.M (K.trans h' h) i' x')
      (gResEl h' (elim lv D M g h i x)) (elim lv D M g (K.trans h' h) i' x') :=
  toAlong (elim_hrel2 lv D M g x x' h' (K.refl s) (ofAlong rx))

end ElimRes

/-! ## The computation rule -/

section ElimSup

variable {p : K.P} {ℓI ℓA ℓB ℓW ℓ' : Nat} (lv : WLevel ℓI ℓA ℓB ℓW) (D : WSig (glueCore X) p ℓI ℓA ℓB)
  (M : KripkeMotive (glueCore X) (gW lv D) ℓ') (g : WAlg (glueCore X) (glueWFormer X) lv D M)

/-- The element of the tree of an element, at any index at which the tree is well-indexed, is the element. -/
theorem ofTr_tr {s : K.P} {hs : K.le s p} {i₀ : GEl (D.I.code.res hs)} (y : GEl ((gW lv D).fam hs i₀).code)
    (i₁ : GEl (D.I.code.res hs)) {j : Sec.{v, u} D.I.code.top.L s hs} (H : Cd.WIS (wIdx D) (tr y) j)
    (rj : Cd.rel D.I.code.top.code (D.I.code.res hs).top.code s hs (K.refl s) j i₁.val) :
    HRel ((gW lv D).fam hs i₁).code.top ((gW lv D).fam hs i₀).code.top s (K.refl s) (K.refl s)
      (ofTr lv hs i₁ (tr y) (tr_el y) H rj).val y.val :=
  have m : HRel D.I.code.top (D.I.code.res hs).top s hs (K.refl s) j i₁.val := ⟨D.I.code.coh_top hs, rj⟩
  have m' : HRel D.I.code.top D.I.code.top s hs hs j i₀.raw :=
    ⟨Cd.ok_refl _ (wI_ok D) s hs, Cd.WIS_unique (wIdx D) X.am (wI_ok D) (wCd_ok D) (tr_el y) H (tr_wis y)⟩
  have rI : HRel (D.I.code.res hs).top (D.I.code.res hs).top s (K.refl s) (K.refl s) i₁.val i₀.val :=
    m.symm.trans (m'.trans i₀.raw_hrel.symm)
  hrel_of_tr (ofTr lv hs i₁ (tr y) (tr_el y) H rj) y (K.refl s) (K.refl s)
    (fam_eq (gW lv D) hs hs (K.refl s) i₁ i₀ rI) (tr_ofTr _ _ _ _)

variable {q : K.P} (h : K.le q p) (i : GEl (D.I.code.res h)) (a : GEl (D.A.fam h i).code)
  (c : WChildren (glueCore X) D (gW lv D) h i a)

/-- The position of the shape of a position of the shape of the raw shape of the node. -/
abbrev b2 {w : K.P} (hu : K.le w q)
    (b : GEl (PB D h (shI D h (nx D h i a)) (shA D h (nx D h i a) (nx_el D h i a)) hu).code) :
    GEl (PB D h i a hu).code :=
  (nxS D h i a (K.refl q) hu).pos ((xT D (nx D h i a) (nx_el D h i a) hu).raw b)
    ((xT D (nx D h i a) (nx_el D h i a) hu).raw_el b)

theorem b2_hrel {w : K.P} (hu : K.le w q)
    (b : GEl (PB D h (shI D h (nx D h i a)) (shA D h (nx D h i a) (nx_el D h i a)) hu).code) :
    HRel (PB D h i a hu).code.top (PB D h (shI D h (nx D h i a)) (shA D h (nx D h i a) (nx_el D h i a)) hu).code.top
      w (K.refl w) (K.refl w) (b2 D h i a hu b).val b.val :=
  have r1 : HRel (wPosU D q h (nx D h i a) (nx_el D h i a)) (PB D h i a hu).code.top w hu (K.refl w)
      ((xT D (nx D h i a) (nx_el D h i a) hu).raw b) (b2 D h i a hu b).val :=
    (nxS D h i a (K.refl q) hu).pos_hrel _ _
  r1.symm.trans ((xT D (nx D h i a) (nx_el D h i a) hu).raw_hrel b).symm

/-- The subtrees of the class of the node of the universe of a node of the model are the subtrees of the node. -/
theorem sup_c {w : K.P} (hu : K.le w q)
    (b : GEl (PB D h (shI D h (nx D h i a)) (shA D h (nx D h i a) (nx_el D h i a)) hu).code)
    (b' : GEl (PB D h i a hu).code)
    (Rb : HRel (PB D h (shI D h (nx D h i a)) (shA D h (nx D h i a) (nx_el D h i a)) hu).code.top
      (PB D h i a hu).code.top w (K.refl w) (K.refl w) b.val b'.val) :
    HRel (CF lv D h (shI D h (nx D h i a)) (shA D h (nx D h i a) (nx_el D h i a)) hu b).code.top
      (CF lv D h i a hu b').code.top w (K.refl w) (K.refl w)
      ((cOf lv D (nx D h i a) (nx_el D h i a) (nF lv D h i a c) (nC lv D h i a c) (nH lv D h i a c)).f hu b).val
      (c.f hu b').val :=
  (ofTr_tr lv D (c.f hu (b2 D h i a hu b)) _
    (fAt_d D (nx D h i a) (nx_el D h i a) (nF lv D h i a c) (nC lv D h i a c) (nH lv D h i a c) hu b).2
    ((xT D (nx D h i a) (nx_el D h i a) hu).inp_raw b)).trans
    (cf_hrel lv D h i a c hu (K.refl w) (b2 D h i a hu b) b' ((b2_hrel D h i a hu b).trans Rb))

/-- The recursive calls at the sections of subtrees of the node. -/
abbrev psiS : Cd.IWHyp (wIdx D) (NCm lv D M) (wCd_ok D) (nx D h i a) (nx_el D h i a) (nF lv D h i a c)
    (nC lv D h i a c) (nH lv D h i a c) :=
  fun s k u ku y e => Cd.iwelim X.am (wI_ok D) (wCd_ok D) (mC lv D M) (alg lv D M g) (nF lv D h i a c s k u ku y e)
    ((nC lv D h i a c).1 s k u ku y e) _ (nH lv D h i a c s k u ku y e)

theorem gdS : Cd.IWGood (wIdx D) (Cm lv D M) (wCd_ok D) (nx D h i a) (nx_el D h i a) (nF lv D h i a c)
    (nC lv D h i a c) (nH lv D h i a c) (psiS lv D M g h i a c) :=
  Cd.iwelim_good X.am (wI_ok D) (wCd_ok D) (mC lv D M) (alg lv D M g) (nx D h i a) (nx_el D h i a)
    (nF lv D h i a c) (nC lv D h i a c) (nH lv D h i a c)

variable (ih : WHyps (glueCore X) (glueWFormer X) lv D M h i a c)
  (hih : ∀ {s : K.P} (h' : K.le s q) (b : GEl (PB D h i a h').code),
    (glueSetoid X s).Eqv (M.M (K.trans h' h) (D.src (K.trans h' h) (iR D h i h') (aR D h i a h') b) (c.f h' b))
      (ih.f h' b) (elim lv D M g (K.trans h' h) (D.src (K.trans h' h) (iR D h i h') (aR D h i a h') b) (c.f h' b)))

include hih in
/-- The hypotheses of the class of the node of the universe, at the recursive calls, are the given hypotheses. -/
theorem sup_h {w : K.P} (hu : K.le w q)
    (b : GEl (PB D h (shI D h (nx D h i a)) (shA D h (nx D h i a) (nx_el D h i a)) hu).code)
    (b' : GEl (PB D h i a hu).code)
    (Rb : HRel (PB D h (shI D h (nx D h i a)) (shA D h (nx D h i a) (nx_el D h i a)) hu).code.top
      (PB D h i a hu).code.top w (K.refl w) (K.refl w) b.val b'.val) :
    HRel (M.M (K.trans hu h) _
        ((cOf lv D (nx D h i a) (nx_el D h i a) (nF lv D h i a c) (nC lv D h i a c) (nH lv D h i a c)).f hu
          b)).code.top
      (M.M (K.trans hu h) _ (c.f hu b')).code.top w (K.refl w) (K.refl w)
      ((ihOf lv D M (nx D h i a) (nx_el D h i a) (nF lv D h i a c) (nC lv D h i a c) (nH lv D h i a c)
        (psiS lv D M g h i a c) (gdS lv D M g h i a c)).f hu b).val
      (ih.f hu b').val := by
  have dF := fAt_d D (nx D h i a) (nx_el D h i a) (nF lv D h i a c) (nC lv D h i a c) (nH lv D h i a c) hu b
  have e1 := hEl_hrel lv D M dF _ ((xT D (nx D h i a) (nx_el D h i a) hu).inp_raw b)
    (pAt lv D M (nx D h i a) (nx_el D h i a) (nF lv D h i a c) (nC lv D h i a c) (nH lv D h i a c)
      (psiS lv D M g h i a c) hu b)
    ((gdS lv D M g h i a c).1 q (K.refl q) _ hu _ _)
  have ey := tr_el (c.f hu (b2 D h i a hu b))
  have mA : HRel (mU lv D M _ _ dF) (mU lv D M (tr (c.f hu (b2 D h i a hu b))) _ (trD lv D _)) w (K.refl w)
      (K.refl w)
      (pAt lv D M (nx D h i a) (nx_el D h i a) (nF lv D h i a c) (nC lv D h i a c) (nH lv D h i a c)
        (psiS lv D M g h i a c) hu b)
      (iw lv D M g (c.f hu (b2 D h i a hu b))) :=
    ⟨mU_eq lv D M _ _ (K.refl w) (K.refl w) (Cd.el_rel _ ey),
      Cd.iwelim_rel X.am (wI_ok D) (wCd_ok D) (mC lv D M) (alg lv D M g) dF.1 ey dF.2 (tr_wis _)
        (Cd.el_rel _ ey)⟩
  have e3 := elim_hrel lv D M g (c.f hu (b2 D h i a hu b))
  have e4 := elim_hrel2 lv D M g (c.f hu (b2 D h i a hu b)) (c.f hu b') (K.refl w) (K.refl w)
    (cf_hrel lv D h i a c hu (K.refl w) (b2 D h i a hu b) b' ((b2_hrel D h i a hu b).trans Rb))
  have e5 : HRel (M.M (K.trans hu h) _ (c.f hu b')).code.top (M.M (K.trans hu h) _ (c.f hu b')).code.top w
      (K.refl w) (K.refl w) (ih.f hu b').val (elim lv D M g (K.trans hu h) _ (c.f hu b')).val :=
    ⟨Cd.ok_refl _ (M.M (K.trans hu h) _ (c.f hu b')).code.top.ok _ _, hih hu b'⟩
  exact e1.symm.trans (mA.trans (e3.trans (e4.trans e5.symm)))

include hih in
/-- **The clause `FullW.elim_sup`**: at a node the recursor is the algebra at the recursive calls. -/
theorem elim_sup :
    (glueSetoid X q).Eqv (M.M h i (sup lv D h i a c)) (elim lv D M g h i (sup lv D h i a c)) (g.f h i a c ih) := by
  have e1 := elim_hrel lv D M g (sup lv D h i a c)
  have st := sup_tr lv D h i a c
  have dN : Cd.IWD (wIdx D) q h (node lv D h i a c) i.raw := ⟨node_el lv D h i a c, node_wis lv D h i a c⟩
  have m2 : HRel (mU lv D M (tr (sup lv D h i a c)) i.raw (trD lv D _)) (mU lv D M (node lv D h i a c) i.raw dN) q
      (K.refl q) (K.refl q) (iw lv D M g (sup lv D h i a c))
      (Cd.iwelim X.am (wI_ok D) (wCd_ok D) (mC lv D M) (alg lv D M g) (node lv D h i a c) dN.1 i.raw dN.2) :=
    ⟨mU_eq lv D M _ _ (K.refl q) (K.refl q) st.2,
      Cd.iwelim_rel X.am (wI_ok D) (wCd_ok D) (mC lv D M) (alg lv D M g) (tr_el _) dN.1 (tr_wis _) dN.2 st.2⟩
  have m3 : HRel (mU lv D M (node lv D h i a c) i.raw dN)
      (mU lv D M (node lv D h i a c) _ (Cd.IWD.node (wI_ok D) (wCd_ok D) (nx D h i a) (nx_el D h i a)
        (nF lv D h i a c) (nC lv D h i a c) (nH lv D h i a c))) q (K.refl q) (K.refl q)
      (Cd.iwelim X.am (wI_ok D) (wCd_ok D) (mC lv D M) (alg lv D M g) (node lv D h i a c) dN.1 i.raw dN.2)
      (stp lv D M (nx D h i a) (nx_el D h i a) (nF lv D h i a c) (nC lv D h i a c) (nH lv D h i a c)
        (psiS lv D M g h i a c) (gdS lv D M g h i a c) g) :=
    ⟨mU_eq lv D M _ _ (K.refl q) (K.refl q) (Cd.el_rel _ dN.1),
      Cd.iwelim_sup X.am (wI_ok D) (wCd_ok D) (mC lv D M) (alg lv D M g) (nx D h i a) (nx_el D h i a)
        (nF lv D h i a c) (nC lv D h i a c) (nH lv D h i a c) i.raw dN.2⟩
  have e4 := stp_hrel lv D M (nx D h i a) (nx_el D h i a) (nF lv D h i a c) (nC lv D h i a c) (nH lv D h i a c)
    (psiS lv D M g h i a c) (gdS lv D M g h i a c) g
  have G := g.coh h (K.refl q) (shI D h (nx D h i a)) (shA D h (nx D h i a) (nx_el D h i a))
    (cOf lv D (nx D h i a) (nx_el D h i a) (nF lv D h i a c) (nC lv D h i a c) (nH lv D h i a c))
    (ihOf lv D M (nx D h i a) (nx_el D h i a) (nF lv D h i a c) (nC lv D h i a c) (nH lv D h i a c)
      (psiS lv D M g h i a c) (gdS lv D M g h i a c))
    i a c ih (toAlong (nx_I D h i a)) (toAlong (nx_A D h i a))
    (fun h'' b b' rb => ⟨toRel (sup_c lv D h i a c h'' b b' (ofRel rb)),
      toRel (sup_h lv D M g h i a c ih hih h'' b b' (ofRel rb))⟩)
  exact (e1.symm.trans (m2.trans (m3.trans (e4.symm.trans (ofAlong G))))).2

end ElimSup

/-- The statement of the clause `FullW.elim_along` for the recursor `elim`. -/
def ElimAlong (X : Glue.Level.{v, u} K) : Prop :=
  ∀ {p q : K.P} (h : K.le q p) {ℓI ℓA ℓB ℓW ℓ' : Nat} (lv : WLevel ℓI ℓA ℓB ℓW)
    {D : WSig (glueCore X) p ℓI ℓA ℓB} {D₁ : WSig (glueCore X) q ℓI ℓA ℓB}
    {M : KripkeMotive (glueCore X) (gW lv D) ℓ'} {M₁ : KripkeMotive (glueCore X) (gW lv D₁) ℓ'}
    {g : WAlg (glueCore X) (glueWFormer X) lv D M} {g₁ : WAlg (glueCore X) (glueWFormer X) lv D₁ M₁},
    WSig.Along h D D₁ → MotiveAlong (glueCore X) h M M₁ → AlgAlong (glueCore X) (glueWFormer X) h lv g g₁ →
    ∀ {s : K.P} (h' : K.le s q) (i : GEl (D.I.code.res (K.trans h' h)))
      (x : GEl ((gW lv D).fam (K.trans h' h) i).code) (i₁ : GEl (D₁.I.code.res h'))
      (x₁ : GEl ((gW lv D₁).fam h' i₁).code),
      Related (glueSetoid X s) (A := D.I.res (K.trans h' h)) (B := D₁.I.res h') i i₁ →
      Related (glueSetoid X s) (A := (gW lv D).fam (K.trans h' h) i) (B := (gW lv D₁).fam h' i₁) x x₁ →
      Related (glueSetoid X s) (A := M.M (K.trans h' h) i x) (B := M₁.M h' i₁ x₁)
        (elim lv D M g (K.trans h' h) i x) (elim lv D₁ M₁ g₁ h' i₁ x₁)

end WModel

/-- **Indexed W-types with the recursor into every level in the sheaf model, from the clause `elim_along`.** -/
def glueFullWOf {K : Sheaf.BasePreorder.{v}} [Sheaf.Topology K] (X : Sheaf.Glue.Level.{v, u} K)
    (HA : WModel.ElimAlong X) : FullW (glueCore X) where
  toWFormer := glueWFormer X
  elim := WModel.elim
  elim_res := fun {_ _ _ _ _ _} lv D M g {_ _} h h' i x i' x' _ rx => WModel.elim_res lv D M g h h' i x i' x' rx
  elim_sup := fun {_ _ _ _ _ _} lv D M g {_} h i a c ih hih => WModel.elim_sup lv D M g h i a c ih hih
  elim_along := HA

namespace WModel

/-! ## Two signatures related along an arrow -/

open Sheaf Sheaf.Glue

variable {K : BasePreorder.{v}} [Topology K] {X : Glue.Level.{v, u} K}

section Along

variable {p q : K.P} {h : K.le q p} {ℓI ℓA ℓB ℓW ℓ' : Nat} {lv : WLevel ℓI ℓA ℓB ℓW}
  {D : WSig (glueCore X) p ℓI ℓA ℓB} {D₁ : WSig (glueCore X) q ℓI ℓA ℓB} (H : WSig.Along h D D₁)

include H

/-- The indices of two related trees of two related signatures are related. -/
theorem zI_along {t : K.P} (k : K.le t q) {z : Sec.{v, u} (WT D) t (K.trans k h)} {z₁ : Sec.{v, u} (WT D₁) t k}
    (hz : Cd.el (WU D).code t (K.trans k h) z) (hz₁ : Cd.el (WU D₁).code t k z₁)
    {j : Sec.{v, u} D.I.code.top.L t (K.trans k h)} (W : Cd.WIS (wIdx D) z j)
    (R : Cd.rel (WU D).code (WU D₁).code t (K.trans k h) k z z₁) :
    HRel (D.I.code.res (K.trans k h)).top (D₁.I.code.res k).top t (K.refl t) (K.refl t) (zI D z hz).val
      (zI D₁ z₁ hz₁).val := by
  have EI : Cd.eq D.I.code.top.code D₁.I.code.top.code t (K.trans k h) k :=
    Cd.eq_mono _ _ q h (K.refl q) H.I_eq t k
  have hj := Cd.widx_el (wIdx D) X.am (wI_ok D) z hz
  have Wi := Cd.widx_WIS (wIdx D) X.am (wI_ok D) (wCd_ok D) hz W
  have rj := Cd.coe_rel X.am (wI_ok D) (wI_ok D₁) EI hj
  have W₁ := H.wis (k := k) hz₁ R rj Wi
  have u₁ := Cd.widx_of_WIS (wIdx D₁) X.am (wI_ok D₁) (wCd_ok D₁) hz₁ W₁
  have m : HRel D.I.code.top D₁.I.code.top t (K.trans k h) k (Cd.widx (wIdx D) X.am (wI_ok D) z hz)
      (Cd.widx (wIdx D₁) X.am (wI_ok D₁) z₁ hz₁) :=
    ⟨EI, Cd.rel_trans _ _ _ EI (Cd.ok_refl _ (wI_ok D₁) t k) rj u₁⟩
  exact ((GEl.ofRaw_hrel D.I.code (K.trans k h) _ _).symm.trans m).trans (GEl.ofRaw_hrel D₁.I.code k _ _)

/-- The W-types of two related signatures are equal at every later stage. -/
theorem wEq_along {t : K.P} (k : K.le t q) : Cd.eq (WU D).code (WU D₁).code t (K.trans k h) k :=
  Cd.eq_mono _ _ q h (K.refl q) H.w_eq t k

/-- The elements of two related trees of two related signatures are related. -/
theorem zT_along {t : K.P} (k : K.le t q) {z : Sec.{v, u} (WT D) t (K.trans k h)} {z₁ : Sec.{v, u} (WT D₁) t k}
    {j : Sec.{v, u} D.I.code.top.L t (K.trans k h)} {j₁ : Sec.{v, u} D₁.I.code.top.L t k}
    (d : Cd.IWD (wIdx D) t (K.trans k h) z j) (d₁ : Cd.IWD (wIdx D₁) t k z₁ j₁)
    (R : Cd.rel (WU D).code (WU D₁).code t (K.trans k h) k z z₁) :
    HRel ((gW lv D).fam (K.trans k h) (zI D z d.1)).code.top ((gW lv D₁).fam k (zI D₁ z₁ d₁.1)).code.top t
      (K.refl t) (K.refl t) (zT lv D z d.1 d.2).val (zT lv D₁ z₁ d₁.1 d₁.2).val :=
  have m : HRel (WU D) (WU D₁) t (K.trans k h) k z z₁ := ⟨wEq_along H k, R⟩
  ofTr_hrel d.1 d₁.1 d.2 d₁.2 (zI_rel D d.1 d.2) (zI_rel D₁ d₁.1 d₁.2) (K.refl t) (K.refl t)
    (gW_along h lv H k (zI D z d.1) (zI D₁ z₁ d₁.1) (toRel (zI_along H k d.1 d₁.1 d.2 R))) m

variable {M : KripkeMotive (glueCore X) (gW lv D) ℓ'} {M₁ : KripkeMotive (glueCore X) (gW lv D₁) ℓ'}
  (HM : MotiveAlong (glueCore X) h M M₁)

include HM

/-- The codes of the motives of the universe of two related motives at two related trees are equal. -/
theorem mU_along {t : K.P} (k : K.le t q) {z : Sec.{v, u} (WT D) t (K.trans k h)} {z₁ : Sec.{v, u} (WT D₁) t k}
    {j : Sec.{v, u} D.I.code.top.L t (K.trans k h)} {j₁ : Sec.{v, u} D₁.I.code.top.L t k}
    (d : Cd.IWD (wIdx D) t (K.trans k h) z j) (d₁ : Cd.IWD (wIdx D₁) t k z₁ j₁)
    (R : Cd.rel (WU D).code (WU D₁).code t (K.trans k h) k z z₁) :
    Cd.eq (mU lv D M z j d).code (mU lv D₁ M₁ z₁ j₁ d₁).code t (K.refl t) (K.refl t) :=
  HM k _ _ _ _ (toRel (zI_along H k d.1 d₁.1 d.2 R)) (toRel (zT_along H k d d₁ R))

variable {g : WAlg (glueCore X) (glueWFormer X) lv D M} {g₁ : WAlg (glueCore X) (glueWFormer X) lv D₁ M₁}
  (Hg : AlgAlong (glueCore X) (glueWFormer X) h lv g g₁)

include Hg

/-- **The steps at two nodes of two related signatures are related**, when the shapes are related and, at related
positions, the sections of subtrees and the hypotheses are related. -/
theorem stp_along {t : K.P} (k : K.le t q) (x : Sec.{v, u} (wShL D) t (K.trans k h))
    (hx : wDom D t (K.trans k h) x) (F : Cd.WFam (wCd_ok D) x hx) (Cc : Cd.WCoh (wCd_ok D) x hx F)
    (HF : Cd.WInp (wIdx D) (wCd_ok D) x hx F) (ψ : Cd.IWHyp (wIdx D) (NCm lv D M) (wCd_ok D) x hx F Cc HF)
    (gd : Cd.IWGood (wIdx D) (Cm lv D M) (wCd_ok D) x hx F Cc HF ψ) (x₁ : Sec.{v, u} (wShL D₁) t k)
    (hx₁ : wDom D₁ t k x₁) (F₁ : Cd.WFam (wCd_ok D₁) x₁ hx₁) (Cc₁ : Cd.WCoh (wCd_ok D₁) x₁ hx₁ F₁)
    (HF₁ : Cd.WInp (wIdx D₁) (wCd_ok D₁) x₁ hx₁ F₁)
    (ψ₁ : Cd.IWHyp (wIdx D₁) (NCm lv D₁ M₁) (wCd_ok D₁) x₁ hx₁ F₁ Cc₁ HF₁)
    (gd₁ : Cd.IWGood (wIdx D₁) (Cm lv D₁ M₁) (wCd_ok D₁) x₁ hx₁ F₁ Cc₁ HF₁ ψ₁)
    (rx : Cd.rel (wShape D) (wShape D₁) t (K.trans k h) k x x₁)
    (hh : ∀ w (hw : K.le w t) (y : Sec.{v, u} (wPosU D t (K.trans k h) x hx).L w hw)
      (e : Cd.el (wPos D t (K.trans k h) x hx) w hw y) (y₁ : Sec.{v, u} (wPosU D₁ t k x₁ hx₁).L w hw)
      (e₁ : Cd.el (wPos D₁ t k x₁ hx₁) w hw y₁),
      Cd.rel (wPos D t (K.trans k h) x hx) (wPos D₁ t k x₁ hx₁) w hw hw y y₁ →
      Cd.rel (WU D).code (WU D₁).code w (K.trans hw (K.trans k h)) (K.trans hw k) (F t (K.refl t) w hw y e)
          (F₁ t (K.refl t) w hw y₁ e₁) ∧
        Cd.rel (mU lv D M (F t (K.refl t) w hw y e) _ ⟨Cc.1 t (K.refl t) w hw y e, HF t (K.refl t) w hw y e⟩).code
          (mU lv D₁ M₁ (F₁ t (K.refl t) w hw y₁ e₁) _
            ⟨Cc₁.1 t (K.refl t) w hw y₁ e₁, HF₁ t (K.refl t) w hw y₁ e₁⟩).code w (K.refl w) (K.refl w)
          (ψ t (K.refl t) w hw y e) (ψ₁ t (K.refl t) w hw y₁ e₁)) :
    HRel (mU lv D M (Cd.wsup (wCd_ok D) x hx F) _ (Cd.IWD.node (wI_ok D) (wCd_ok D) x hx F Cc HF))
      (mU lv D₁ M₁ (Cd.wsup (wCd_ok D₁) x₁ hx₁ F₁) _ (Cd.IWD.node (wI_ok D₁) (wCd_ok D₁) x₁ hx₁ F₁ Cc₁ HF₁)) t
      (K.refl t) (K.refl t) (stp lv D M x hx F Cc HF ψ gd g) (stp lv D₁ M₁ x₁ hx₁ F₁ Cc₁ HF₁ ψ₁ gd₁ g₁) := by
  have Sh := H.sh k hx hx₁ rx
  have ri := ofRel Sh.1
  have ra := ofRel Sh.2
  have G := Hg k (shI D (K.trans k h) x) (shA D (K.trans k h) x hx) (cOf lv D x hx F Cc HF)
    (ihOf lv D M x hx F Cc HF ψ gd) (shI D₁ k x₁) (shA D₁ k x₁ hx₁) (cOf lv D₁ x₁ hx₁ F₁ Cc₁ HF₁)
    (ihOf lv D₁ M₁ x₁ hx₁ F₁ Cc₁ HF₁ ψ₁ gd₁) Sh.1 Sh.2 ?_
  · exact (stp_hrel lv D M x hx F Cc HF ψ gd g).symm.trans
      ((ofRel G).trans (stp_hrel lv D₁ M₁ x₁ hx₁ F₁ Cc₁ HF₁ ψ₁ gd₁ g₁))
  · intro w h'' b b₁ rb
    have Rb := ofRel rb
    have rpos : HRel (wPosU D t (K.trans k h) x hx) (wPosU D₁ t k x₁ hx₁) w h'' h'' ((xT D x hx h'').raw b)
        ((xT D₁ x₁ hx₁ h'').raw b₁) :=
      ((xT D x hx h'').raw_hrel b).symm.trans (Rb.trans ((xT D₁ x₁ hx₁ h'').raw_hrel b₁))
    have P := hh w h'' _ ((xT D x hx h'').raw_el b) _ ((xT D₁ x₁ hx₁ h'').raw_el b₁) rpos.2
    have rI' : Related (glueSetoid X w) (A := D.I.res (K.trans h'' (K.trans k h))) (B := D₁.I.res (K.trans h'' k))
        (iR D (K.trans k h) (shI D (K.trans k h) x) h'') (iR D₁ k (shI D₁ k x₁) h'') :=
      toRel ((resR_hrel (K.trans k h) h'' (shI D (K.trans k h) x)).symm.trans
        ((ri.mono w h'').trans (resR_hrel k h'' (shI D₁ k x₁))))
    have rA' : Related (glueSetoid X w)
        (A := D.A.fam (K.trans h'' (K.trans k h)) (iR D (K.trans k h) (shI D (K.trans k h) x) h''))
        (B := D₁.A.fam (K.trans h'' k) (iR D₁ k (shI D₁ k x₁) h''))
        (aR D (K.trans k h) (shI D (K.trans k h) x) (shA D (K.trans k h) x hx) h'')
        (aR D₁ k (shI D₁ k x₁) (shA D₁ k x₁ hx₁) h'') :=
      toRel ((resA_hrel D (K.trans k h) h'' (shI D (K.trans k h) x) (shA D (K.trans k h) x hx)).symm.trans
        ((ra.mono w h'').trans (resA_hrel D₁ k h'' (shI D₁ k x₁) (shA D₁ k x₁ hx₁))))
    have Rsrc := H.2.2.2 (K.trans h'' k) _ _ b _ _ b₁ rI' rA' rb
    have mW : HRel (WU D) (WU D₁) w (K.trans h'' (K.trans k h)) (K.trans h'' k) (fAt D x hx F h'' b)
        (fAt D₁ x₁ hx₁ F₁ h'' b₁) := ⟨wEq_along H (K.trans h'' k), P.1⟩
    have RC := ofTr_hrel (fAt_d D x hx F Cc HF h'' b).1 (fAt_d D₁ x₁ hx₁ F₁ Cc₁ HF₁ h'' b₁).1
      (fAt_d D x hx F Cc HF h'' b).2 (fAt_d D₁ x₁ hx₁ F₁ Cc₁ HF₁ h'' b₁).2 ((xT D x hx h'').inp_raw b)
      ((xT D₁ x₁ hx₁ h'').inp_raw b₁) (K.refl w) (K.refl w) (gW_along h lv H (K.trans h'' k) _ _ Rsrc) mW
    have m : HRel (mU lv D M (fAt D x hx F h'' b) _ (fAt_d D x hx F Cc HF h'' b))
        (mU lv D₁ M₁ (fAt D₁ x₁ hx₁ F₁ h'' b₁) _ (fAt_d D₁ x₁ hx₁ F₁ Cc₁ HF₁ h'' b₁)) w (K.refl w) (K.refl w)
        (pAt lv D M x hx F Cc HF ψ h'' b) (pAt lv D₁ M₁ x₁ hx₁ F₁ Cc₁ HF₁ ψ₁ h'' b₁) :=
      ⟨mU_along H HM (K.trans h'' k) _ _ P.1, P.2⟩
    exact ⟨toRel RC, toRel ((hEl_hrel lv D M (fAt_d D x hx F Cc HF h'' b) _ ((xT D x hx h'').inp_raw b)
      (pAt lv D M x hx F Cc HF ψ h'' b) (gd.1 t (K.refl t) _ h'' _ _)).symm.trans
      (m.trans (hEl_hrel lv D₁ M₁ (fAt_d D₁ x₁ hx₁ F₁ Cc₁ HF₁ h'' b₁) _ ((xT D₁ x₁ hx₁ h'').inp_raw b₁)
        (pAt lv D₁ M₁ x₁ hx₁ F₁ Cc₁ HF₁ ψ₁ h'' b₁) (gd₁.1 t (K.refl t) _ h'' _ _))))⟩

end Along

/-! ## The cast of a node to a related signature -/

section Cast

variable {p q : K.P} {h : K.le q p} {ℓI ℓA ℓB : Nat} {D : WSig (glueCore X) p ℓI ℓA ℓB}
  {D₁ : WSig (glueCore X) q ℓI ℓA ℓB} (H : WSig.Along h D D₁) {t : K.P} (k : K.le t q)
  (x : Sec.{v, u} (wShL D) t (K.trans k h)) (hx : wDom D t (K.trans k h) x)

include H in
theorem shEq : Cd.eq (wShape D) (wShape D₁) t (K.trans k h) k :=
  Cd.eq_mono _ _ q h (K.refl q) H.shape_eq t k

/-- The cast of a raw shape to the related signature. -/
def cX : Sec.{v, u} (wShL D₁) t k :=
  Cd.coe X.am (wShape_ok D) (wShape_ok D₁) (shEq H k) x hx

theorem cX_el : wDom D₁ t k (cX H k x hx) :=
  Cd.coe_el X.am (wShape_ok D) (wShape_ok D₁) (shEq H k) hx

theorem cX_rel : Cd.rel (wShape D) (wShape D₁) t (K.trans k h) k x (cX H k x hx) :=
  Cd.coe_rel X.am (wShape_ok D) (wShape_ok D₁) (shEq H k) hx

variable (h) in
/-- The code of the raw positions of a restriction of the raw shape. -/
abbrev PD {s' : K.P} (k' : K.le s' t) : UCode X.Bs s' :=
  wPosU D s' (K.trans k' (K.trans k h)) (rs x k') (Cd.el_mono _ hx s' k')

/-- The code of the raw positions of a restriction of the cast of the raw shape. -/
abbrev PD₁ {s' : K.P} (k' : K.le s' t) : UCode X.Bs s' :=
  wPosU D₁ s' (K.trans k' k) (rs (cX H k x hx) k') (Cd.el_mono _ (cX_el H k x hx) s' k')

theorem cP_eq {s' s'' w : K.P} (k' : K.le s' t) (k'' : K.le s'' t) (kw : K.le w s') (kw' : K.le w s'') :
    Cd.eq (PD h k x hx k').code (PD₁ H k x hx k'').code w kw kw' :=
  Cd.pos_eq_het (wCd_ok D) (wCd_ok D₁) (q₀ := q) (h₀ := h) (h₀' := K.refl q) H.pos_eq w
    (K.trans kw (K.trans k' k)) s' _ _ _ s'' _ _ _ kw kw'
    (Cd.rel_mono _ _ t _ _ _ _ (cX_rel H k x hx) w (K.trans kw k'))

/-- The cast back of a raw position. -/
def cY {s' : K.P} (k' : K.le s' t) {u : K.P} (ku : K.le u s') (y₁ : Sec.{v, u} (PD₁ H k x hx k').L u ku)
    (e₁ : Cd.el (PD₁ H k x hx k').code u ku y₁) : Sec.{v, u} (PD h k x hx k').L u ku :=
  Cd.coe X.am (PD₁ H k x hx k').ok (PD h k x hx k').ok (Cd.eq_symm _ _ (cP_eq H k x hx k' k' ku ku)) y₁ e₁

theorem cY_el {s' : K.P} (k' : K.le s' t) {u : K.P} (ku : K.le u s') (y₁ : Sec.{v, u} (PD₁ H k x hx k').L u ku)
    (e₁ : Cd.el (PD₁ H k x hx k').code u ku y₁) : Cd.el (PD h k x hx k').code u ku (cY H k x hx k' ku y₁ e₁) :=
  Cd.coe_el X.am (PD₁ H k x hx k').ok (PD h k x hx k').ok (Cd.eq_symm _ _ (cP_eq H k x hx k' k' ku ku)) e₁

theorem cY_hrel {s' : K.P} (k' : K.le s' t) {u : K.P} (ku : K.le u s')
    (y₁ : Sec.{v, u} (PD₁ H k x hx k').L u ku) (e₁ : Cd.el (PD₁ H k x hx k').code u ku y₁) :
    HRel (PD₁ H k x hx k') (PD h k x hx k') u ku ku y₁ (cY H k x hx k' ku y₁ e₁) :=
  HRel.coe X.am (Cd.eq_symm _ _ (cP_eq H k x hx k' k' ku ku)) e₁

variable (F : Cd.WFam (wCd_ok D) x hx) (Cc : Cd.WCoh (wCd_ok D) x hx F)

/-- **The cast of the sections of subtrees**: at a raw position, the cast of the tree at its cast back. -/
def cF : Cd.WFam (wCd_ok D₁) (cX H k x hx) (cX_el H k x hx) :=
  fun s' k' u ku y₁ e₁ => Cd.coe X.am (wCd_ok D) (wCd_ok D₁) (wEq_along H (K.trans ku (K.trans k' k)))
    (F s' k' u ku (cY H k x hx k' ku y₁ e₁) (cY_el H k x hx k' ku y₁ e₁)) (Cc.1 s' k' u ku _ _)

theorem cF_hrel {s' : K.P} (k' : K.le s' t) {u : K.P} (ku : K.le u s')
    (y₁ : Sec.{v, u} (PD₁ H k x hx k').L u ku) (e₁ : Cd.el (PD₁ H k x hx k').code u ku y₁) :
    HRel (WU D) (WU D₁) u (K.trans ku (K.trans k' (K.trans k h))) (K.trans ku (K.trans k' k))
      (F s' k' u ku (cY H k x hx k' ku y₁ e₁) (cY_el H k x hx k' ku y₁ e₁))
      (cF H k x hx F Cc s' k' u ku y₁ e₁) :=
  ⟨wEq_along H (K.trans ku (K.trans k' k)),
    Cd.coe_rel X.am (wCd_ok D) (wCd_ok D₁) (wEq_along H (K.trans ku (K.trans k' k))) (Cc.1 s' k' u ku _ _)⟩

/-- The sections of subtrees and their casts are related at related positions. -/
theorem cF_rel {s' : K.P} (k' : K.le s' t) {u : K.P} (ku : K.le u s') (y : Sec.{v, u} (PD h k x hx k').L u ku)
    (e : Cd.el (PD h k x hx k').code u ku y) {s'' : K.P} (k'' : K.le s'' t) {u' : K.P} (ku' : K.le u' s'')
    (y₁ : Sec.{v, u} (PD₁ H k x hx k'').L u' ku') (e₁ : Cd.el (PD₁ H k x hx k'').code u' ku' y₁) {w : K.P}
    (kw : K.le w u) (kw' : K.le w u')
    (ry : Cd.rel (PD h k x hx k').code (PD₁ H k x hx k'').code w (K.trans kw ku) (K.trans kw' ku') (rs y kw)
      (rs y₁ kw')) :
    Cd.rel (WU D).code (WU D₁).code w (K.trans kw (K.trans ku (K.trans k' (K.trans k h))))
      (K.trans kw' (K.trans ku' (K.trans k'' k))) (rs (F s' k' u ku y e) kw)
      (rs (cF H k x hx F Cc s'' k'' u' ku' y₁ e₁) kw') :=
  have m : HRel (PD h k x hx k') (PD₁ H k x hx k'') w (K.trans kw ku) (K.trans kw' ku') (rs y kw) (rs y₁ kw') :=
    ⟨cP_eq H k x hx k' k'' (K.trans kw ku) (K.trans kw' ku'), ry⟩
  have rp := m.trans ((cY_hrel H k x hx k'' ku' y₁ e₁).mono w kw')
  have m1 : HRel (WU D) (WU D) w (K.trans kw (K.trans ku (K.trans k' (K.trans k h))))
      (K.trans kw' (K.trans ku' (K.trans k'' (K.trans k h)))) (rs (F s' k' u ku y e) kw)
      (rs (F s'' k'' u' ku' (cY H k x hx k'' ku' y₁ e₁) (cY_el H k x hx k'' ku' y₁ e₁)) kw') :=
    ⟨Cd.ok_refl _ (wCd_ok D) w _, Cc.2 s' k' u ku y e s'' k'' u' ku' _ _ w kw kw' rp.2⟩
  (m1.trans ((cF_hrel H k x hx F Cc k'' ku' y₁ e₁).mono w kw')).2

/-- The casts of the sections of subtrees are elements and are related at related positions. -/
theorem cC : Cd.WCoh (wCd_ok D₁) (cX H k x hx) (cX_el H k x hx) (cF H k x hx F Cc) := by
  refine ⟨fun _ _ _ _ _ _ => Cd.coe_el X.am _ _ _ _, ?_⟩
  intro s' k' u ku y₁ e₁ s'' k'' u' ku' y₁' e₁' w kw kw' ry
  have m : HRel (PD₁ H k x hx k') (PD₁ H k x hx k'') w (K.trans kw ku) (K.trans kw' ku') (rs y₁ kw)
      (rs y₁' kw') :=
    ⟨wPos_eq2 D₁ _ _ _ _ _ _ (K.trans kw ku) (K.trans kw' ku')
      (Cd.rel_mono _ _ t k k _ _ (Cd.el_rel _ (cX_el H k x hx)) w (K.trans (K.trans kw ku) k')), ry⟩
  have a := cF_rel H k x hx F Cc k' ku (cY H k x hx k' ku y₁ e₁) (cY_el H k x hx k' ku y₁ e₁) k'' ku' y₁' e₁' kw
    kw' ((((cY_hrel H k x hx k' ku y₁ e₁).symm.mono w kw).trans m).2)
  have E := wEq_along H (K.trans kw (K.trans ku (K.trans k' k)))
  exact Cd.rel_trans _ _ _ (Cd.eq_symm _ _ E) E
    (Cd.rel_symm _ _ ((cF_hrel H k x hx F Cc k' ku y₁ e₁).mono w kw).2) a

/-- The casts of the sections of subtrees are well-indexed at the input indices of their positions. -/
theorem cH (HF : Cd.WInp (wIdx D) (wCd_ok D) x hx F) :
    Cd.WInp (wIdx D₁) (wCd_ok D₁) (cX H k x hx) (cX_el H k x hx) (cF H k x hx F Cc) := by
  intro s' k' u ku y₁ e₁
  have Sh := H.sh (K.trans ku (K.trans k' k)) (Cd.el_mono _ hx u (K.trans ku k'))
    (Cd.el_mono _ (cX_el H k x hx) u (K.trans ku k'))
    (Cd.rel_mono _ _ t _ _ _ _ (cX_rel H k x hx) u (K.trans ku k'))
  have rb := ((wPosAt_hrel D (K.trans k' (K.trans k h)) (rs x k') (Cd.el_mono _ hx s' k') ku
    (cY H k x hx k' ku y₁ e₁) (cY_el H k x hx k' ku y₁ e₁)).symm.trans (cY_hrel H k x hx k' ku y₁ e₁).symm).trans
    (wPosAt_hrel D₁ (K.trans k' k) (rs (cX H k x hx) k') (Cd.el_mono _ (cX_el H k x hx) s' k') ku y₁ e₁)
  have Rs := H.2.2.2 (K.trans ku (K.trans k' k)) _ _
    (wPosAt D (K.trans k' (K.trans k h)) (rs x k') (Cd.el_mono _ hx s' k') ku (cY H k x hx k' ku y₁ e₁)
      (cY_el H k x hx k' ku y₁ e₁)) _ _
    (wPosAt D₁ (K.trans k' k) (rs (cX H k x hx) k') (Cd.el_mono _ (cX_el H k x hx) s' k') ku y₁ e₁) Sh.1 Sh.2
    (toRel rb)
  have rj := (((wInp D (K.trans k' (K.trans k h)) (rs x k') (Cd.el_mono _ hx s' k') ku
    (cY H k x hx k' ku y₁ e₁) (cY_el H k x hx k' ku y₁ e₁)).raw_hrel.symm.trans (ofRel Rs)).trans
    (wInp D₁ (K.trans k' k) (rs (cX H k x hx) k') (Cd.el_mono _ (cX_el H k x hx) s' k') ku y₁ e₁).raw_hrel).2
  exact H.wis (k := K.trans ku (K.trans k' k)) ((cC H k x hx F Cc).1 s' k' u ku y₁ e₁)
    (cF_hrel H k x hx F Cc k' ku y₁ e₁).2 rj (HF s' k' u ku _ _)

/-- **A node and its cast are related.** -/
theorem cast_rel : Cd.rel (WU D).code (WU D₁).code t (K.trans k h) k (Cd.wsup (wCd_ok D) x hx F)
    (Cd.wsup (wCd_ok D₁) (cX H k x hx) (cX_el H k x hx) (cF H k x hx F Cc)) :=
  Cd.wsup_rel_het (wCd_ok D) (wCd_ok D₁) H.w_eq k x hx F (cX H k x hx) (cX_el H k x hx) (cF H k x hx F Cc) Cc.1
    (cC H k x hx F Cc).1 (cX_rel H k x hx)
    (fun _ k' _ ku y e _ k'' _ ku' y₁ e₁ _ kw kw' ry => cF_rel H k x hx F Cc k' ku y e k'' ku' y₁ e₁ kw kw' ry)

end Cast

/-! ## The recursors of two related sets of data are related: induction on the tree -/

section ElimAlong

variable {p : K.P} {ℓI ℓA ℓB ℓW ℓ' : Nat}

/-- The eliminator of the universe at a well-indexed tree, for the algebra of the universe of an algebra of the
class. -/
abbrev iwE (lv : WLevel ℓI ℓA ℓB ℓW) (D : WSig (glueCore X) p ℓI ℓA ℓB) (M : KripkeMotive (glueCore X) (gW lv D) ℓ')
    (g : WAlg (glueCore X) (glueWFormer X) lv D M) {q : K.P} {h : K.le q p} (z : Sec.{v, u} (WT D) q h)
    (hz : Cd.el (WU D).code q h z) (j : Sec.{v, u} D.I.code.top.L q h) (W : Cd.WIS (wIdx D) z j) :
    Sec.{v, u} (mU lv D M z j ⟨hz, W⟩).L q (K.refl q) :=
  Cd.iwelim X.am (wI_ok D) (wCd_ok D) (mC lv D M) (alg lv D M g) z hz j W

variable {q : K.P} {h : K.le q p} {lv : WLevel ℓI ℓA ℓB ℓW} {D : WSig (glueCore X) p ℓI ℓA ℓB}
  {D₁ : WSig (glueCore X) q ℓI ℓA ℓB} {M : KripkeMotive (glueCore X) (gW lv D) ℓ'}
  {M₁ : KripkeMotive (glueCore X) (gW lv D₁) ℓ'} {g : WAlg (glueCore X) (glueWFormer X) lv D M}
  {g₁ : WAlg (glueCore X) (glueWFormer X) lv D₁ M₁}

variable (h g g₁) in
/-- **The predicate of the induction**: at a tree of the first signature, the eliminator of the universe is related
to the eliminator at every related tree of the second signature, at all indices at which they are well-indexed. -/
def AlongAt {t : K.P} (k : K.le t q) (z : Sec.{v, u} (WT D) t (K.trans k h)) : Prop :=
  ∀ (hz : Cd.el (WU D).code t (K.trans k h) z) (j : Sec.{v, u} D.I.code.top.L t (K.trans k h))
    (W : Cd.WIS (wIdx D) z j) (z₁ : Sec.{v, u} (WT D₁) t k) (hz₁ : Cd.el (WU D₁).code t k z₁)
    (j₁ : Sec.{v, u} D₁.I.code.top.L t k) (W₁ : Cd.WIS (wIdx D₁) z₁ j₁),
    Cd.rel (WU D).code (WU D₁).code t (K.trans k h) k z z₁ →
    Cd.rel (mU lv D M z j ⟨hz, W⟩).code (mU lv D₁ M₁ z₁ j₁ ⟨hz₁, W₁⟩).code t (K.refl t) (K.refl t)
      (iwE lv D M g z hz j W) (iwE lv D₁ M₁ g₁ z₁ hz₁ j₁ W₁)

variable (H : WSig.Along h D D₁) (HM : MotiveAlong (glueCore X) h M M₁)

include H HM

/-- The predicate of the induction respects the relation of the trees. -/
theorem along_resp {t : K.P} (k : K.le t q) {z z' : Sec.{v, u} (WT D) t (K.trans k h)}
    (hz : Cd.el (WU D).code t (K.trans k h) z) {j : Sec.{v, u} D.I.code.top.L t (K.trans k h)}
    (W : Cd.WIS (wIdx D) z j) (r : Cd.rel (WU D).code (WU D).code t (K.trans k h) (K.trans k h) z z')
    (Q : AlongAt h g g₁ k z) : AlongAt h g g₁ k z' := by
  intro hz' j' W' z₁ hz₁ j₁ W₁ R
  have r' : HRel (WU D) (WU D) t (K.trans k h) (K.trans k h) z z' := ⟨Cd.ok_refl _ (wCd_ok D) t _, r⟩
  have R' : HRel (WU D) (WU D₁) t (K.trans k h) k z' z₁ := ⟨wEq_along H k, R⟩
  have a := Q hz j W z₁ hz₁ j₁ W₁ (r'.trans R').2
  have b : HRel (mU lv D M z' j' ⟨hz', W'⟩) (mU lv D M z j ⟨hz, W⟩) t (K.refl t) (K.refl t)
      (iwE lv D M g z' hz' j' W') (iwE lv D M g z hz j W) :=
    ⟨mU_eq lv D M _ _ (K.refl t) (K.refl t) r'.symm.2,
      Cd.iwelim_rel X.am (wI_ok D) (wCd_ok D) (mC lv D M) (alg lv D M g) hz' hz W' W r'.symm.2⟩
  have m : HRel (mU lv D M z j ⟨hz, W⟩) (mU lv D₁ M₁ z₁ j₁ ⟨hz₁, W₁⟩) t (K.refl t) (K.refl t)
      (iwE lv D M g z hz j W) (iwE lv D₁ M₁ g₁ z₁ hz₁ j₁ W₁) :=
    ⟨mU_along H HM k _ _ (r'.trans R').2, a⟩
  exact (b.trans m).2

/-- The predicate of the induction is local. -/
theorem along_loc {t : K.P} (k : K.le t q) {z : Sec.{v, u} (WT D) t (K.trans k h)}
    (Q : Loc t (fun _ ks => AlongAt h g g₁ (K.trans ks k) (rs z ks))) : AlongAt h g g₁ k z := by
  intro hz j W z₁ hz₁ j₁ W₁ R
  refine Cd.rel_loc _ _ t (K.refl t) (K.refl t) _ _ (Loc.mono (fun s ks Qs => ?_) Q)
  have Rs := Cd.rel_mono _ _ t _ _ _ _ R s ks
  have a := Qs (Cd.el_mono _ hz s ks) (rs j ks) (Cd.WIS_mono W s ks) (rs z₁ ks) (Cd.el_mono _ hz₁ s ks) (rs j₁ ks)
    (Cd.WIS_mono W₁ s ks) Rs
  have b : HRel (mU lv D M z j ⟨hz, W⟩)
      (mU lv D M (rs z ks) (rs j ks) ⟨Cd.el_mono _ hz s ks, Cd.WIS_mono W s ks⟩) s ks (K.refl s)
      (rs (iwE lv D M g z hz j W) ks)
      (iwE lv D M g (rs z ks) (Cd.el_mono _ hz s ks) (rs j ks) (Cd.WIS_mono W s ks)) :=
    ⟨mU_eq lv D M _ _ ks (K.refl s) (Cd.el_rel _ (Cd.el_mono _ hz s ks)),
      Cd.iwelim_res X.am (wI_ok D) (wCd_ok D) (mC lv D M) (alg lv D M g) hz W s ks⟩
  have c : HRel (mU lv D₁ M₁ z₁ j₁ ⟨hz₁, W₁⟩)
      (mU lv D₁ M₁ (rs z₁ ks) (rs j₁ ks) ⟨Cd.el_mono _ hz₁ s ks, Cd.WIS_mono W₁ s ks⟩) s ks (K.refl s)
      (rs (iwE lv D₁ M₁ g₁ z₁ hz₁ j₁ W₁) ks)
      (iwE lv D₁ M₁ g₁ (rs z₁ ks) (Cd.el_mono _ hz₁ s ks) (rs j₁ ks) (Cd.WIS_mono W₁ s ks)) :=
    ⟨mU_eq lv D₁ M₁ _ _ ks (K.refl s) (Cd.el_rel _ (Cd.el_mono _ hz₁ s ks)),
      Cd.iwelim_res X.am (wI_ok D₁) (wCd_ok D₁) (mC lv D₁ M₁) (alg lv D₁ M₁ g₁) hz₁ W₁ s ks⟩
  have m : HRel (mU lv D M (rs z ks) (rs j ks) ⟨Cd.el_mono _ hz s ks, Cd.WIS_mono W s ks⟩)
      (mU lv D₁ M₁ (rs z₁ ks) (rs j₁ ks) ⟨Cd.el_mono _ hz₁ s ks, Cd.WIS_mono W₁ s ks⟩) s (K.refl s) (K.refl s)
      (iwE lv D M g (rs z ks) (Cd.el_mono _ hz s ks) (rs j ks) (Cd.WIS_mono W s ks))
      (iwE lv D₁ M₁ g₁ (rs z₁ ks) (Cd.el_mono _ hz₁ s ks) (rs j₁ ks) (Cd.WIS_mono W₁ s ks)) :=
    ⟨mU_along H HM (K.trans ks k) _ _ Rs, a⟩
  exact (b.trans (m.trans c.symm)).2

variable (Hg : AlgAlong (glueCore X) (glueWFormer X) h lv g g₁)

include Hg

/-- **The predicate of the induction holds at a node whose subtrees satisfy it**: the related tree is related to the
cast of the node, the eliminators at the two nodes are the steps of the two algebras, and the steps are related. -/
theorem along_node {t : K.P} (k : K.le t q) (x : Sec.{v, u} (wShL D) t (K.trans k h))
    (hx : wDom D t (K.trans k h) x) (F : Cd.WFam (wCd_ok D) x hx) (Cc : Cd.WCoh (wCd_ok D) x hx F)
    (HF : Cd.WInp (wIdx D) (wCd_ok D) x hx F)
    (IH : ∀ w (hw : K.le w t) (y : Sec.{v, u} (wPosU D t (K.trans k h) x hx).L w hw)
      (e : Cd.el (wPos D t (K.trans k h) x hx) w hw y), AlongAt h g g₁ (K.trans hw k) (F t (K.refl t) w hw y e)) :
    AlongAt h g g₁ k (Cd.wsup (wCd_ok D) x hx F) := by
  intro hz j W z₁ hz₁ j₁ W₁ R
  have Cc₁ := cC H k x hx F Cc
  have HF₁ := cH H k x hx F Cc HF
  have dN₁ := Cd.IWD.node (wI_ok D₁) (wCd_ok D₁) (cX H k x hx) (cX_el H k x hx) (cF H k x hx F Cc) Cc₁ HF₁
  have gd := Cd.iwelim_good X.am (wI_ok D) (wCd_ok D) (mC lv D M) (alg lv D M g) x hx F Cc HF
  have gd₁ := Cd.iwelim_good X.am (wI_ok D₁) (wCd_ok D₁) (mC lv D₁ M₁) (alg lv D₁ M₁ g₁) (cX H k x hx)
    (cX_el H k x hx) (cF H k x hx F Cc) Cc₁ HF₁
  have S := stp_along H HM Hg k x hx F Cc HF _ gd (cX H k x hx) (cX_el H k x hx) (cF H k x hx F Cc) Cc₁ HF₁ _ gd₁
    (cX_rel H k x hx) (fun w hw y e y₁ e₁ ry =>
      have rF := cF_rel H k x hx F Cc (K.refl t) hw y e (K.refl t) hw y₁ e₁ (K.refl w) (K.refl w) ry
      ⟨rF, IH w hw y e (Cc.1 t (K.refl t) w hw y e) _ (HF t (K.refl t) w hw y e) _
        (Cc₁.1 t (K.refl t) w hw y₁ e₁) _ (HF₁ t (K.refl t) w hw y₁ e₁) rF⟩)
  have m1 : HRel (mU lv D M (Cd.wsup (wCd_ok D) x hx F) j ⟨hz, W⟩)
      (mU lv D M (Cd.wsup (wCd_ok D) x hx F) _ (Cd.IWD.node (wI_ok D) (wCd_ok D) x hx F Cc HF)) t (K.refl t)
      (K.refl t) (iwE lv D M g (Cd.wsup (wCd_ok D) x hx F) hz j W)
      (stp lv D M x hx F Cc HF _ gd g) :=
    ⟨mU_eq lv D M _ _ (K.refl t) (K.refl t) (Cd.el_rel _ hz),
      Cd.iwelim_sup X.am (wI_ok D) (wCd_ok D) (mC lv D M) (alg lv D M g) x hx F Cc HF j W⟩
  have m3 : HRel (mU lv D₁ M₁ (Cd.wsup (wCd_ok D₁) (cX H k x hx) (cX_el H k x hx) (cF H k x hx F Cc)) _ dN₁)
      (mU lv D₁ M₁ (Cd.wsup (wCd_ok D₁) (cX H k x hx) (cX_el H k x hx) (cF H k x hx F Cc)) _ dN₁) t (K.refl t)
      (K.refl t)
      (iwE lv D₁ M₁ g₁ (Cd.wsup (wCd_ok D₁) (cX H k x hx) (cX_el H k x hx) (cF H k x hx F Cc)) dN₁.1 _ dN₁.2)
      (stp lv D₁ M₁ (cX H k x hx) (cX_el H k x hx) (cF H k x hx F Cc) Cc₁ HF₁ _ gd₁ g₁) :=
    ⟨mU_eq lv D₁ M₁ _ _ (K.refl t) (K.refl t) (Cd.el_rel _ dN₁.1),
      Cd.iwelim_sup X.am (wI_ok D₁) (wCd_ok D₁) (mC lv D₁ M₁) (alg lv D₁ M₁ g₁) (cX H k x hx) (cX_el H k x hx)
        (cF H k x hx F Cc) Cc₁ HF₁ _ dN₁.2⟩
  have cr : HRel (WU D) (WU D₁) t (K.trans k h) k (Cd.wsup (wCd_ok D) x hx F)
      (Cd.wsup (wCd_ok D₁) (cX H k x hx) (cX_el H k x hx) (cF H k x hx F Cc)) :=
    ⟨wEq_along H k, cast_rel H k x hx F Cc⟩
  have R' : HRel (WU D) (WU D₁) t (K.trans k h) k (Cd.wsup (wCd_ok D) x hx F) z₁ := ⟨wEq_along H k, R⟩
  have r₁ := (cr.symm.trans R').2
  have m4 : HRel (mU lv D₁ M₁ (Cd.wsup (wCd_ok D₁) (cX H k x hx) (cX_el H k x hx) (cF H k x hx F Cc)) _ dN₁)
      (mU lv D₁ M₁ z₁ j₁ ⟨hz₁, W₁⟩) t (K.refl t) (K.refl t)
      (iwE lv D₁ M₁ g₁ (Cd.wsup (wCd_ok D₁) (cX H k x hx) (cX_el H k x hx) (cF H k x hx F Cc)) dN₁.1 _ dN₁.2)
      (iwE lv D₁ M₁ g₁ z₁ hz₁ j₁ W₁) :=
    ⟨mU_eq lv D₁ M₁ _ _ (K.refl t) (K.refl t) r₁,
      Cd.iwelim_rel X.am (wI_ok D₁) (wCd_ok D₁) (mC lv D₁ M₁) (alg lv D₁ M₁ g₁) dN₁.1 hz₁ dN₁.2 W₁ r₁⟩
  exact (m1.trans (S.trans (m3.symm.trans m4))).2

/-- **The predicate of the induction holds at every well-indexed tree**, by induction on the tree. -/
theorem along_all {t : K.P} (k : K.le t q) (z : Sec.{v, u} (WT D) t (K.trans k h))
    (hz : Cd.el (WU D).code t (K.trans k h) z) (j : Sec.{v, u} D.I.code.top.L t (K.trans k h))
    (W : Cd.WIS (wIdx D) z j) : AlongAt h g g₁ k z :=
  Cd.iw_ind (X := wIdx D) (wI_ok D) (wCd_ok D) (fun s _ z _ => ∀ k : K.le s q, AlongAt h g g₁ k z)
    (fun _ _ _ _ _ _ hz _ r _ W Q k => along_resp H HM k hz W r (Q k))
    (fun _ _ _ _ _ _ Q k => along_loc H HM k (Loc.mono (fun _ kt Qt => Qt (K.trans kt k)) Q))
    (fun s _ x hx F Cc HF IH k =>
      along_node H HM Hg k x hx F Cc HF (fun w hw y e => IH s (K.refl s) w hw y e (K.trans hw k)))
    X.am z hz j W k

/-- **The recursors of two sets of data related along an arrow are related.** -/
theorem elim_along_hrel {s : K.P} (h' : K.le s q) (i : GEl (D.I.code.res (K.trans h' h)))
    (x : GEl ((gW lv D).fam (K.trans h' h) i).code) (i₁ : GEl (D₁.I.code.res h'))
    (x₁ : GEl ((gW lv D₁).fam h' i₁).code)
    (rx : HRel ((gW lv D).fam (K.trans h' h) i).code.top ((gW lv D₁).fam h' i₁).code.top s (K.refl s) (K.refl s)
      x.val x₁.val) :
    HRel (M.M (K.trans h' h) i x).code.top (M₁.M h' i₁ x₁).code.top s (K.refl s) (K.refl s)
      (elim lv D M g (K.trans h' h) i x).val (elim lv D₁ M₁ g₁ h' i₁ x₁).val :=
  have Rt := (tr_of_hrel x x₁ (K.refl s) (K.refl s) rx).2
  have m : HRel (mU lv D M (tr x) i.raw (trD lv D x)) (mU lv D₁ M₁ (tr x₁) i₁.raw (trD lv D₁ x₁)) s (K.refl s)
      (K.refl s) (iw lv D M g x) (iw lv D₁ M₁ g₁ x₁) :=
    ⟨mU_along H HM h' (trD lv D x) (trD lv D₁ x₁) Rt,
      along_all H HM Hg h' (tr x) (tr_el x) i.raw (tr_wis x) (tr_el x) i.raw (tr_wis x) (tr x₁) (tr_el x₁) i₁.raw
        (tr_wis x₁) Rt⟩
  ((elim_hrel lv D M g x).symm.trans m).trans (elim_hrel lv D₁ M₁ g₁ x₁)

end ElimAlong

/-- **The clause `FullW.elim_along`.** -/
theorem elim_along (X : Glue.Level.{v, u} K) : ElimAlong X :=
  fun {_ _} _ {_ _ _ _ _} _ {_ _ _ _ _ _} H HM Hg {_} h' i x i₁ x₁ _ rx =>
    toRel (elim_along_hrel H HM Hg h' i x i₁ x₁ (ofRel rx))

end WModel

/-- **Indexed W-types with the recursor into every level, in the sheaf model.** -/
def glueFullW {K : Sheaf.BasePreorder.{v}} [Sheaf.Topology K] (X : Sheaf.Glue.Level.{v, u} K) :
    FullW (glueCore X) :=
  glueFullWOf X (WModel.elim_along X)

namespace WModel

end WModel

end SheafModel
