/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.TowerConv
import SheafModel.PresheafFull

/-!
# Indexed W-types of the step from `n` universes to `n + 1`, without the eliminator

`towerW T P : WFormer (Tower.core T.C n)`. By the kind `Tower.lvl n ℓW` of the level `ℓW` of the W-type:

* formed directly (`n < ℓW`): the W-type of the presheaf model at the signature of the first components (`sigFst`),
  named with `hiCode` (`wHi`, `supHi`);
* at a level from `1` to `n`: the W-type of the model below at the translated signature (`sigT`), as a family of the step
  (`famC`, `wLow`); a node is the node of the model below at the translated subtrees (`childT`, `supLow`).

For the inversion of the trees: `sigT_along`, the positions in both directions (`posC`, `posT`), the subtrees in both
directions (`childT`, `childC`, with `childT_f`, `childC_f`), and the kinds of the levels (`lvl_low`, `lvl_direct`,
`towerW_w_low`, `towerW_w_direct`).
-/

set_option autoImplicit false

universe u

namespace SheafModel

open Sheaf

namespace Tower

variable {K₁ : BasePreorder.{u + 1}} {n : Nat}

/-! ## The direct path: the W-type of the presheaf model -/

section Direct

variable {TC : KripkeCore.{u + 1, u + 1} K₁}

/-- The signature of the presheaf model of a signature of the step: the first components. -/
noncomputable def sigFst {p : (BasePreorder.lift K₁).P} {ℓI ℓA ℓB : Nat} (D : WSig (core TC n) p ℓI ℓA ℓB) :
    WSig (presheafCore (BasePreorder.lift K₁)) p ℓI ℓA ℓB where
  I := D.I.1
  A := Deco.famFst _ D.A
  B := fun {_} h i a => (D.B h i a).1
  B_coh := fun {_ _} h h' i a i' a' ri ra => D.B_coh h h' i a i' a' ri ra
  src := fun {_} h i a b => D.src h i a b
  src_coh := fun {_ _} h h' i a b i' a' b' ri ra rb => D.src_coh h h' i a b i' a' b' ri ra rb

theorem sigFst_along {p q : (BasePreorder.lift K₁).P} (h : (BasePreorder.lift K₁).le q p) {ℓI ℓA ℓB : Nat}
    {D : WSig (core TC n) p ℓI ℓA ℓB} {D₁ : WSig (core TC n) q ℓI ℓA ℓB} (c : WSig.Along h D D₁) :
    WSig.Along h (sigFst D) (sigFst D₁) :=
  ⟨c.1, fun {_} h' y y₁ r => c.2.1 h' y y₁ r, fun {_} h' i a i₁ a₁ ri ra => c.2.2.1 h' i a i₁ a₁ ri ra,
    fun {_} h' i a b i₁ a₁ b₁ ri ra rb => c.2.2.2 h' i a b i₁ a₁ b₁ ri ra rb⟩

/-- The family of the step of a family of the presheaf model at a level formed directly. -/
noncomputable def famHi {p : (BasePreorder.lift K₁).P} {ℓ ℓ' : Nat} {A : ((core TC n).S p).U ℓ} (hd : ℓ' = 0 ∨ n < ℓ')
    (W : KripkeFamily (presheafCore (BasePreorder.lift K₁)) A.1 ℓ') : KripkeFamily (core TC n) A ℓ' where
  fam := fun {_} h x => hiCode (W.fam h x) hd
  resp := fun {_} h {_ _} r => W.resp h r
  nat := fun {_ _} h h' x => W.nat h h' x

/-- The subtrees of the presheaf model of subtrees of the step. -/
noncomputable def childFst {p : (BasePreorder.lift K₁).P} {ℓI ℓA ℓB ℓW : Nat} {D : WSig (core TC n) p ℓI ℓA ℓB}
    (hd : ℓW = 0 ∨ n < ℓW) {W : KripkeFamily (presheafCore (BasePreorder.lift K₁)) D.I.1 ℓW}
    {q : (BasePreorder.lift K₁).P} {h : (BasePreorder.lift K₁).le q p}
    {i : ((core TC n).S q).El ((core TC n).resU h D.I)} {a : ((core TC n).S q).El (D.A.fam h i)}
    (c : WChildren (core TC n) D (famHi hd W) h i a) :
    WChildren (presheafCore (BasePreorder.lift K₁)) (sigFst D) W h i a where
  f := fun {_} h' b => c.f h' b
  coh := fun {_ _} h' h'' b b' r => c.coh h' h'' b b' r

/-- The subtrees of the step of subtrees of the presheaf model. -/
noncomputable def childOfFst {p : (BasePreorder.lift K₁).P} {ℓI ℓA ℓB ℓW : Nat} {D : WSig (core TC n) p ℓI ℓA ℓB}
    (hd : ℓW = 0 ∨ n < ℓW) {W : KripkeFamily (presheafCore (BasePreorder.lift K₁)) D.I.1 ℓW}
    {q : (BasePreorder.lift K₁).P} {h : (BasePreorder.lift K₁).le q p}
    {i : ((core TC n).S q).El ((core TC n).resU h D.I)} {a : ((core TC n).S q).El (D.A.fam h i)}
    (c : WChildren (presheafCore (BasePreorder.lift K₁)) (sigFst D) W h i a) :
    WChildren (core TC n) D (famHi hd W) h i a where
  f := fun {_} h' b => c.f h' b
  coh := fun {_ _} h' h'' b b' r => c.coh h' h'' b b' r

/-- The W-type at a level formed directly: that of the presheaf model. -/
noncomputable def wHi {p : (BasePreorder.lift K₁).P} {ℓI ℓA ℓB ℓW : Nat} (hd : ℓW = 0 ∨ n < ℓW)
    (lv : WLevel ℓI ℓA ℓB ℓW) (D : WSig (core TC n) p ℓI ℓA ℓB) : KripkeFamily (core TC n) D.I ℓW :=
  famHi hd ((presheafFull.{u + 1} K₁).w.toWFormer.w lv (sigFst D))

noncomputable def supHi {p : (BasePreorder.lift K₁).P} {ℓI ℓA ℓB ℓW : Nat} (hd : ℓW = 0 ∨ n < ℓW)
    (lv : WLevel ℓI ℓA ℓB ℓW) (D : WSig (core TC n) p ℓI ℓA ℓB) {q : (BasePreorder.lift K₁).P}
    (h : (BasePreorder.lift K₁).le q p) (i : ((core TC n).S q).El ((core TC n).resU h D.I))
    (a : ((core TC n).S q).El (D.A.fam h i)) (c : WChildren (core TC n) D (wHi hd lv D) h i a) :
    ((core TC n).S q).El ((wHi hd lv D).fam h i) :=
  (presheafFull.{u + 1} K₁).w.toWFormer.sup lv (sigFst D) h i a (childFst hd c)

theorem wHi_along {p q : (BasePreorder.lift K₁).P} (h : (BasePreorder.lift K₁).le q p) {ℓI ℓA ℓB ℓW : Nat}
    (hd : ℓW = 0 ∨ n < ℓW) (lv : WLevel ℓI ℓA ℓB ℓW) {D : WSig (core TC n) p ℓI ℓA ℓB}
    {D₁ : WSig (core TC n) q ℓI ℓA ℓB} (c : WSig.Along h D D₁) :
    FamilyAlong (core TC n) h (wHi hd lv D) (wHi hd lv D₁) :=
  fun {_} h' y y₁ r => (presheafFull.{u + 1} K₁).w.toWFormer.w_along h lv (sigFst_along h c) h' y y₁ r

theorem supHi_res {p : (BasePreorder.lift K₁).P} {ℓI ℓA ℓB ℓW : Nat} (hd : ℓW = 0 ∨ n < ℓW)
    (lv : WLevel ℓI ℓA ℓB ℓW) (D : WSig (core TC n) p ℓI ℓA ℓB) {q s : (BasePreorder.lift K₁).P}
    (h : (BasePreorder.lift K₁).le q p) (h' : (BasePreorder.lift K₁).le s q)
    (i : ((core TC n).S q).El ((core TC n).resU h D.I)) (a : ((core TC n).S q).El (D.A.fam h i))
    (c : WChildren (core TC n) D (wHi hd lv D) h i a)
    (i' : ((core TC n).S s).El ((core TC n).resU ((BasePreorder.lift K₁).trans h' h) D.I))
    (a' : ((core TC n).S s).El (D.A.fam ((BasePreorder.lift K₁).trans h' h) i'))
    (c' : WChildren (core TC n) D (wHi hd lv D) ((BasePreorder.lift K₁).trans h' h) i' a')
    (ri : Related ((core TC n).S s) ((core TC n).resEl h' i) i')
    (ra : Related ((core TC n).S s) ((core TC n).resEl h' a) a')
    (H : ∀ {t : (BasePreorder.lift K₁).P} (h'' : (BasePreorder.lift K₁).le t s)
      (b : ((core TC n).S t).El (D.B ((BasePreorder.lift K₁).trans ((BasePreorder.lift K₁).trans h'' h') h)
        (resR (core TC n) h ((BasePreorder.lift K₁).trans h'' h') i)
        (D.resA h ((BasePreorder.lift K₁).trans h'' h') i a)))
      (b' : ((core TC n).S t).El (D.B ((BasePreorder.lift K₁).trans h'' ((BasePreorder.lift K₁).trans h' h))
        (resR (core TC n) ((BasePreorder.lift K₁).trans h' h) h'' i')
        (D.resA ((BasePreorder.lift K₁).trans h' h) h'' i' a'))),
      Related ((core TC n).S t) b b' →
        Related ((core TC n).S t) (c.f ((BasePreorder.lift K₁).trans h'' h') b) (c'.f h'' b')) :
    Related ((core TC n).S s) ((core TC n).resEl h' (supHi hd lv D h i a c))
      (supHi hd lv D ((BasePreorder.lift K₁).trans h' h) i' a' c') :=
  (presheafFull.{u + 1} K₁).w.toWFormer.sup_res lv (sigFst D) h h' i a (childFst hd c) i' a' (childFst hd c') ri ra
    (fun {_} h'' b b' r => H h'' b b' r)

theorem supHi_along {p q : (BasePreorder.lift K₁).P} (h : (BasePreorder.lift K₁).le q p) {ℓI ℓA ℓB ℓW : Nat}
    (hd : ℓW = 0 ∨ n < ℓW) (lv : WLevel ℓI ℓA ℓB ℓW) {D : WSig (core TC n) p ℓI ℓA ℓB}
    {D₁ : WSig (core TC n) q ℓI ℓA ℓB} (hD : WSig.Along h D D₁) {s : (BasePreorder.lift K₁).P}
    (h' : (BasePreorder.lift K₁).le s q)
    (i : ((core TC n).S s).El ((core TC n).resU ((BasePreorder.lift K₁).trans h' h) D.I))
    (a : ((core TC n).S s).El (D.A.fam ((BasePreorder.lift K₁).trans h' h) i))
    (c : WChildren (core TC n) D (wHi hd lv D) ((BasePreorder.lift K₁).trans h' h) i a)
    (i₁ : ((core TC n).S s).El ((core TC n).resU h' D₁.I)) (a₁ : ((core TC n).S s).El (D₁.A.fam h' i₁))
    (c₁ : WChildren (core TC n) D₁ (wHi hd lv D₁) h' i₁ a₁) (ri : Related ((core TC n).S s) i i₁)
    (ra : Related ((core TC n).S s) a a₁)
    (H : ∀ {t : (BasePreorder.lift K₁).P} (h'' : (BasePreorder.lift K₁).le t s)
      (b : ((core TC n).S t).El (D.B ((BasePreorder.lift K₁).trans h'' ((BasePreorder.lift K₁).trans h' h))
        (resR (core TC n) ((BasePreorder.lift K₁).trans h' h) h'' i)
        (D.resA ((BasePreorder.lift K₁).trans h' h) h'' i a)))
      (b₁ : ((core TC n).S t).El (D₁.B ((BasePreorder.lift K₁).trans h'' h') (resR (core TC n) h' h'' i₁)
        (D₁.resA h' h'' i₁ a₁))),
      Related ((core TC n).S t) b b₁ → Related ((core TC n).S t) (c.f h'' b) (c₁.f h'' b₁)) :
    Related ((core TC n).S s) (supHi hd lv D ((BasePreorder.lift K₁).trans h' h) i a c)
      (supHi hd lv D₁ h' i₁ a₁ c₁) :=
  (presheafFull.{u + 1} K₁).w.toWFormer.sup_along h lv (sigFst_along h hD) h' i a (childFst hd c) i₁ a₁
    (childFst hd c₁) ri ra (fun {_} h'' b b₁ r => H h'' b b₁ r)

end Direct

/-! ## Elements of the step and of the model below -/

section Low

variable {T : FullFormers.{u + 1, u + 1} False K₁ n} (P : PropSieve T.C)

theorem elT_elT'_related {p : (BasePreorder.lift K₁).P} {ℓ : Nat} (A : ((core T.C n).S p).U ℓ) (h : ℓ ≤ n)
    (y : (T.C.S p.down).El (codeT P A h)) : Related (T.C.S p.down) (elT P A h (elT' P A h y)) y :=
  Related.of_eqv (elT_elT' P A h y)

theorem elT'_elT_related {p : (BasePreorder.lift K₁).P} {ℓ : Nat} (A : ((core T.C n).S p).U ℓ) (h : ℓ ≤ n)
    (x : ((core T.C n).S p).El A) : Related ((core T.C n).S p) (elT' P A h (elT P A h x)) x :=
  Related.of_eqv (elT'_elT P A h x)

/-- Two elements of codes of `T` are related exactly when their elements of the step are. -/
theorem elT'_related_iff {p : (BasePreorder.lift K₁).P} {ℓ : Nat} {A B : ((core T.C n).S p).U ℓ} (h : ℓ ≤ n)
    (y : (T.C.S p.down).El (codeT P A h)) (y' : (T.C.S p.down).El (codeT P B h)) :
    Related ((core T.C n).S p) (elT' P A h y) (elT' P B h y') ↔ Related (T.C.S p.down) y y' :=
  ⟨fun r => Related.trans (Related.symm (elT_elT'_related P A h y))
      (Related.trans ((elT_related_iff P h _ _).mp r) (elT_elT'_related P B h y')),
    fun r => (elT_related_iff P h _ _).mpr (Related.trans (elT_elT'_related P A h y)
      (Related.trans r (Related.symm (elT_elT'_related P B h y'))))⟩

/-- An element is related to the restriction of another exactly when their elements of `T` are. -/
theorem resEl_related_iff {p q : (BasePreorder.lift K₁).P} (hq : (BasePreorder.lift K₁).le q p) {ℓ : Nat}
    {A : ((core T.C n).S p).U ℓ} {A' : ((core T.C n).S q).U ℓ}
    (h : ℓ ≤ n) (x : ((core T.C n).S p).El A) (x' : ((core T.C n).S q).El A') :
    Related ((core T.C n).S q) ((core T.C n).resEl hq x) x' ↔
      Related (T.C.S q.down) (T.C.resEl hq (elT P A h x)) (elT P A' h x') :=
  ⟨fun r => Related.trans (Related.symm (elT_res P hq h x)) ((elT_related_iff P h _ _).mp r),
    fun r => (elT_related_iff P h _ _).mpr (Related.trans (elT_res P hq h x) r)⟩

/-- The restriction of the element of the step of an element of `T`. -/
theorem elT'_res {p q : (BasePreorder.lift K₁).P} (hq : (BasePreorder.lift K₁).le q p) {ℓ : Nat}
    {A : ((core T.C n).S p).U ℓ} {A' : ((core T.C n).S q).U ℓ}
    (h : ℓ ≤ n) (y : (T.C.S p.down).El (codeT P A h)) (y' : (T.C.S q.down).El (codeT P A' h))
    (r : Related (T.C.S q.down) (T.C.resEl hq y) y') :
    Related ((core T.C n).S q) ((core T.C n).resEl hq (elT' P A h y)) (elT' P A' h y') :=
  (resEl_related_iff P hq h _ _).mpr (Related.trans (T.C.resEl_related hq (elT_elT'_related P A h y))
    (Related.trans r (Related.symm (elT_elT'_related P A' h y'))))

/-- The element of the step of the restriction of an element of `T` related to the element of `T` of an index. -/
theorem elRes'_resR {p q s : (BasePreorder.lift K₁).P} (h : (BasePreorder.lift K₁).le q p)
    (h' : (BasePreorder.lift K₁).le s q) {ℓ : Nat} (A : ((core T.C n).S p).U ℓ) (hA : ℓ ≤ n)
    (i : ((core T.C n).S q).El ((core T.C n).resU h A)) (iT : (T.C.S q.down).El (T.C.resU h (codeT P A hA)))
    (ri : Related (T.C.S q.down) (elRes P A hA h i) iT) :
    Related ((core T.C n).S s) (elRes' P A hA ((BasePreorder.lift K₁).trans h' h) (resR T.C h h' iT))
      (resR (core T.C n) h h' i) :=
  (elT_related_iff P hA _ _).mpr (Related.trans (elT_elRes' P A hA ((BasePreorder.lift K₁).trans h' h) _)
    (Related.trans (Related.symm (Related.cast _ _))
      (Related.trans (T.C.resEl_related h' (Related.trans (Related.symm ri) (elRes_related P A hA h i)))
        (Related.trans (Related.symm (elT_res P h' hA i)) ((elT_related_iff P hA _ _).mp (Related.cast _ _))))))

/-! ## Families of the step from families of the model below -/

/-- **The family of the step of a family of `T`.** -/
noncomputable def famC {p : (BasePreorder.lift K₁).P} {ℓ ℓ' : Nat} {A : ((core T.C n).S p).U ℓ} (hA : ℓ ≤ n)
    (hB : ℓ' ≤ n) (G : KripkeFamily T.C (codeT P A hA) ℓ') : KripkeFamily (core T.C n) A ℓ' where
  fam := fun {_} h x => ofCodeT (G.fam h (elRes P A hA h x)) hB
  resp := fun {_} h {x x'} r => ofCodeT_congr P hB
    (G.resp_related h h ((elRes_related_iff P hA h h x x').mp (Related.of_eqv r)))
  nat := fun {_ s} h h' x => (((core T.C n).S s).codeEq_equiv _).trans (ofCodeT_res P h' _ hB)
    (ofCodeT_congr P hB (G.res_related h h' _ _ (elRes_res P A hA h h' x _ (Related.cast _ _))))

theorem famC_along {p q : (BasePreorder.lift K₁).P} (hq : (BasePreorder.lift K₁).le q p) {ℓ ℓ' : Nat}
    {A : ((core T.C n).S p).U ℓ} {A₁ : ((core T.C n).S q).U ℓ}
    (hA : ℓ ≤ n) (hB : ℓ' ≤ n) {G : KripkeFamily T.C (codeT P A hA) ℓ'}
    {G₁ : KripkeFamily T.C (codeT P A₁ hA) ℓ'} (c : FamilyAlong T.C hq G G₁) :
    FamilyAlong (core T.C n) hq (famC P hA hB G) (famC P hA hB G₁) :=
  fun {_} h' y y₁ r => ofCodeT_congr P hB (c h' _ _ ((elRes_related_iff P hA _ _ y y₁).mp r))

/-! ## The signature of the model below -/

/-- **The signature of `T` of a signature of the step** of levels up to `n`. -/
noncomputable def sigT {p : (BasePreorder.lift K₁).P} {ℓI ℓA ℓB : Nat} (hI : ℓI ≤ n) (hA : ℓA ≤ n) (hB : ℓB ≤ n)
    (D : WSig (core T.C n) p ℓI ℓA ℓB) : WSig T.C p.down ℓI ℓA ℓB where
  I := codeT P D.I hI
  A := famT P hI hA D.A
  B := fun {q} h i a =>
    codeT P (D.B (q := ⟨q⟩) h (elRes' P D.I hI (q := ⟨q⟩) h i) (elT' P _ hA a)) hB
  B_coh := fun {q s} h h' i a i' a' ri ra =>
    ((T.C.S s).codeEq_equiv _).trans
      (((T.C.S s).codeEq_equiv _).symm (codeT_res P (p := ⟨q⟩) (q := ⟨s⟩) h' _ hB))
      ((codeT_eq_iff P _ _ hB).mp (D.B_coh (q := ⟨q⟩) (s := ⟨s⟩) h h' _ _ _ _
        (elRes'_res P D.I hI (q := ⟨q⟩) (s := ⟨s⟩) h h' i i' ri)
        (elT'_res P (p := ⟨q⟩) (q := ⟨s⟩) h' hA a a' ra)))
  src := fun {q} h i a b =>
    elRes P D.I hI (q := ⟨q⟩) h (D.src (q := ⟨q⟩) h (elRes' P D.I hI (q := ⟨q⟩) h i) (elT' P _ hA a)
      (elT' P _ hB b))
  src_coh := fun {q s} h h' i a b i' a' b' ri ra rb =>
    elRes_res P D.I hI (q := ⟨q⟩) (s := ⟨s⟩) h h' _ _ (D.src_coh (q := ⟨q⟩) (s := ⟨s⟩) h h' _ _ _ _ _ _
      (elRes'_res P D.I hI (q := ⟨q⟩) (s := ⟨s⟩) h h' i i' ri)
      (elT'_res P (p := ⟨q⟩) (q := ⟨s⟩) h' hA a a' ra)
      (elT'_res P (p := ⟨q⟩) (q := ⟨s⟩) h' hB b b' rb))

/-- **Signatures that restrict to each other have signatures of `T` that restrict to each other.** -/
theorem sigT_along {p q : (BasePreorder.lift K₁).P} (h : (BasePreorder.lift K₁).le q p) {ℓI ℓA ℓB : Nat}
    (hI : ℓI ≤ n) (hA : ℓA ≤ n) (hB : ℓB ≤ n)
    {D : WSig (core T.C n) p ℓI ℓA ℓB} {D₁ : WSig (core T.C n) q ℓI ℓA ℓB} (c : WSig.Along h D D₁) :
    WSig.Along (K := K₁) (p := p.down) (q := q.down) h (sigT P hI hA hB D) (sigT P hI hA hB D₁) :=
  ⟨(codeAlong_iff P h D.I D₁.I hI).mp c.1, famT_along P h hI hA c.2.1,
    fun {s} h' i a i₁ a₁ ri ra => (codeT_eq_iff P _ _ hB).mp (c.2.2.1 (s := ⟨s⟩) h' _ _ _ _
      ((elRes'_related_iff P hI _ _ i i₁).mpr ri) ((elT'_related_iff P hA a a₁).mpr ra)),
    fun {s} h' i a b i₁ a₁ b₁ ri ra rb => (elRes_related_iff P hI _ _ _ _).mp (c.2.2.2 (s := ⟨s⟩) h' _ _ _ _ _ _
      ((elRes'_related_iff P hI _ _ i i₁).mpr ri) ((elT'_related_iff P hA a a₁).mpr ra)
      ((elT'_related_iff P hB b b₁).mpr rb))⟩

end Low

/-! ## The W-type at a level from `1` to `n`: that of the model below -/

section LowW

variable {T : FullFormers.{u + 1, u + 1} False K₁ n} (P : PropSieve T.C) {p : (BasePreorder.lift K₁).P}
  {ℓI ℓA ℓB ℓW : Nat} (lv : WLevel ℓI ℓA ℓB ℓW) (hI : ℓI ≤ n) (hA : ℓA ≤ n) (hB : ℓB ≤ n) (hW : ℓW ≤ n)
  (D : WSig (core T.C n) p ℓI ℓA ℓB)

/-- **The W-type at a level from `1` to `n`**: the family of the step of the W-type of `T` at the signature of `T`. -/
noncomputable def wLow : KripkeFamily (core T.C n) D.I ℓW :=
  famC P hI hW (T.w.w lv (sigT P hI hA hB D))

theorem wLow_along {q : (BasePreorder.lift K₁).P} (h : (BasePreorder.lift K₁).le q p)
    {D₁ : WSig (core T.C n) q ℓI ℓA ℓB} (c : WSig.Along h D D₁) :
    FamilyAlong (core T.C n) h (wLow P lv hI hA hB hW D) (wLow P lv hI hA hB hW D₁) :=
  famC_along P h hI hW (T.w.w_along (p := p.down) (q := q.down) h lv (sigT_along P h hI hA hB c))

/-! ### Shapes -/

/-- The shape of `T` of a shape of the step, at the index of `T` of its index. -/
noncomputable def shT {q : (BasePreorder.lift K₁).P} (h : (BasePreorder.lift K₁).le q p)
    (i : ((core T.C n).S q).El ((core T.C n).resU h D.I)) (a : ((core T.C n).S q).El (D.A.fam h i)) :
    (T.C.S q.down).El ((sigT P hI hA hB D).A.fam h (elRes P D.I hI h i)) :=
  elT P _ hA (((core T.C n).S q).cast
    (D.A.resp_related h h (Related.symm (Related.of_eqv (elRes'_elRes P D.I hI h i)))) a)

theorem shT_related {q : (BasePreorder.lift K₁).P} (h : (BasePreorder.lift K₁).le q p)
    (i : ((core T.C n).S q).El ((core T.C n).resU h D.I)) (a : ((core T.C n).S q).El (D.A.fam h i)) :
    Related (T.C.S q.down) (elT P (D.A.fam h i) hA a) (shT P hI hA hB D h i a) :=
  (elT_related_iff P hA _ _).mp (Related.cast _ _)

/-- The shape of the step of a shape of `T` at the index of `T` of an index. -/
noncomputable def shC {q : (BasePreorder.lift K₁).P} (h : (BasePreorder.lift K₁).le q p)
    (i : ((core T.C n).S q).El ((core T.C n).resU h D.I))
    (aT : (T.C.S q.down).El ((sigT P hI hA hB D).A.fam h (elRes P D.I hI h i))) :
    ((core T.C n).S q).El (D.A.fam h i) :=
  ((core T.C n).S q).cast (D.A.resp_related h h (Related.of_eqv (elRes'_elRes P D.I hI h i))) (elT' P _ hA aT)

theorem elT_shC {q : (BasePreorder.lift K₁).P} (h : (BasePreorder.lift K₁).le q p)
    (i : ((core T.C n).S q).El ((core T.C n).resU h D.I))
    (aT : (T.C.S q.down).El ((sigT P hI hA hB D).A.fam h (elRes P D.I hI h i))) :
    Related (T.C.S q.down) (elT P (D.A.fam h i) hA (shC P hI hA hB D h i aT)) aT :=
  Related.trans ((elT_related_iff P hA _ _).mp (Related.symm (Related.cast _ _))) (elT_elT'_related P _ hA aT)

/-! ### Positions and subtrees

An index `i` and a shape `a` of the step, and an index `iT` and a shape `aT` of `T` related to their elements of
`T`. -/

section Pos

variable {q : (BasePreorder.lift K₁).P} (h : (BasePreorder.lift K₁).le q p)
  (i : ((core T.C n).S q).El ((core T.C n).resU h D.I)) (a : ((core T.C n).S q).El (D.A.fam h i))
  (iT : (T.C.S q.down).El (T.C.resU h (codeT P D.I hI)))
  (aT : (T.C.S q.down).El ((sigT P hI hA hB D).A.fam h iT))

/-- The element of the step of the restricted shape of `T` is the restricted shape. -/
theorem elT'_resA (ra : Related (T.C.S q.down) (elT P (D.A.fam h i) hA a) aT) {s : (BasePreorder.lift K₁).P}
    (h' : (BasePreorder.lift K₁).le s q) :
    Related ((core T.C n).S s)
      (elT' P (D.A.fam ((BasePreorder.lift K₁).trans h' h)
        (elRes' P D.I hI ((BasePreorder.lift K₁).trans h' h) (resR T.C h h' iT))) hA
        ((sigT P hI hA hB D).resA h h' iT aT))
      (D.resA h h' i a) :=
  (elT_related_iff P hA _ _).mpr (Related.trans (elT_elT'_related P _ hA _)
    (Related.trans (Related.symm (Related.cast _ _))
      (Related.trans (T.C.resEl_related h' (Related.symm ra))
        (Related.trans (Related.symm (elT_res P h' hA a)) ((elT_related_iff P hA _ _).mp (Related.cast _ _))))))

/-- The positions of the restricted shape of `T` and of the restricted shape are equal codes. -/
theorem posEq (ri : Related (T.C.S q.down) (elRes P D.I hI h i) iT)
    (ra : Related (T.C.S q.down) (elT P (D.A.fam h i) hA a) aT) {s : (BasePreorder.lift K₁).P}
    (h' : (BasePreorder.lift K₁).le s q) :
    ((core T.C n).S s).CodeEq
      (D.B ((BasePreorder.lift K₁).trans h' h)
        (elRes' P D.I hI ((BasePreorder.lift K₁).trans h' h) (resR T.C h h' iT))
        (elT' P _ hA ((sigT P hI hA hB D).resA h h' iT aT)))
      (D.B ((BasePreorder.lift K₁).trans h' h) (resR (core T.C n) h h' i) (D.resA h h' i a)) :=
  D.B_rel _ (elRes'_resR P h h' D.I hI i iT ri) (elT'_resA P hI hA hB D h i a iT aT ra h')

/-- **The position of the step of a position of `T`.** -/
noncomputable def posC (ri : Related (T.C.S q.down) (elRes P D.I hI h i) iT)
    (ra : Related (T.C.S q.down) (elT P (D.A.fam h i) hA a) aT) {s : (BasePreorder.lift K₁).P}
    (h' : (BasePreorder.lift K₁).le s q)
    (b : (T.C.S s.down).El ((sigT P hI hA hB D).B ((BasePreorder.lift K₁).trans h' h) (resR T.C h h' iT)
      ((sigT P hI hA hB D).resA h h' iT aT))) :
    ((core T.C n).S s).El (D.B ((BasePreorder.lift K₁).trans h' h) (resR (core T.C n) h h' i)
      (D.resA h h' i a)) :=
  ((core T.C n).S s).cast (posEq P hI hA hB D h i a iT aT ri ra h') (elT' P _ hB b)

theorem elT_posC (ri : Related (T.C.S q.down) (elRes P D.I hI h i) iT)
    (ra : Related (T.C.S q.down) (elT P (D.A.fam h i) hA a) aT) {s : (BasePreorder.lift K₁).P}
    (h' : (BasePreorder.lift K₁).le s q)
    (b : (T.C.S s.down).El ((sigT P hI hA hB D).B ((BasePreorder.lift K₁).trans h' h) (resR T.C h h' iT)
      ((sigT P hI hA hB D).resA h h' iT aT))) :
    Related (T.C.S s.down) (elT P _ hB (posC P hI hA hB D h i a iT aT ri ra h' b)) b :=
  Related.trans ((elT_related_iff P hB _ _).mp (Related.symm (Related.cast _ _))) (elT_elT'_related P _ hB b)

/-- **The position of `T` of a position of the step.** -/
noncomputable def posT (ri : Related (T.C.S q.down) (elRes P D.I hI h i) iT)
    (ra : Related (T.C.S q.down) (elT P (D.A.fam h i) hA a) aT) {s : (BasePreorder.lift K₁).P}
    (h' : (BasePreorder.lift K₁).le s q)
    (b : ((core T.C n).S s).El (D.B ((BasePreorder.lift K₁).trans h' h) (resR (core T.C n) h h' i)
      (D.resA h h' i a))) :
    (T.C.S s.down).El ((sigT P hI hA hB D).B ((BasePreorder.lift K₁).trans h' h) (resR T.C h h' iT)
      ((sigT P hI hA hB D).resA h h' iT aT)) :=
  elT P _ hB (((core T.C n).S s).cast
    ((((core T.C n).S s).codeEq_equiv _).symm (posEq P hI hA hB D h i a iT aT ri ra h')) b)

theorem posT_related (ri : Related (T.C.S q.down) (elRes P D.I hI h i) iT)
    (ra : Related (T.C.S q.down) (elT P (D.A.fam h i) hA a) aT) {s : (BasePreorder.lift K₁).P}
    (h' : (BasePreorder.lift K₁).le s q)
    (b : ((core T.C n).S s).El (D.B ((BasePreorder.lift K₁).trans h' h) (resR (core T.C n) h h' i)
      (D.resA h h' i a))) :
    Related (T.C.S s.down) (posT P hI hA hB D h i a iT aT ri ra h' b) (elT P _ hB b) :=
  (elT_related_iff P hB _ _).mp (Related.symm (Related.cast _ _))

theorem posT_posC (ri : Related (T.C.S q.down) (elRes P D.I hI h i) iT)
    (ra : Related (T.C.S q.down) (elT P (D.A.fam h i) hA a) aT) {s : (BasePreorder.lift K₁).P}
    (h' : (BasePreorder.lift K₁).le s q)
    (b : (T.C.S s.down).El ((sigT P hI hA hB D).B ((BasePreorder.lift K₁).trans h' h) (resR T.C h h' iT)
      ((sigT P hI hA hB D).resA h h' iT aT))) :
    Related (T.C.S s.down)
      (posT P hI hA hB D h i a iT aT ri ra h' (posC P hI hA hB D h i a iT aT ri ra h' b)) b :=
  Related.trans (posT_related P hI hA hB D h i a iT aT ri ra h' _) (elT_posC P hI hA hB D h i a iT aT ri ra h' b)

theorem posC_posT (ri : Related (T.C.S q.down) (elRes P D.I hI h i) iT)
    (ra : Related (T.C.S q.down) (elT P (D.A.fam h i) hA a) aT) {s : (BasePreorder.lift K₁).P}
    (h' : (BasePreorder.lift K₁).le s q)
    (b : ((core T.C n).S s).El (D.B ((BasePreorder.lift K₁).trans h' h) (resR (core T.C n) h h' i)
      (D.resA h h' i a))) :
    Related ((core T.C n).S s)
      (posC P hI hA hB D h i a iT aT ri ra h' (posT P hI hA hB D h i a iT aT ri ra h' b)) b :=
  (elT_related_iff P hB _ _).mpr (Related.trans (elT_posC P hI hA hB D h i a iT aT ri ra h' _)
    (posT_related P hI hA hB D h i a iT aT ri ra h' b))

/-- The index of the subtree of `T` at a position of `T` is the index of the subtree at its position of the step. -/
theorem src_posC (ri : Related (T.C.S q.down) (elRes P D.I hI h i) iT)
    (ra : Related (T.C.S q.down) (elT P (D.A.fam h i) hA a) aT) {s : (BasePreorder.lift K₁).P}
    (h' : (BasePreorder.lift K₁).le s q)
    (b : (T.C.S s.down).El ((sigT P hI hA hB D).B ((BasePreorder.lift K₁).trans h' h) (resR T.C h h' iT)
      ((sigT P hI hA hB D).resA h h' iT aT))) :
    Related (T.C.S s.down)
      ((sigT P hI hA hB D).src ((BasePreorder.lift K₁).trans h' h) (resR T.C h h' iT)
        ((sigT P hI hA hB D).resA h h' iT aT) b)
      (elRes P D.I hI ((BasePreorder.lift K₁).trans h' h)
        (D.src ((BasePreorder.lift K₁).trans h' h) (resR (core T.C n) h h' i) (D.resA h h' i a)
          (posC P hI hA hB D h i a iT aT ri ra h' b))) :=
  (elRes_related_iff P hI _ _ _ _).mp (D.src_rel _ (elRes'_resR P h h' D.I hI i iT ri)
    (elT'_resA P hI hA hB D h i a iT aT ra h') (Related.cast _ _))

/-- The index of the subtree of `T` at the position of `T` of a position is the index of the subtree. -/
theorem src_posT (ri : Related (T.C.S q.down) (elRes P D.I hI h i) iT)
    (ra : Related (T.C.S q.down) (elT P (D.A.fam h i) hA a) aT) {s : (BasePreorder.lift K₁).P}
    (h' : (BasePreorder.lift K₁).le s q)
    (b : ((core T.C n).S s).El (D.B ((BasePreorder.lift K₁).trans h' h) (resR (core T.C n) h h' i)
      (D.resA h h' i a))) :
    Related (T.C.S s.down)
      ((sigT P hI hA hB D).src ((BasePreorder.lift K₁).trans h' h) (resR T.C h h' iT)
        ((sigT P hI hA hB D).resA h h' iT aT) (posT P hI hA hB D h i a iT aT ri ra h' b))
      (elRes P D.I hI ((BasePreorder.lift K₁).trans h' h)
        (D.src ((BasePreorder.lift K₁).trans h' h) (resR (core T.C n) h h' i) (D.resA h h' i a) b)) :=
  (elRes_related_iff P hI _ _ _ _).mp (D.src_rel _ (elRes'_resR P h h' D.I hI i iT ri)
    (elT'_resA P hI hA hB D h i a iT aT ra h')
    (Related.trans (elT'_elT_related P _ hB _) (Related.symm (Related.cast _ _))))

/-- **The subtrees of `T` of subtrees of the step.** -/
noncomputable def childT (c : WChildren (core T.C n) D (wLow P lv hI hA hB hW D) h i a)
    (ri : Related (T.C.S q.down) (elRes P D.I hI h i) iT)
    (ra : Related (T.C.S q.down) (elT P (D.A.fam h i) hA a) aT) :
    WChildren T.C (sigT P hI hA hB D) (T.w.w lv (sigT P hI hA hB D)) h iT aT where
  f := fun {s} h' b => (T.C.S s).cast
    ((T.w.w lv (sigT P hI hA hB D)).resp_related _ _
      (Related.symm (src_posC P hI hA hB D h i a iT aT ri ra (s := ⟨s⟩) h' b)))
    (toElT P hW (c.f (s := ⟨s⟩) h' (posC P hI hA hB D h i a iT aT ri ra (s := ⟨s⟩) h' b)))
  coh := fun {s t} h' h'' b b' r =>
    Related.trans (T.C.resEl_related h'' (Related.trans (Related.symm (Related.cast _ _)) (toElT_related P hW _)))
      (Related.trans
        ((resEl_related_iff P (p := ⟨s⟩) (q := ⟨t⟩) h'' hW _ _).mp (c.coh (s := ⟨s⟩) (t := ⟨t⟩) h' h'' _ _
          ((resEl_related_iff P (p := ⟨s⟩) (q := ⟨t⟩) h'' hB _ _).mpr
            (Related.trans (T.C.resEl_related h'' (elT_posC P hI hA hB D h i a iT aT ri ra (s := ⟨s⟩) h' b))
              (Related.trans r (Related.symm
                (elT_posC P hI hA hB D h i a iT aT ri ra (s := ⟨t⟩) (K₁.trans h'' h') b')))))))
        (Related.trans (Related.symm (toElT_related P hW _)) (Related.cast _ _)))

/-- The subtree of `T` at a position of `T` is the element of `T` of the subtree at its position of the step. -/
theorem childT_f (c : WChildren (core T.C n) D (wLow P lv hI hA hB hW D) h i a)
    (ri : Related (T.C.S q.down) (elRes P D.I hI h i) iT)
    (ra : Related (T.C.S q.down) (elT P (D.A.fam h i) hA a) aT) {s : (BasePreorder.lift K₁).P}
    (h' : (BasePreorder.lift K₁).le s q)
    (b : (T.C.S s.down).El ((sigT P hI hA hB D).B ((BasePreorder.lift K₁).trans h' h) (resR T.C h h' iT)
      ((sigT P hI hA hB D).resA h h' iT aT))) :
    Related (T.C.S s.down) ((childT P lv hI hA hB hW D h i a iT aT c ri ra).f h' b)
      (elT P _ hW (c.f h' (posC P hI hA hB D h i a iT aT ri ra h' b))) :=
  Related.trans (Related.symm (Related.cast _ _)) (toElT_related P hW _)

/-- The code of the trees of the step at the index of a subtree is that of the trees of `T`. -/
theorem childEq (ri : Related (T.C.S q.down) (elRes P D.I hI h i) iT)
    (ra : Related (T.C.S q.down) (elT P (D.A.fam h i) hA a) aT) {s : (BasePreorder.lift K₁).P}
    (h' : (BasePreorder.lift K₁).le s q)
    (b : ((core T.C n).S s).El (D.B ((BasePreorder.lift K₁).trans h' h) (resR (core T.C n) h h' i)
      (D.resA h h' i a))) :
    ((core T.C n).S s).CodeEq
      (ofCodeT ((T.w.w lv (sigT P hI hA hB D)).fam ((BasePreorder.lift K₁).trans h' h)
        ((sigT P hI hA hB D).src ((BasePreorder.lift K₁).trans h' h) (resR T.C h h' iT)
          ((sigT P hI hA hB D).resA h h' iT aT) (posT P hI hA hB D h i a iT aT ri ra h' b))) hW)
      ((wLow P lv hI hA hB hW D).fam ((BasePreorder.lift K₁).trans h' h)
        (D.src ((BasePreorder.lift K₁).trans h' h) (resR (core T.C n) h h' i) (D.resA h h' i a) b)) :=
  ofCodeT_congr P hW
    (Y := (T.w.w lv (sigT P hI hA hB D)).fam ((BasePreorder.lift K₁).trans h' h)
      (elRes P D.I hI ((BasePreorder.lift K₁).trans h' h)
        (D.src ((BasePreorder.lift K₁).trans h' h) (resR (core T.C n) h h' i) (D.resA h h' i a) b)))
    ((T.w.w lv (sigT P hI hA hB D)).resp_related _ _ (src_posT P hI hA hB D h i a iT aT ri ra h' b))

/-- **The subtrees of the step of subtrees of `T`.** -/
noncomputable def childC (cT : WChildren T.C (sigT P hI hA hB D) (T.w.w lv (sigT P hI hA hB D)) h iT aT)
    (ri : Related (T.C.S q.down) (elRes P D.I hI h i) iT)
    (ra : Related (T.C.S q.down) (elT P (D.A.fam h i) hA a) aT) :
    WChildren (core T.C n) D (wLow P lv hI hA hB hW D) h i a where
  f := fun {s} h' b => ((core T.C n).S s).cast (childEq P lv hI hA hB hW D h i a iT aT ri ra h' b)
    (ofElT P hW (cT.f h' (posT P hI hA hB D h i a iT aT ri ra h' b)))
  coh := fun {_ _} h' h'' b b' r =>
    (resEl_related_iff P h'' hW _ _).mpr
      (Related.trans (T.C.resEl_related h''
          (Related.trans ((elT_related_iff P hW _ _).mp (Related.symm (Related.cast _ _))) (elT_ofElT P hW _)))
        (Related.trans
          (cT.coh h' h'' _ _
            (Related.trans (T.C.resEl_related h'' (posT_related P hI hA hB D h i a iT aT ri ra h' b))
              (Related.trans ((resEl_related_iff P h'' hB _ _).mp r)
                (Related.symm (posT_related P hI hA hB D h i a iT aT ri ra
                  ((BasePreorder.lift K₁).trans h'' h') b')))))
          (Related.symm
            (Related.trans ((elT_related_iff P hW _ _).mp (Related.symm (Related.cast _ _)))
              (elT_ofElT P hW _)))))

/-- The element of `T` of the subtree at a position is the subtree of `T` at its position of `T`. -/
theorem childC_f (cT : WChildren T.C (sigT P hI hA hB D) (T.w.w lv (sigT P hI hA hB D)) h iT aT)
    (ri : Related (T.C.S q.down) (elRes P D.I hI h i) iT)
    (ra : Related (T.C.S q.down) (elT P (D.A.fam h i) hA a) aT) {s : (BasePreorder.lift K₁).P}
    (h' : (BasePreorder.lift K₁).le s q)
    (b : ((core T.C n).S s).El (D.B ((BasePreorder.lift K₁).trans h' h) (resR (core T.C n) h h' i)
      (D.resA h h' i a))) :
    Related (T.C.S s.down) (elT P _ hW ((childC P lv hI hA hB hW D h i a iT aT cT ri ra).f h' b))
      (cT.f h' (posT P hI hA hB D h i a iT aT ri ra h' b)) :=
  Related.trans ((elT_related_iff P hW _ _).mp (Related.symm
    (Related.cast (childEq P lv hI hA hB hW D h i a iT aT ri ra h' b)
      (ofElT P hW (cT.f h' (posT P hI hA hB D h i a iT aT ri ra h' b)))))) (elT_ofElT P hW _)

end Pos

/-! ### Nodes -/

/-- **The node at a level from `1` to `n`**: the node of `T` at the subtrees of `T`. -/
noncomputable def supLow {q : (BasePreorder.lift K₁).P} (h : (BasePreorder.lift K₁).le q p)
    (i : ((core T.C n).S q).El ((core T.C n).resU h D.I)) (a : ((core T.C n).S q).El (D.A.fam h i))
    (c : WChildren (core T.C n) D (wLow P lv hI hA hB hW D) h i a) :
    ((core T.C n).S q).El ((wLow P lv hI hA hB hW D).fam h i) :=
  ofElT P hW (T.w.sup lv (sigT P hI hA hB D) h (elRes P D.I hI h i) (shT P hI hA hB D h i a)
    (childT P lv hI hA hB hW D h i a (elRes P D.I hI h i) (shT P hI hA hB D h i a) c (Related.refl _)
      (shT_related P hI hA hB D h i a)))

/-- The element of `T` of a node is the node of `T`. -/
theorem elT_supLow {q : (BasePreorder.lift K₁).P} (h : (BasePreorder.lift K₁).le q p)
    (i : ((core T.C n).S q).El ((core T.C n).resU h D.I)) (a : ((core T.C n).S q).El (D.A.fam h i))
    (c : WChildren (core T.C n) D (wLow P lv hI hA hB hW D) h i a) :
    Related (T.C.S q.down) (elT P _ hW (supLow P lv hI hA hB hW D h i a c))
      (T.w.sup lv (sigT P hI hA hB D) h (elRes P D.I hI h i) (shT P hI hA hB D h i a)
        (childT P lv hI hA hB hW D h i a (elRes P D.I hI h i) (shT P hI hA hB D h i a) c (Related.refl _)
          (shT_related P hI hA hB D h i a))) :=
  elT_ofElT P hW _

theorem supLow_res {q s : (BasePreorder.lift K₁).P}
    (h : (BasePreorder.lift K₁).le q p) (h' : (BasePreorder.lift K₁).le s q)
    (i : ((core T.C n).S q).El ((core T.C n).resU h D.I)) (a : ((core T.C n).S q).El (D.A.fam h i))
    (c : WChildren (core T.C n) D (wLow P lv hI hA hB hW D) h i a)
    (i' : ((core T.C n).S s).El ((core T.C n).resU ((BasePreorder.lift K₁).trans h' h) D.I))
    (a' : ((core T.C n).S s).El (D.A.fam ((BasePreorder.lift K₁).trans h' h) i'))
    (c' : WChildren (core T.C n) D (wLow P lv hI hA hB hW D) ((BasePreorder.lift K₁).trans h' h) i' a')
    (ri : Related ((core T.C n).S s) ((core T.C n).resEl h' i) i')
    (ra : Related ((core T.C n).S s) ((core T.C n).resEl h' a) a')
    (H : ∀ {t : (BasePreorder.lift K₁).P} (h'' : (BasePreorder.lift K₁).le t s)
      (b : ((core T.C n).S t).El (D.B ((BasePreorder.lift K₁).trans ((BasePreorder.lift K₁).trans h'' h') h)
        (resR (core T.C n) h ((BasePreorder.lift K₁).trans h'' h') i)
        (D.resA h ((BasePreorder.lift K₁).trans h'' h') i a)))
      (b' : ((core T.C n).S t).El (D.B ((BasePreorder.lift K₁).trans h'' ((BasePreorder.lift K₁).trans h' h))
        (resR (core T.C n) ((BasePreorder.lift K₁).trans h' h) h'' i')
        (D.resA ((BasePreorder.lift K₁).trans h' h) h'' i' a'))),
      Related ((core T.C n).S t) b b' →
        Related ((core T.C n).S t) (c.f ((BasePreorder.lift K₁).trans h'' h') b) (c'.f h'' b')) :
    Related ((core T.C n).S s) ((core T.C n).resEl h' (supLow P lv hI hA hB hW D h i a c))
      (supLow P lv hI hA hB hW D ((BasePreorder.lift K₁).trans h' h) i' a' c') :=
  (resEl_related_iff P h' hW _ _).mpr
    (Related.trans (T.C.resEl_related h' (elT_supLow P lv hI hA hB hW D h i a c))
      (Related.trans
        (T.w.sup_res lv (sigT P hI hA hB D) h h' _ _ _ _ _ _
          (elRes_res P D.I hI h h' i i' ri)
          (Related.trans (T.C.resEl_related h' (Related.symm (shT_related P hI hA hB D h i a)))
            (Related.trans ((resEl_related_iff P h' hA _ _).mp ra) (shT_related P hI hA hB D _ i' a')))
          (fun {t} h'' b b' r =>
            Related.trans (childT_f P lv hI hA hB hW D h i a _ _ c _ _ (s := ⟨t⟩) (K₁.trans h'' h') b)
              (Related.trans
                ((elT_related_iff P hW _ _).mp (H (t := ⟨t⟩) h'' _ _
                  ((elT_related_iff P hB _ _).mpr (Related.trans (elT_posC P hI hA hB D h i a _ _ _ _ _ b)
                    (Related.trans r (Related.symm (elT_posC P hI hA hB D _ i' a' _ _ _ _ _ b')))))))
                (Related.symm (childT_f P lv hI hA hB hW D _ i' a' _ _ c' _ _ (s := ⟨t⟩) h'' b')))))
        (Related.symm (elT_supLow P lv hI hA hB hW D _ i' a' c'))))

theorem supLow_along {q : (BasePreorder.lift K₁).P} (h : (BasePreorder.lift K₁).le q p)
    {D₁ : WSig (core T.C n) q ℓI ℓA ℓB} (hD : WSig.Along h D D₁) {s : (BasePreorder.lift K₁).P}
    (h' : (BasePreorder.lift K₁).le s q)
    (i : ((core T.C n).S s).El ((core T.C n).resU ((BasePreorder.lift K₁).trans h' h) D.I))
    (a : ((core T.C n).S s).El (D.A.fam ((BasePreorder.lift K₁).trans h' h) i))
    (c : WChildren (core T.C n) D (wLow P lv hI hA hB hW D) ((BasePreorder.lift K₁).trans h' h) i a)
    (i₁ : ((core T.C n).S s).El ((core T.C n).resU h' D₁.I)) (a₁ : ((core T.C n).S s).El (D₁.A.fam h' i₁))
    (c₁ : WChildren (core T.C n) D₁ (wLow P lv hI hA hB hW D₁) h' i₁ a₁) (ri : Related ((core T.C n).S s) i i₁)
    (ra : Related ((core T.C n).S s) a a₁)
    (H : ∀ {t : (BasePreorder.lift K₁).P} (h'' : (BasePreorder.lift K₁).le t s)
      (b : ((core T.C n).S t).El (D.B ((BasePreorder.lift K₁).trans h'' ((BasePreorder.lift K₁).trans h' h))
        (resR (core T.C n) ((BasePreorder.lift K₁).trans h' h) h'' i)
        (D.resA ((BasePreorder.lift K₁).trans h' h) h'' i a)))
      (b₁ : ((core T.C n).S t).El (D₁.B ((BasePreorder.lift K₁).trans h'' h') (resR (core T.C n) h' h'' i₁)
        (D₁.resA h' h'' i₁ a₁))),
      Related ((core T.C n).S t) b b₁ → Related ((core T.C n).S t) (c.f h'' b) (c₁.f h'' b₁)) :
    Related ((core T.C n).S s) (supLow P lv hI hA hB hW D ((BasePreorder.lift K₁).trans h' h) i a c)
      (supLow P lv hI hA hB hW D₁ h' i₁ a₁ c₁) :=
  (elT_related_iff P hW _ _).mpr
    (Related.trans (elT_supLow P lv hI hA hB hW D _ i a c)
      (Related.trans
        (T.w.sup_along (p := p.down) (q := q.down) h lv (sigT_along P h hI hA hB hD) h' _ _ _ _ _ _
          ((elRes_related_iff P hI _ _ i i₁).mp ri)
          (Related.trans (Related.symm (shT_related P hI hA hB D _ i a))
            (Related.trans ((elT_related_iff P hA _ _).mp ra) (shT_related P hI hA hB D₁ h' i₁ a₁)))
          (fun {t} h'' b b₁ r =>
            Related.trans (childT_f P lv hI hA hB hW D _ i a _ _ c _ _ (s := ⟨t⟩) h'' b)
              (Related.trans
                ((elT_related_iff P hW _ _).mp (H (t := ⟨t⟩) h'' _ _
                  ((elT_related_iff P hB _ _).mpr (Related.trans (elT_posC P hI hA hB D _ i a _ _ _ _ _ b)
                    (Related.trans r (Related.symm (elT_posC P hI hA hB D₁ h' i₁ a₁ _ _ _ _ _ b₁)))))))
                (Related.symm (childT_f P lv hI hA hB hW D₁ h' i₁ a₁ _ _ c₁ _ _ (s := ⟨t⟩) h'' b₁)))))
        (Related.symm (elT_supLow P lv hI hA hB hW D₁ h' i₁ a₁ c₁))))

end LowW

/-! ## The two paths -/

/-- A level from `1` to `n` has the kind `low`. -/
theorem lvl_low {ℓ : Nat} (h₁ : 1 ≤ ℓ) (h₂ : ℓ ≤ n) : lvl n ℓ = Lvl.low h₁ h₂ := by
  generalize lvl n ℓ = d
  cases d with
  | direct h =>
    exact h.elim (fun e => absurd (Nat.le_trans h₁ (Nat.le_of_eq e)) (Nat.not_succ_le_zero 0))
      (fun hl => absurd h₂ (Nat.not_le_of_lt hl))
  | low a b => rfl

/-- A level `0` or above `n` has the kind `direct`. -/
theorem lvl_direct {ℓ : Nat} (hd : ℓ = 0 ∨ n < ℓ) : lvl n ℓ = Lvl.direct hd := by
  generalize lvl n ℓ = d
  cases d with
  | direct h => rfl
  | low a b =>
    exact hd.elim (fun e => absurd (Nat.le_trans a (Nat.le_of_eq e)) (Nat.not_succ_le_zero 0))
      (fun hl => absurd b (Nat.not_le_of_lt hl))

section Both

variable {T : FullFormers.{u + 1, u + 1} False K₁ n} (P : PropSieve T.C)

/-- **The W-type of the step**, by the kind of its level. -/
noncomputable def wOf {p : (BasePreorder.lift K₁).P} {ℓI ℓA ℓB ℓW : Nat} (d : Lvl n ℓW)
    (lv : WLevel ℓI ℓA ℓB ℓW) (D : WSig (core T.C n) p ℓI ℓA ℓB) : KripkeFamily (core T.C n) D.I ℓW :=
  match d with
  | .direct hd => wHi hd lv D
  | .low _ h₂ =>
    wLow P lv (Nat.le_trans lv.1 h₂) (Nat.le_trans lv.2.1 h₂) (Nat.le_trans lv.2.2.1 h₂) h₂ D

/-- **The node of the step**, by the kind of the level of the W-type. -/
noncomputable def supOf {p : (BasePreorder.lift K₁).P} {ℓI ℓA ℓB ℓW : Nat} (d : Lvl n ℓW)
    (lv : WLevel ℓI ℓA ℓB ℓW) (D : WSig (core T.C n) p ℓI ℓA ℓB) {q : (BasePreorder.lift K₁).P}
    (h : (BasePreorder.lift K₁).le q p) (i : ((core T.C n).S q).El ((core T.C n).resU h D.I))
    (a : ((core T.C n).S q).El (D.A.fam h i)) (c : WChildren (core T.C n) D (wOf P d lv D) h i a) :
    ((core T.C n).S q).El ((wOf P d lv D).fam h i) :=
  match d, c with
  | .direct hd, c => supHi hd lv D h i a c
  | .low _ h₂, c =>
    supLow P lv (Nat.le_trans lv.1 h₂) (Nat.le_trans lv.2.1 h₂) (Nat.le_trans lv.2.2.1 h₂) h₂ D h i a c

theorem wOf_along {p q : (BasePreorder.lift K₁).P} (h : (BasePreorder.lift K₁).le q p) {ℓI ℓA ℓB ℓW : Nat}
    (d : Lvl n ℓW) (lv : WLevel ℓI ℓA ℓB ℓW) {D : WSig (core T.C n) p ℓI ℓA ℓB}
    {D₁ : WSig (core T.C n) q ℓI ℓA ℓB} (c : WSig.Along h D D₁) :
    FamilyAlong (core T.C n) h (wOf P d lv D) (wOf P d lv D₁) := by
  cases d with
  | direct hd => exact wHi_along h hd lv c
  | low h₁ h₂ => exact wLow_along P lv _ _ _ h₂ D h c

theorem supOf_res {p : (BasePreorder.lift K₁).P} {ℓI ℓA ℓB ℓW : Nat} (d : Lvl n ℓW)
    (lv : WLevel ℓI ℓA ℓB ℓW) (D : WSig (core T.C n) p ℓI ℓA ℓB) {q s : (BasePreorder.lift K₁).P}
    (h : (BasePreorder.lift K₁).le q p) (h' : (BasePreorder.lift K₁).le s q)
    (i : ((core T.C n).S q).El ((core T.C n).resU h D.I)) (a : ((core T.C n).S q).El (D.A.fam h i))
    (c : WChildren (core T.C n) D (wOf P d lv D) h i a)
    (i' : ((core T.C n).S s).El ((core T.C n).resU ((BasePreorder.lift K₁).trans h' h) D.I))
    (a' : ((core T.C n).S s).El (D.A.fam ((BasePreorder.lift K₁).trans h' h) i'))
    (c' : WChildren (core T.C n) D (wOf P d lv D) ((BasePreorder.lift K₁).trans h' h) i' a')
    (ri : Related ((core T.C n).S s) ((core T.C n).resEl h' i) i')
    (ra : Related ((core T.C n).S s) ((core T.C n).resEl h' a) a')
    (H : ∀ {t : (BasePreorder.lift K₁).P} (h'' : (BasePreorder.lift K₁).le t s)
      (b : ((core T.C n).S t).El (D.B ((BasePreorder.lift K₁).trans ((BasePreorder.lift K₁).trans h'' h') h)
        (resR (core T.C n) h ((BasePreorder.lift K₁).trans h'' h') i)
        (D.resA h ((BasePreorder.lift K₁).trans h'' h') i a)))
      (b' : ((core T.C n).S t).El (D.B ((BasePreorder.lift K₁).trans h'' ((BasePreorder.lift K₁).trans h' h))
        (resR (core T.C n) ((BasePreorder.lift K₁).trans h' h) h'' i')
        (D.resA ((BasePreorder.lift K₁).trans h' h) h'' i' a'))),
      Related ((core T.C n).S t) b b' →
        Related ((core T.C n).S t) (c.f ((BasePreorder.lift K₁).trans h'' h') b) (c'.f h'' b')) :
    Related ((core T.C n).S s) ((core T.C n).resEl h' (supOf P d lv D h i a c))
      (supOf P d lv D ((BasePreorder.lift K₁).trans h' h) i' a' c') := by
  cases d with
  | direct hd => exact supHi_res hd lv D h h' i a c i' a' c' ri ra H
  | low h₁ h₂ => exact supLow_res P lv _ _ _ h₂ D h h' i a c i' a' c' ri ra H

theorem supOf_along {p q : (BasePreorder.lift K₁).P} (h : (BasePreorder.lift K₁).le q p) {ℓI ℓA ℓB ℓW : Nat}
    (d : Lvl n ℓW) (lv : WLevel ℓI ℓA ℓB ℓW) {D : WSig (core T.C n) p ℓI ℓA ℓB}
    {D₁ : WSig (core T.C n) q ℓI ℓA ℓB} (hD : WSig.Along h D D₁) {s : (BasePreorder.lift K₁).P}
    (h' : (BasePreorder.lift K₁).le s q)
    (i : ((core T.C n).S s).El ((core T.C n).resU ((BasePreorder.lift K₁).trans h' h) D.I))
    (a : ((core T.C n).S s).El (D.A.fam ((BasePreorder.lift K₁).trans h' h) i))
    (c : WChildren (core T.C n) D (wOf P d lv D) ((BasePreorder.lift K₁).trans h' h) i a)
    (i₁ : ((core T.C n).S s).El ((core T.C n).resU h' D₁.I)) (a₁ : ((core T.C n).S s).El (D₁.A.fam h' i₁))
    (c₁ : WChildren (core T.C n) D₁ (wOf P d lv D₁) h' i₁ a₁) (ri : Related ((core T.C n).S s) i i₁)
    (ra : Related ((core T.C n).S s) a a₁)
    (H : ∀ {t : (BasePreorder.lift K₁).P} (h'' : (BasePreorder.lift K₁).le t s)
      (b : ((core T.C n).S t).El (D.B ((BasePreorder.lift K₁).trans h'' ((BasePreorder.lift K₁).trans h' h))
        (resR (core T.C n) ((BasePreorder.lift K₁).trans h' h) h'' i)
        (D.resA ((BasePreorder.lift K₁).trans h' h) h'' i a)))
      (b₁ : ((core T.C n).S t).El (D₁.B ((BasePreorder.lift K₁).trans h'' h') (resR (core T.C n) h' h'' i₁)
        (D₁.resA h' h'' i₁ a₁))),
      Related ((core T.C n).S t) b b₁ → Related ((core T.C n).S t) (c.f h'' b) (c₁.f h'' b₁)) :
    Related ((core T.C n).S s) (supOf P d lv D ((BasePreorder.lift K₁).trans h' h) i a c)
      (supOf P d lv D₁ h' i₁ a₁ c₁) := by
  cases d with
  | direct hd => exact supHi_along h hd lv hD h' i a c i₁ a₁ c₁ ri ra H
  | low h₁ h₂ => exact supLow_along P lv _ _ _ h₂ D h hD h' i a c i₁ a₁ c₁ ri ra H

end Both

/-- **The former of indexed W-types of the step**, without the eliminator: the W-type of the presheaf model at the
levels above `n`, and that of the model below at the levels from `1` to `n`. -/
noncomputable def towerW {K₁ : BasePreorder.{u + 1}} {n : Nat} (T : FullFormers.{u + 1, u + 1} False K₁ n)
    (P : PropSieve T.C) : WFormer (Tower.core T.C n) where
  w := fun {_ _ _ _ ℓW} lv D => wOf P (lvl n ℓW) lv D
  sup := fun {_ _ _ _ ℓW} lv D {_} h i a c => supOf P (lvl n ℓW) lv D h i a c
  w_along := fun {_ _} h {_ _ _ ℓW} lv {_ _} c => wOf_along P h (lvl n ℓW) lv c
  sup_res := fun {_ _ _ _ ℓW} lv D {_ _} h h' i a c i' a' c' ri ra H =>
    supOf_res P (lvl n ℓW) lv D h h' i a c i' a' c' ri ra H
  sup_along := fun {_ _} h {_ _ _ ℓW} lv {_ _} hD {_} h' i a c i₁ a₁ c₁ ri ra H =>
    supOf_along P h (lvl n ℓW) lv hD h' i a c i₁ a₁ c₁ ri ra H

/-- At a level from `1` to `n` the W-type of the step is that of the model below. -/
theorem towerW_w_low {T : FullFormers.{u + 1, u + 1} False K₁ n} (P : PropSieve T.C)
    {p : (BasePreorder.lift K₁).P} {ℓI ℓA ℓB ℓW : Nat} (lv : WLevel ℓI ℓA ℓB ℓW) (h₂ : ℓW ≤ n)
    (D : WSig (core T.C n) p ℓI ℓA ℓB) :
    (towerW T P).w lv D =
      wLow P lv (Nat.le_trans lv.1 h₂) (Nat.le_trans lv.2.1 h₂) (Nat.le_trans lv.2.2.1 h₂) h₂ D :=
  congrArg (fun d => wOf P d lv D) (lvl_low lv.2.2.2 h₂)

/-- At a level above `n` the W-type of the step is that of the presheaf model. -/
theorem towerW_w_direct {T : FullFormers.{u + 1, u + 1} False K₁ n} (P : PropSieve T.C)
    {p : (BasePreorder.lift K₁).P} {ℓI ℓA ℓB ℓW : Nat} (lv : WLevel ℓI ℓA ℓB ℓW) (hd : ℓW = 0 ∨ n < ℓW)
    (D : WSig (core T.C n) p ℓI ℓA ℓB) : (towerW T P).w lv D = wHi hd lv D :=
  congrArg (fun d => wOf P d lv D) (lvl_direct hd)

end Tower

end SheafModel
