/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.TowerW
import SheafModel.PresheafInvW
import SheafModel.FullOfInvW

/-!
# The inversion of the trees of the step from `n` universes to `n + 1`

`towerWInv T P I : WInv (Tower.core T.C n) (towerW T P)`, from the inversion `I` of the trees of the model below. By
the kind of the level of the W-type:

* formed directly: the inversion of the trees of the presheaf model at the signature of the first components
  (`shapeHi`, `childrenHi`);
* at a level from `1` to `n`: the shape and the subtrees of the tree of the model below (`shapeLow`, `childrenLow`),
  through `shC` and `childC`. A tree whose tree of the model below is a node has the shape and the subtrees of that
  node (`low_of_sup`).

General lemmas on a former with an inversion: the nodes of related shapes and subtrees are related (`sup_congr'`),
related trees have related shapes and subtrees (`inv_congr`), and a tree related to a node has its shape and subtrees
(`inv_of_sup`).

Well-foundedness is proved for the predicate `AccOf` of a kind of level, which at the kind of the level is `WAcc`.
-/

set_option autoImplicit false

universe u v

namespace SheafModel

open Sheaf

namespace Tower

/-! ## General lemmas -/

section General

variable {K : BasePreorder.{v}} {C : KripkeCore.{v, v} K}

/-- The nodes of related shapes and subtrees of one stage are related. -/
theorem sup_congr' (F : WFormer C) {p : K.P} {ℓI ℓA ℓB ℓW : Nat} (lv : WLevel ℓI ℓA ℓB ℓW)
    (D : WSig C p ℓI ℓA ℓB) {q : K.P} (h : K.le q p) (i : (C.S q).El (C.resU h D.I))
    (a : (C.S q).El (D.A.fam h i)) (c : WChildren C D (F.w lv D) h i a) (i' : (C.S q).El (C.resU h D.I))
    (a' : (C.S q).El (D.A.fam h i')) (c' : WChildren C D (F.w lv D) h i' a') (ri : Related (C.S q) i i')
    (ra : Related (C.S q) a a')
    (H : ∀ {t : K.P} (h'' : K.le t q)
      (b : (C.S t).El (D.B (K.trans h'' h) (resR C h h'' i) (D.resA h h'' i a)))
      (b' : (C.S t).El (D.B (K.trans h'' h) (resR C h h'' i') (D.resA h h'' i' a'))),
      Related (C.S t) b b' → Related (C.S t) (c.f h'' b) (c'.f h'' b')) :
    Related (C.S q) (F.sup lv D h i a c) (F.sup lv D h i' a' c') :=
  Related.trans (Related.symm (C.resEl_refl_related _))
    (F.sup_res lv D h (K.refl q) i a c i' a' c' (Related.trans (C.resEl_refl_related i) ri)
      (Related.trans (C.resEl_refl_related a) ra) (fun {_} h'' b b' r => H h'' b b' r))

variable {F : WFormer C} (I : WInv C F)

/-- Related trees of one stage have related shapes and subtrees. -/
theorem inv_congr {p : K.P} {ℓI ℓA ℓB ℓW : Nat} (lv : WLevel ℓI ℓA ℓB ℓW) (D : WSig C p ℓI ℓA ℓB) {q : K.P}
    (h : K.le q p) (i : (C.S q).El (C.resU h D.I)) (x : (C.S q).El ((F.w lv D).fam h i))
    (i' : (C.S q).El (C.resU h D.I)) (x' : (C.S q).El ((F.w lv D).fam h i')) (ri : Related (C.S q) i i')
    (rx : Related (C.S q) x x') :
    Related (C.S q) (I.shape lv D h i x) (I.shape lv D h i' x') ∧
    ∀ {t : K.P} (h'' : K.le t q)
      (b : (C.S t).El (D.B (K.trans h'' h) (resR C h h'' i) (D.resA h h'' i (I.shape lv D h i x))))
      (b' : (C.S t).El (D.B (K.trans h'' h) (resR C h h'' i') (D.resA h h'' i' (I.shape lv D h i' x')))),
      Related (C.S t) b b' →
      Related (C.S t) ((I.children lv D h i x).f h'' b) ((I.children lv D h i' x').f h'' b') :=
  have R := I.res lv D h (K.refl q) i x i' x' (Related.trans (C.resEl_refl_related i) ri)
    (Related.trans (C.resEl_refl_related x) rx)
  ⟨Related.trans (Related.symm (C.resEl_refl_related _)) R.1, fun {_} h'' b b' r => R.2 h'' b b' r⟩

/-- A tree related to a node has the shape and the subtrees of the node. -/
theorem inv_of_sup {p : K.P} {ℓI ℓA ℓB ℓW : Nat} (lv : WLevel ℓI ℓA ℓB ℓW) (D : WSig C p ℓI ℓA ℓB) {q : K.P}
    (h : K.le q p) (i : (C.S q).El (C.resU h D.I)) (x : (C.S q).El ((F.w lv D).fam h i))
    (i' : (C.S q).El (C.resU h D.I)) (a : (C.S q).El (D.A.fam h i')) (c : WChildren C D (F.w lv D) h i' a)
    (ri : Related (C.S q) i i') (rx : Related (C.S q) x (F.sup lv D h i' a c)) :
    Related (C.S q) (I.shape lv D h i x) a ∧
    ∀ {t : K.P} (h'' : K.le t q)
      (b : (C.S t).El (D.B (K.trans h'' h) (resR C h h'' i) (D.resA h h'' i (I.shape lv D h i x))))
      (b' : (C.S t).El (D.B (K.trans h'' h) (resR C h h'' i') (D.resA h h'' i' a))),
      Related (C.S t) b b' → Related (C.S t) ((I.children lv D h i x).f h'' b) (c.f h'' b') := by
  have R := inv_congr I lv D h i x i' (F.sup lv D h i' a c) ri rx
  refine ⟨Related.trans R.1 (Related.of_eqv (I.shape_sup lv D h i' a c)), fun {t} h'' b b' rb => ?_⟩
  have e : (C.S t).CodeEq (D.B (K.trans h'' h) (resR C h h'' i) (D.resA h h'' i (I.shape lv D h i x)))
      (D.B (K.trans h'' h) (resR C h h'' i')
        (D.resA h h'' i' (I.shape lv D h i' (F.sup lv D h i' a c)))) :=
    D.B_rel _ (resR_congr C h'' ri) (D.resA_congr h h'' R.1)
  exact Related.trans (R.2 h'' b ((C.S t).cast e b) (Related.cast e b))
    (I.children_sup lv D h i' a c h'' _ b' (Related.trans (Related.symm (Related.cast e b)) rb))

end General

variable {K₁ : BasePreorder.{u + 1}} {n : Nat}

local notation "𝕃" => BasePreorder.lift K₁

/-! ## The direct path -/

section Direct

variable {TC : KripkeCore.{u + 1, u + 1} K₁} {p : (BasePreorder.lift K₁).P} {ℓI ℓA ℓB ℓW : Nat}
  (hd : ℓW = 0 ∨ n < ℓW) (lv : WLevel ℓI ℓA ℓB ℓW) (D : WSig (core TC n) p ℓI ℓA ℓB)

/-- The shape of a tree at a level formed directly: that of the presheaf model. -/
noncomputable def shapeHi {q : (𝕃).P} (h : (𝕃).le q p) (i : ((core TC n).S q).El ((core TC n).resU h D.I))
    (x : ((core TC n).S q).El ((wHi hd lv D).fam h i)) : ((core TC n).S q).El (D.A.fam h i) :=
  (presheafWInv.{u + 1} K₁).shape lv (sigFst D) h i x

/-- The subtrees of a tree at a level formed directly: those of the presheaf model. -/
noncomputable def childrenHi {q : (𝕃).P} (h : (𝕃).le q p) (i : ((core TC n).S q).El ((core TC n).resU h D.I))
    (x : ((core TC n).S q).El ((wHi hd lv D).fam h i)) :
    WChildren (core TC n) D (wHi hd lv D) h i (shapeHi hd lv D h i x) :=
  childOfFst hd ((presheafWInv.{u + 1} K₁).children lv (sigFst D) h i x)

end Direct

/-! ## The path of the model below -/

section LowInv

variable {T : FullFormers.{u + 1, u + 1} False K₁ n} (P : PropSieve T.C) (I : WInv T.C T.w)
  {p : (BasePreorder.lift K₁).P} {ℓI ℓA ℓB ℓW : Nat} (lv : WLevel ℓI ℓA ℓB ℓW) (hI : ℓI ≤ n) (hA : ℓA ≤ n)
  (hB : ℓB ≤ n) (hW : ℓW ≤ n) (D : WSig (core T.C n) p ℓI ℓA ℓB)

local notation "ℂ" => core T.C n

section Elem

variable {q : (BasePreorder.lift K₁).P} (h : (BasePreorder.lift K₁).le q p)
  (i : ((core T.C n).S q).El ((core T.C n).resU h D.I))
  (x : ((core T.C n).S q).El ((wLow P lv hI hA hB hW D).fam h i))

/-- **The shape of a tree at a level from `1` to `n`**: the shape of its tree of `T`. -/
noncomputable def shapeLow : ((ℂ).S q).El (D.A.fam h i) :=
  shC P hI hA hB D h i (I.shape lv (sigT P hI hA hB D) h (elRes P D.I hI h i) (toElT P hW x))

theorem elT_shapeLow :
    Related (T.C.S q.down) (elT P (D.A.fam h i) hA (shapeLow P I lv hI hA hB hW D h i x))
      (I.shape lv (sigT P hI hA hB D) h (elRes P D.I hI h i) (toElT P hW x)) :=
  elT_shC P hI hA hB D h i _

/-- **The subtrees of a tree at a level from `1` to `n`**: the subtrees of its tree of `T`. -/
noncomputable def childrenLow :
    WChildren ℂ D (wLow P lv hI hA hB hW D) h i (shapeLow P I lv hI hA hB hW D h i x) :=
  childC P lv hI hA hB hW D h i _ (elRes P D.I hI h i) _
    (I.children lv (sigT P hI hA hB D) h (elRes P D.I hI h i) (toElT P hW x)) (Related.refl _)
    (elT_shC P hI hA hB D h i _)

/-- The position of `T` of a position of the shape of a tree. -/
noncomputable def posL {s : (𝕃).P} (h' : (𝕃).le s q)
    (b : ((ℂ).S s).El (D.B ((𝕃).trans h' h) (resR ℂ h h' i)
      (D.resA h h' i (shapeLow P I lv hI hA hB hW D h i x)))) :
    (T.C.S s.down).El ((sigT P hI hA hB D).B ((𝕃).trans h' h) (resR T.C h h' (elRes P D.I hI h i))
      ((sigT P hI hA hB D).resA h h' (elRes P D.I hI h i)
        (I.shape lv (sigT P hI hA hB D) h (elRes P D.I hI h i) (toElT P hW x)))) :=
  posT P hI hA hB D h i _ (elRes P D.I hI h i) _ (Related.refl _) (elT_shC P hI hA hB D h i _) h' b

theorem posL_related {s : (𝕃).P} (h' : (𝕃).le s q)
    (b : ((ℂ).S s).El (D.B ((𝕃).trans h' h) (resR ℂ h h' i)
      (D.resA h h' i (shapeLow P I lv hI hA hB hW D h i x)))) :
    Related (T.C.S s.down) (posL P I lv hI hA hB hW D h i x h' b) (elT P _ hB b) :=
  posT_related P hI hA hB D h i _ (elRes P D.I hI h i) _ (Related.refl _) (elT_shC P hI hA hB D h i _) h' b

/-- The element of `T` of a subtree is the subtree of the tree of `T` at the position of `T`. -/
theorem elT_childrenLow {s : (𝕃).P} (h' : (𝕃).le s q)
    (b : ((ℂ).S s).El (D.B ((𝕃).trans h' h) (resR ℂ h h' i)
      (D.resA h h' i (shapeLow P I lv hI hA hB hW D h i x)))) :
    Related (T.C.S s.down) (elT P _ hW ((childrenLow P I lv hI hA hB hW D h i x).f h' b))
      ((I.children lv (sigT P hI hA hB D) h (elRes P D.I hI h i) (toElT P hW x)).f h'
        (posL P I lv hI hA hB hW D h i x h' b)) :=
  childC_f P lv hI hA hB hW D h i _ (elRes P D.I hI h i) _
    (I.children lv (sigT P hI hA hB D) h (elRes P D.I hI h i) (toElT P hW x)) (Related.refl _)
    (elT_shC P hI hA hB D h i _) h' b

/-- **A tree whose tree of `T` is a node has the shape and the subtrees of that node.** -/
theorem low_of_sup (iT : (T.C.S q.down).El (T.C.resU h (codeT P D.I hI)))
    (aT : (T.C.S q.down).El ((sigT P hI hA hB D).A.fam h iT))
    (cT : WChildren T.C (sigT P hI hA hB D) (T.w.w lv (sigT P hI hA hB D)) h iT aT)
    (ri : Related (T.C.S q.down) (elRes P D.I hI h i) iT)
    (rx : Related (T.C.S q.down) (elT P _ hW x) (T.w.sup lv (sigT P hI hA hB D) h iT aT cT)) :
    Related (T.C.S q.down) (elT P (D.A.fam h i) hA (shapeLow P I lv hI hA hB hW D h i x)) aT ∧
    ∀ {s : (𝕃).P} (h' : (𝕃).le s q)
      (b : ((ℂ).S s).El (D.B ((𝕃).trans h' h) (resR ℂ h h' i)
        (D.resA h h' i (shapeLow P I lv hI hA hB hW D h i x))))
      (bT : (T.C.S s.down).El ((sigT P hI hA hB D).B ((𝕃).trans h' h) (resR T.C h h' iT)
        ((sigT P hI hA hB D).resA h h' iT aT))),
      Related (T.C.S s.down) (elT P _ hB b) bT →
      Related (T.C.S s.down) (elT P _ hW ((childrenLow P I lv hI hA hB hW D h i x).f h' b)) (cT.f h' bT) :=
  have G := inv_of_sup I lv (sigT P hI hA hB D) h (elRes P D.I hI h i) (toElT P hW x) iT aT cT ri
    (Related.trans (toElT_related P hW x) rx)
  ⟨Related.trans (elT_shapeLow P I lv hI hA hB hW D h i x) G.1,
    fun {_} h' b bT rb => Related.trans (elT_childrenLow P I lv hI hA hB hW D h i x h' b)
      (G.2 h' _ bT (Related.trans (posL_related P I lv hI hA hB hW D h i x h' b) rb))⟩

/-- **A tree is the node of its shape and subtrees.** -/
theorem specLow :
    ((ℂ).S q).Eqv _ x (supLow P lv hI hA hB hW D h i (shapeLow P I lv hI hA hB hW D h i x)
      (childrenLow P I lv hI hA hB hW D h i x)) :=
  Related.eqv ((elT_related_iff P hW _ _).mpr
    (Related.trans (Related.symm (toElT_related P hW x))
      (Related.trans (Related.of_eqv (I.spec lv (sigT P hI hA hB D) h (elRes P D.I hI h i) (toElT P hW x)))
        (Related.trans
          (sup_congr' T.w lv (sigT P hI hA hB D) h _ _ _ _ _ _ (Related.refl _)
            (Related.trans (Related.symm (elT_shapeLow P I lv hI hA hB hW D h i x))
              (shT_related P hI hA hB D h i _))
            (fun {t} h'' _ b' r =>
              Related.trans
                (WChildren.resp _ h'' (Related.trans r (Related.symm
                  (Related.trans (posL_related P I lv hI hA hB hW D h i x (s := ⟨t⟩) h'' _)
                    (elT_posC P hI hA hB D h i _ _ _ _ _ (s := ⟨t⟩) h'' b')))))
                (Related.symm (Related.trans
                  (childT_f P lv hI hA hB hW D h i _ _ _ _ _ _ (s := ⟨t⟩) h'' b')
                  (elT_childrenLow P I lv hI hA hB hW D h i x (s := ⟨t⟩) h'' _)))))
          (Related.symm (elT_supLow P lv hI hA hB hW D h i _ _))))))

end Elem

section Sup

variable {q : (BasePreorder.lift K₁).P} (h : (BasePreorder.lift K₁).le q p)
  (i : ((core T.C n).S q).El ((core T.C n).resU h D.I)) (a : ((core T.C n).S q).El (D.A.fam h i))
  (c : WChildren (core T.C n) D (wLow P lv hI hA hB hW D) h i a)

theorem shape_supLow :
    ((ℂ).S q).Eqv _ (shapeLow P I lv hI hA hB hW D h i (supLow P lv hI hA hB hW D h i a c)) a :=
  Related.eqv ((elT_related_iff P hA _ _).mpr
    (Related.trans (low_of_sup P I lv hI hA hB hW D h i (supLow P lv hI hA hB hW D h i a c) _ _ _ (Related.refl _)
      (elT_supLow P lv hI hA hB hW D h i a c)).1 (Related.symm (shT_related P hI hA hB D h i a))))

theorem children_supLow {s : (𝕃).P} (h' : (𝕃).le s q)
    (b : ((ℂ).S s).El (D.B ((𝕃).trans h' h) (resR ℂ h h' i)
      (D.resA h h' i (shapeLow P I lv hI hA hB hW D h i (supLow P lv hI hA hB hW D h i a c)))))
    (b' : ((ℂ).S s).El (D.B ((𝕃).trans h' h) (resR ℂ h h' i) (D.resA h h' i a)))
    (rb : Related ((ℂ).S s) b b') :
    Related ((ℂ).S s)
      ((childrenLow P I lv hI hA hB hW D h i (supLow P lv hI hA hB hW D h i a c)).f h' b) (c.f h' b') :=
  (elT_related_iff P hW _ _).mpr
    (Related.trans
      ((low_of_sup P I lv hI hA hB hW D h i (supLow P lv hI hA hB hW D h i a c) _ _ _ (Related.refl _)
      (elT_supLow P lv hI hA hB hW D h i a c)).2 h' b
        (posT P hI hA hB D h i a _ _ (Related.refl _) (shT_related P hI hA hB D h i a) h' b')
        (Related.trans ((elT_related_iff P hB _ _).mp rb)
          (Related.symm (posT_related P hI hA hB D h i a _ _ (Related.refl _)
            (shT_related P hI hA hB D h i a) h' b'))))
      (Related.trans (childT_f P lv hI hA hB hW D h i a _ _ c _ _ h' _)
        ((elT_related_iff P hW _ _).mp (WChildren.resp c h'
          (posC_posT P hI hA hB D h i a _ _ (Related.refl _) (shT_related P hI hA hB D h i a) h' b')))))

end Sup

theorem resLow {q s : (𝕃).P} (h : (𝕃).le q p) (h' : (𝕃).le s q) (i : ((ℂ).S q).El ((ℂ).resU h D.I))
    (x : ((ℂ).S q).El ((wLow P lv hI hA hB hW D).fam h i))
    (i' : ((ℂ).S s).El ((ℂ).resU ((𝕃).trans h' h) D.I))
    (x' : ((ℂ).S s).El ((wLow P lv hI hA hB hW D).fam ((𝕃).trans h' h) i'))
    (ri : Related ((ℂ).S s) ((ℂ).resEl h' i) i') (rx : Related ((ℂ).S s) ((ℂ).resEl h' x) x') :
    Related ((ℂ).S s) ((ℂ).resEl h' (shapeLow P I lv hI hA hB hW D h i x))
      (shapeLow P I lv hI hA hB hW D ((𝕃).trans h' h) i' x') ∧
    ∀ {t : (𝕃).P} (h'' : (𝕃).le t s)
      (b : ((ℂ).S t).El (D.B ((𝕃).trans ((𝕃).trans h'' h') h) (resR ℂ h ((𝕃).trans h'' h') i)
        (D.resA h ((𝕃).trans h'' h') i (shapeLow P I lv hI hA hB hW D h i x))))
      (b' : ((ℂ).S t).El (D.B ((𝕃).trans h'' ((𝕃).trans h' h)) (resR ℂ ((𝕃).trans h' h) h'' i')
        (D.resA ((𝕃).trans h' h) h'' i' (shapeLow P I lv hI hA hB hW D ((𝕃).trans h' h) i' x')))),
      Related ((ℂ).S t) b b' →
      Related ((ℂ).S t) ((childrenLow P I lv hI hA hB hW D h i x).f ((𝕃).trans h'' h') b)
        ((childrenLow P I lv hI hA hB hW D ((𝕃).trans h' h) i' x').f h'' b') :=
  have rxT : Related (T.C.S s.down) (T.C.resEl h' (toElT P hW x)) (toElT P hW x') :=
    Related.trans (T.C.resEl_related h' (toElT_related P hW x))
      (Related.trans ((resEl_related_iff P h' hW x x').mp rx) (Related.symm (toElT_related P hW x')))
  have R := I.res lv (sigT P hI hA hB D) h h' _ _ _ _ (elRes_res P D.I hI h h' i i' ri) rxT
  ⟨(resEl_related_iff P h' hA _ _).mpr
      (Related.trans (T.C.resEl_related h' (elT_shapeLow P I lv hI hA hB hW D h i x))
        (Related.trans R.1 (Related.symm (elT_shapeLow P I lv hI hA hB hW D _ i' x')))),
    fun {_} h'' b b' rb => (elT_related_iff P hW _ _).mpr
      (Related.trans (elT_childrenLow P I lv hI hA hB hW D h i x ((𝕃).trans h'' h') b)
        (Related.trans
          (R.2 h'' _ _ (Related.trans (posL_related P I lv hI hA hB hW D h i x ((𝕃).trans h'' h') b)
            (Related.trans ((elT_related_iff P hB _ _).mp rb)
              (Related.symm (posL_related P I lv hI hA hB hW D _ i' x' h'' b')))))
          (Related.symm (elT_childrenLow P I lv hI hA hB hW D _ i' x' h'' b'))))⟩

theorem alongLow {q : (𝕃).P} (h : (𝕃).le q p) {D₁ : WSig ℂ q ℓI ℓA ℓB} (hD : WSig.Along h D D₁)
    {s : (𝕃).P} (h' : (𝕃).le s q) (i : ((ℂ).S s).El ((ℂ).resU ((𝕃).trans h' h) D.I))
    (x : ((ℂ).S s).El ((wLow P lv hI hA hB hW D).fam ((𝕃).trans h' h) i))
    (i₁ : ((ℂ).S s).El ((ℂ).resU h' D₁.I)) (x₁ : ((ℂ).S s).El ((wLow P lv hI hA hB hW D₁).fam h' i₁))
    (ri : Related ((ℂ).S s) i i₁) (rx : Related ((ℂ).S s) x x₁) :
    Related ((ℂ).S s) (shapeLow P I lv hI hA hB hW D ((𝕃).trans h' h) i x)
      (shapeLow P I lv hI hA hB hW D₁ h' i₁ x₁) ∧
    ∀ {t : (𝕃).P} (h'' : (𝕃).le t s)
      (b : ((ℂ).S t).El (D.B ((𝕃).trans h'' ((𝕃).trans h' h)) (resR ℂ ((𝕃).trans h' h) h'' i)
        (D.resA ((𝕃).trans h' h) h'' i (shapeLow P I lv hI hA hB hW D ((𝕃).trans h' h) i x))))
      (b₁ : ((ℂ).S t).El (D₁.B ((𝕃).trans h'' h') (resR ℂ h' h'' i₁)
        (D₁.resA h' h'' i₁ (shapeLow P I lv hI hA hB hW D₁ h' i₁ x₁)))),
      Related ((ℂ).S t) b b₁ →
      Related ((ℂ).S t) ((childrenLow P I lv hI hA hB hW D ((𝕃).trans h' h) i x).f h'' b)
        ((childrenLow P I lv hI hA hB hW D₁ h' i₁ x₁).f h'' b₁) :=
  have rxT : Related (T.C.S s.down) (toElT P hW x) (toElT P hW x₁) :=
    Related.trans (toElT_related P hW x)
      (Related.trans ((elT_related_iff P hW x x₁).mp rx) (Related.symm (toElT_related P hW x₁)))
  have R := I.along (p := p.down) (q := q.down) h lv (sigT_along P h hI hA hB hD) h' _ _ _ _
    ((elRes_related_iff P hI _ _ i i₁).mp ri) rxT
  ⟨(elT_related_iff P hA _ _).mpr
      (Related.trans (elT_shapeLow P I lv hI hA hB hW D _ i x)
        (Related.trans R.1 (Related.symm (elT_shapeLow P I lv hI hA hB hW D₁ h' i₁ x₁)))),
    fun {_} h'' b b₁ rb => (elT_related_iff P hW _ _).mpr
      (Related.trans (elT_childrenLow P I lv hI hA hB hW D _ i x h'' b)
        (Related.trans
          (R.2 h'' _ _ (Related.trans (posL_related P I lv hI hA hB hW D _ i x h'' b)
            (Related.trans ((elT_related_iff P hB _ _).mp rb)
              (Related.symm (posL_related P I lv hI hA hB hW D₁ h' i₁ x₁ h'' b₁)))))
          (Related.symm (elT_childrenLow P I lv hI hA hB hW D₁ h' i₁ x₁ h'' b₁))))⟩

end LowInv

/-! ## The two paths -/

section Both

variable {T : FullFormers.{u + 1, u + 1} False K₁ n} (P : PropSieve T.C) (I : WInv T.C T.w)
  {p : (BasePreorder.lift K₁).P} {ℓI ℓA ℓB ℓW : Nat}

local notation "ℂ" => core T.C n

/-- **The shape of a tree of the step**, by the kind of the level of the W-type. -/
noncomputable def shapeOf (d : Lvl n ℓW) (lv : WLevel ℓI ℓA ℓB ℓW) (D : WSig ℂ p ℓI ℓA ℓB) {q : (𝕃).P}
    (h : (𝕃).le q p) (i : ((ℂ).S q).El ((ℂ).resU h D.I)) (x : ((ℂ).S q).El ((wOf P d lv D).fam h i)) :
    ((ℂ).S q).El (D.A.fam h i) :=
  match d, x with
  | .direct hd, x => shapeHi hd lv D h i x
  | .low _ h₂, x =>
    shapeLow P I lv (Nat.le_trans lv.1 h₂) (Nat.le_trans lv.2.1 h₂) (Nat.le_trans lv.2.2.1 h₂) h₂ D h i x

/-- **The subtrees of a tree of the step**, by the kind of the level of the W-type. -/
noncomputable def childrenOf (d : Lvl n ℓW) (lv : WLevel ℓI ℓA ℓB ℓW) (D : WSig ℂ p ℓI ℓA ℓB) {q : (𝕃).P}
    (h : (𝕃).le q p) (i : ((ℂ).S q).El ((ℂ).resU h D.I)) (x : ((ℂ).S q).El ((wOf P d lv D).fam h i)) :
    WChildren ℂ D (wOf P d lv D) h i (shapeOf P I d lv D h i x) :=
  match d, x with
  | .direct hd, x => childrenHi hd lv D h i x
  | .low _ h₂, x =>
    childrenLow P I lv (Nat.le_trans lv.1 h₂) (Nat.le_trans lv.2.1 h₂) (Nat.le_trans lv.2.2.1 h₂) h₂ D h i x

theorem spec_of (d : Lvl n ℓW) (lv : WLevel ℓI ℓA ℓB ℓW) (D : WSig ℂ p ℓI ℓA ℓB) {q : (𝕃).P}
    (h : (𝕃).le q p) (i : ((ℂ).S q).El ((ℂ).resU h D.I)) (x : ((ℂ).S q).El ((wOf P d lv D).fam h i)) :
    ((ℂ).S q).Eqv _ x (supOf P d lv D h i (shapeOf P I d lv D h i x) (childrenOf P I d lv D h i x)) := by
  cases d with
  | direct hd => exact (presheafWInv.{u + 1} K₁).spec lv (sigFst D) h i x
  | low h₁ h₂ => exact specLow P I lv _ _ _ h₂ D h i x

theorem shape_sup_of (d : Lvl n ℓW) (lv : WLevel ℓI ℓA ℓB ℓW) (D : WSig ℂ p ℓI ℓA ℓB) {q : (𝕃).P}
    (h : (𝕃).le q p) (i : ((ℂ).S q).El ((ℂ).resU h D.I)) (a : ((ℂ).S q).El (D.A.fam h i))
    (c : WChildren ℂ D (wOf P d lv D) h i a) :
    ((ℂ).S q).Eqv _ (shapeOf P I d lv D h i (supOf P d lv D h i a c)) a := by
  cases d with
  | direct hd => exact (presheafWInv.{u + 1} K₁).shape_sup lv (sigFst D) h i a (childFst hd c)
  | low h₁ h₂ => exact shape_supLow P I lv _ _ _ h₂ D h i a c

theorem children_sup_of (d : Lvl n ℓW) (lv : WLevel ℓI ℓA ℓB ℓW) (D : WSig ℂ p ℓI ℓA ℓB) {q : (𝕃).P}
    (h : (𝕃).le q p) (i : ((ℂ).S q).El ((ℂ).resU h D.I)) (a : ((ℂ).S q).El (D.A.fam h i))
    (c : WChildren ℂ D (wOf P d lv D) h i a) {s : (𝕃).P} (h' : (𝕃).le s q)
    (b : ((ℂ).S s).El (D.B ((𝕃).trans h' h) (resR ℂ h h' i)
      (D.resA h h' i (shapeOf P I d lv D h i (supOf P d lv D h i a c)))))
    (b' : ((ℂ).S s).El (D.B ((𝕃).trans h' h) (resR ℂ h h' i) (D.resA h h' i a)))
    (rb : Related ((ℂ).S s) b b') :
    Related ((ℂ).S s) ((childrenOf P I d lv D h i (supOf P d lv D h i a c)).f h' b) (c.f h' b') := by
  cases d with
  | direct hd =>
    exact (presheafWInv.{u + 1} K₁).children_sup lv (sigFst D) h i a (childFst hd c) h' b b' rb
  | low h₁ h₂ => exact children_supLow P I lv _ _ _ h₂ D h i a c h' b b' rb

theorem res_of (d : Lvl n ℓW) (lv : WLevel ℓI ℓA ℓB ℓW) (D : WSig ℂ p ℓI ℓA ℓB) {q s : (𝕃).P}
    (h : (𝕃).le q p) (h' : (𝕃).le s q) (i : ((ℂ).S q).El ((ℂ).resU h D.I))
    (x : ((ℂ).S q).El ((wOf P d lv D).fam h i)) (i' : ((ℂ).S s).El ((ℂ).resU ((𝕃).trans h' h) D.I))
    (x' : ((ℂ).S s).El ((wOf P d lv D).fam ((𝕃).trans h' h) i'))
    (ri : Related ((ℂ).S s) ((ℂ).resEl h' i) i') (rx : Related ((ℂ).S s) ((ℂ).resEl h' x) x') :
    Related ((ℂ).S s) ((ℂ).resEl h' (shapeOf P I d lv D h i x)) (shapeOf P I d lv D ((𝕃).trans h' h) i' x') ∧
    ∀ {t : (𝕃).P} (h'' : (𝕃).le t s)
      (b : ((ℂ).S t).El (D.B ((𝕃).trans ((𝕃).trans h'' h') h) (resR ℂ h ((𝕃).trans h'' h') i)
        (D.resA h ((𝕃).trans h'' h') i (shapeOf P I d lv D h i x))))
      (b' : ((ℂ).S t).El (D.B ((𝕃).trans h'' ((𝕃).trans h' h)) (resR ℂ ((𝕃).trans h' h) h'' i')
        (D.resA ((𝕃).trans h' h) h'' i' (shapeOf P I d lv D ((𝕃).trans h' h) i' x')))),
      Related ((ℂ).S t) b b' →
      Related ((ℂ).S t) ((childrenOf P I d lv D h i x).f ((𝕃).trans h'' h') b)
        ((childrenOf P I d lv D ((𝕃).trans h' h) i' x').f h'' b') := by
  cases d with
  | direct hd => exact (presheafWInv.{u + 1} K₁).res lv (sigFst D) h h' i x i' x' ri rx
  | low h₁ h₂ => exact resLow P I lv _ _ _ h₂ D h h' i x i' x' ri rx

theorem along_of {q : (𝕃).P} (h : (𝕃).le q p) (d : Lvl n ℓW) (lv : WLevel ℓI ℓA ℓB ℓW)
    {D : WSig ℂ p ℓI ℓA ℓB} {D₁ : WSig ℂ q ℓI ℓA ℓB} (hD : WSig.Along h D D₁)
    {s : (𝕃).P} (h' : (𝕃).le s q) (i : ((ℂ).S s).El ((ℂ).resU ((𝕃).trans h' h) D.I))
    (x : ((ℂ).S s).El ((wOf P d lv D).fam ((𝕃).trans h' h) i))
    (i₁ : ((ℂ).S s).El ((ℂ).resU h' D₁.I)) (x₁ : ((ℂ).S s).El ((wOf P d lv D₁).fam h' i₁))
    (ri : Related ((ℂ).S s) i i₁) (rx : Related ((ℂ).S s) x x₁) :
    Related ((ℂ).S s) (shapeOf P I d lv D ((𝕃).trans h' h) i x) (shapeOf P I d lv D₁ h' i₁ x₁) ∧
    ∀ {t : (𝕃).P} (h'' : (𝕃).le t s)
      (b : ((ℂ).S t).El (D.B ((𝕃).trans h'' ((𝕃).trans h' h)) (resR ℂ ((𝕃).trans h' h) h'' i)
        (D.resA ((𝕃).trans h' h) h'' i (shapeOf P I d lv D ((𝕃).trans h' h) i x))))
      (b₁ : ((ℂ).S t).El (D₁.B ((𝕃).trans h'' h') (resR ℂ h' h'' i₁)
        (D₁.resA h' h'' i₁ (shapeOf P I d lv D₁ h' i₁ x₁)))),
      Related ((ℂ).S t) b b₁ →
      Related ((ℂ).S t) ((childrenOf P I d lv D ((𝕃).trans h' h) i x).f h'' b)
        ((childrenOf P I d lv D₁ h' i₁ x₁).f h'' b₁) := by
  cases d with
  | direct hd => exact (presheafWInv.{u + 1} K₁).along h lv (sigFst_along h hD) h' i x i₁ x₁ ri rx
  | low h₁ h₂ => exact alongLow P I lv _ _ _ h₂ D h hD h' i x i₁ x₁ ri rx

/-! ## Every tree is well-founded -/

/-- **A tree of the step is well-founded**, for a kind of the level of the W-type. -/
inductive AccOf (P : PropSieve T.C) (I : WInv T.C T.w) {p : (BasePreorder.lift K₁).P} {ℓI ℓA ℓB ℓW : Nat}
    (d : Lvl n ℓW) (lv : WLevel ℓI ℓA ℓB ℓW) (D : WSig (core T.C n) p ℓI ℓA ℓB) :
    ∀ {q : (BasePreorder.lift K₁).P} (h : (BasePreorder.lift K₁).le q p)
      (i : ((core T.C n).S q).El ((core T.C n).resU h D.I)),
      ((core T.C n).S q).El ((wOf P d lv D).fam h i) → Prop where
  | intro {q : (BasePreorder.lift K₁).P} (h : (BasePreorder.lift K₁).le q p)
      (i : ((core T.C n).S q).El ((core T.C n).resU h D.I))
      (x : ((core T.C n).S q).El ((wOf P d lv D).fam h i)) :
      (∀ {s : (BasePreorder.lift K₁).P} (h' : (BasePreorder.lift K₁).le s q)
        (b : ((core T.C n).S s).El (D.B ((BasePreorder.lift K₁).trans h' h) (resR (core T.C n) h h' i)
          (D.resA h h' i (shapeOf P I d lv D h i x)))),
        AccOf P I d lv D ((BasePreorder.lift K₁).trans h' h)
          (D.src ((BasePreorder.lift K₁).trans h' h) (resR (core T.C n) h h' i)
            (D.resA h h' i (shapeOf P I d lv D h i x)) b)
          ((childrenOf P I d lv D h i x).f h' b)) → AccOf P I d lv D h i x

/-- At a level formed directly, a well-founded tree of the presheaf model is well-founded. -/
theorem accHi (hd : ℓW = 0 ∨ n < ℓW) (lv : WLevel ℓI ℓA ℓB ℓW) (D : WSig ℂ p ℓI ℓA ℓB) {q : (𝕃).P}
    {h : (𝕃).le q p} {i : ((presheafFull.{u + 1} K₁).C.S q).El ((presheafFull.{u + 1} K₁).C.resU h (sigFst D).I)}
    {x : ((presheafFull.{u + 1} K₁).C.S q).El
      (((presheafFull.{u + 1} K₁).w.toWFormer.w lv (sigFst D)).fam h i)}
    (H : WAcc (presheafFull.{u + 1} K₁).C (presheafWInv.{u + 1} K₁).toWInvData lv (sigFst D) h i x) :
    AccOf P I (.direct hd) lv D h i x := by
  induction H with
  | intro h i x _ ih => exact AccOf.intro (P := P) (I := I) (d := .direct hd) (lv := lv) (D := D) h i x (fun {_} h' b => ih h' b)

/-- At a level from `1` to `n`, a tree whose tree of `T` is related to a well-founded tree is well-founded. -/
theorem accLow (lv : WLevel ℓI ℓA ℓB ℓW) (hI : ℓI ≤ n) (hA : ℓA ≤ n) (hB : ℓB ≤ n) (h₁ : 1 ≤ ℓW) (hW : ℓW ≤ n)
    (D : WSig ℂ p ℓI ℓA ℓB) {q : K₁.P} {h : K₁.le q p.down}
    {iT : (T.C.S q).El (T.C.resU h (sigT P hI hA hB D).I)}
    {xT : (T.C.S q).El ((T.w.w lv (sigT P hI hA hB D)).fam h iT)}
    (H : WAcc T.C I.toWInvData lv (sigT P hI hA hB D) h iT xT) :
    ∀ (i : ((ℂ).S ⟨q⟩).El ((ℂ).resU (q := ⟨q⟩) h D.I))
      (x : ((ℂ).S ⟨q⟩).El ((wLow P lv hI hA hB hW D).fam (q := ⟨q⟩) h i)),
      Related (T.C.S q) (elRes P D.I hI (q := ⟨q⟩) h i) iT →
      Related (T.C.S q) (toElT P (p := ⟨q⟩) hW x) xT → AccOf P I (.low h₁ hW) lv D (q := ⟨q⟩) h i x := by
  induction H with
  | intro h iT xT _ IH =>
    intro i x ri rx
    refine AccOf.intro (P := P) (I := I) (d := .low h₁ hW) (lv := lv) (D := D) (q := ⟨_⟩) h i x
      (fun {s} h' b => ?_)
    have R := inv_congr I lv (sigT P hI hA hB D) h _ _ iT xT ri rx
    have ra := Related.trans (elT_shapeLow P I lv hI hA hB hW D (q := ⟨_⟩) h i x) R.1
    exact IH (s := s.down) h' (posT P hI hA hB D (q := ⟨_⟩) h i _ iT _ ri ra h' b) _ _
      (Related.symm (src_posT P hI hA hB D (q := ⟨_⟩) h i _ iT _ ri ra h' b))
      (Related.trans (toElT_related P hW _)
        (Related.trans (elT_childrenLow P I lv hI hA hB hW D (q := ⟨_⟩) h i x h' b)
          (R.2 h' _ _ (Related.trans (posL_related P I lv hI hA hB hW D (q := ⟨_⟩) h i x h' b)
            (Related.symm (posT_related P hI hA hB D (q := ⟨_⟩) h i _ iT _ ri ra h' b))))))

theorem acc_of (d : Lvl n ℓW) (lv : WLevel ℓI ℓA ℓB ℓW) (D : WSig ℂ p ℓI ℓA ℓB) {q : (𝕃).P}
    (h : (𝕃).le q p) (i : ((ℂ).S q).El ((ℂ).resU h D.I)) (x : ((ℂ).S q).El ((wOf P d lv D).fam h i)) :
    AccOf P I d lv D h i x := by
  cases d with
  | direct hd => exact accHi P I hd lv D ((presheafWInv.{u + 1} K₁).wf lv (sigFst D) h i x)
  | low h₁ h₂ =>
    exact accLow P I lv _ _ _ h₁ h₂ D (I.wf lv _ h _ (toElT P h₂ x)) i x (Related.refl _) (Related.refl _)

end Both

/-- **The shape and the subtrees of the trees of the step.** -/
noncomputable def towerWInvData {K₁ : BasePreorder.{u + 1}} {n : Nat} (T : FullFormers.{u + 1, u + 1} False K₁ n)
    (P : PropSieve T.C) (I : WInv T.C T.w) : WInvData (Tower.core T.C n) (towerW T P) where
  shape := fun {_ _ _ _ ℓW} lv D {_} h i x => shapeOf P I (lvl n ℓW) lv D h i x
  children := fun {_ _ _ _ ℓW} lv D {_} h i x => childrenOf P I (lvl n ℓW) lv D h i x

/-- At the kind of the level, the well-founded trees are those of `WAcc`. -/
theorem wAcc_of {T : FullFormers.{u + 1, u + 1} False K₁ n} (P : PropSieve T.C) (I : WInv T.C T.w)
    {p : (BasePreorder.lift K₁).P} {ℓI ℓA ℓB ℓW : Nat} (lv : WLevel ℓI ℓA ℓB ℓW)
    (D : WSig (core T.C n) p ℓI ℓA ℓB) {q : (BasePreorder.lift K₁).P} {h : (BasePreorder.lift K₁).le q p}
    {i : ((core T.C n).S q).El ((core T.C n).resU h D.I)}
    {x : ((core T.C n).S q).El ((wOf P (lvl n ℓW) lv D).fam h i)} (H : AccOf P I (lvl n ℓW) lv D h i x) :
    WAcc (core T.C n) (towerWInvData T P I) lv D h i x := by
  induction H with
  | intro h i x _ ih =>
    exact WAcc.intro (F := towerW T P) (I := towerWInvData T P I) (lv := lv) (D := D) h i x
      (fun {_} h' b => ih h' b)

/-- **The inversion of the trees of the step.** -/
noncomputable def towerWInv {K₁ : BasePreorder.{u + 1}} {n : Nat} (T : FullFormers.{u + 1, u + 1} False K₁ n)
    (P : PropSieve T.C) (I : WInv T.C T.w) : WInv (Tower.core T.C n) (towerW T P) where
  toWInvData := towerWInvData T P I
  spec := fun {_ _ _ _ ℓW} lv D {_} h i x => spec_of P I (lvl n ℓW) lv D h i x
  shape_sup := fun {_ _ _ _ ℓW} lv D {_} h i a c => shape_sup_of P I (lvl n ℓW) lv D h i a c
  children_sup := fun {_ _ _ _ ℓW} lv D {_} h i a c {_} h' b b' rb =>
    children_sup_of P I (lvl n ℓW) lv D h i a c h' b b' rb
  res := fun {_ _ _ _ ℓW} lv D {_ _} h h' i x i' x' ri rx => res_of P I (lvl n ℓW) lv D h h' i x i' x' ri rx
  along := fun {_ _} h {_ _ _ ℓW} lv {_ _} hD {_} h' i x i₁ x₁ ri rx =>
    along_of P I h (lvl n ℓW) lv hD h' i x i₁ x₁ ri rx
  wf := fun {_ _ _ _ ℓW} lv D {_} h i x => wAcc_of P I lv D (acc_of P I (lvl n ℓW) lv D h i x)

end Tower

end SheafModel
