/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Sheaf.Glue.WRec

/-!
# The universe of sheaves with gluing: the indexed W-type

Let `w D a b E` be a W-type of the universe (`Sheaf/Glue/Cast.lean`) and `ι` a code of indices at the same stage.
An indexing of the W-type gives an output index to every shape and an input index to every position. The indexed
W-type at an index `j` is the sum of the W-type with the proofs that a tree is well-indexed at `j`: the reduction of
the indexed W-types to the W-types.

* `Cd.WIdx`: an indexing, the two maps of indices on the raw shapes and positions of the domains; they respect the
  relations of the codes, between any two stages.
* `Cd.WIat`: a tree is well-indexed at an index below a stage, by recursion on the tree. Every clause holds on a
  cover, as the clauses of the relation of trees do; so the predicate is stable under restriction (`Cd.WIat_mono`)
  and has local character (`Cd.WIat_loc`) for all raw trees.
* `Cd.WIat_resp`: well-indexedness respects the relation of trees and the relation of indices.
* `Cd.WIS`: a section of trees is well-indexed at an index. On the elements of the W-type it respects the relations
  (`Cd.WIS_resp`), has local character (`Cd.WIS_loc`) and is decided by the tree at the stage (`Cd.WIS_of_top`).
* `Cd.iwc`: the code of the indexed W-type at an index of the stage of the codes; it is a code of the universe
  (`Cd.iwc_ok`) and respects the relation of indices (`Cd.iwc_congr`). `Cd.ipair`, `Cd.el_ipair`, `Cd.el_iwc`: its
  elements are, up to its relation, the pairs at the well-indexed elements of the W-type.
* `Cd.isup`, `Cd.isup_el`, `Cd.isup_rel`: the node, at every index related to the output index of the shape.
  `Cd.iw_locally_sup`: the inversion, every element is, on a cover, related to a node.
* `Cd.iw_ind`, `Cd.iwc_ind`: the induction principle for the predicates on the well-indexed elements and their
  indices.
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
  {LI : ∀ q, K.le q p → Type (max v u)}

/-! ## Indexings and well-indexed trees -/

/-- An indexing of the W-type `w D a b E` by the code `ι`: an output index for every shape of the domain and an
input index for every position of the domain. The indices are elements of `ι`. Related shapes have related output
indices and related positions of related shapes have related input indices, at every stage below the stages of both
and after restriction; in particular both maps commute with restriction up to the relation of `ι`. -/
structure WIdx (ι : Cd Bs p LI) (a : Cd Bs p L)
    (b : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h) (d : D q h x), Cd Bs q (M q h x d))
    (E : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h) (d : D q h x) s (k : K.le s q),
      Sec.{v, u} (M q h x d) s k → Prop) where
  /-- The output index of a shape. -/
  out : ∀ s (hs : K.le s p) (x : Sec.{v, u} L s hs), D s hs x → Sec.{v, u} LI s hs
  /-- The input index of a position. -/
  inp : ∀ s (hs : K.le s p) (x : Sec.{v, u} L s hs) (d : D s hs x) u (ku : K.le u s)
    (y : Sec.{v, u} (M s hs x d) u ku), E s hs x d u ku y → Sec.{v, u} LI u (K.trans ku hs)
  /-- The output index is an element of the code of indices. -/
  out_el : ∀ s hs x d, el ι s hs (out s hs x d)
  /-- The input index is an element of the code of indices. -/
  inp_el : ∀ s hs x d u ku y e, el ι u (K.trans ku hs) (inp s hs x d u ku y e)
  /-- Related shapes have related output indices. -/
  out_rel : ∀ s hs x d s' hs' x' d' t (kt : K.le t s) (kt' : K.le t s'),
    rel a a t (K.trans kt hs) (K.trans kt' hs') (rs x kt) (rs x' kt') →
    rel ι ι t (K.trans kt hs) (K.trans kt' hs') (rs (out s hs x d) kt) (rs (out s' hs' x' d') kt')
  /-- Related positions of related shapes have related input indices. -/
  inp_rel : ∀ s hs x d s' hs' x' d' u (ku : K.le u s) y e u' (ku' : K.le u' s') y' e' w (kw : K.le w u)
      (kw' : K.le w u'),
    rel a a w (K.trans (K.trans kw ku) hs) (K.trans (K.trans kw' ku') hs') (rs x (K.trans kw ku))
      (rs x' (K.trans kw' ku')) →
    rel (b s hs x d) (b s' hs' x' d') w (K.trans kw ku) (K.trans kw' ku') (rs y kw) (rs y' kw') →
    rel ι ι w (K.trans kw (K.trans ku hs)) (K.trans kw' (K.trans ku' hs')) (rs (inp s hs x d u ku y e) kw)
      (rs (inp s' hs' x' d' u' ku' y' e') kw')

variable {ι : Cd Bs p LI} {a : Cd Bs p L}
  {b : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h) (d : D q h x), Cd Bs q (M q h x d)} (X : WIdx ι a b E)

/-- The tree `τ` at the stage `s` is well-indexed at the index `j` below the stage `t`. At a node: on a cover of
`t`, the output index of the shape is related to `j` and the subtree at every position is well-indexed at the input
index of the position, below the stage of the position. At a gluing: on a cover of `t`, the members are
well-indexed at `j`. -/
def WIat : {s : K.P} → {hs : K.le s p} → Tr L D M E s hs → (t : K.P) → (kt : K.le t s) →
    Sec.{v, u} LI t (K.trans kt hs) → Prop
  | s, hs, .sup x d f, t, kt, j => Loc t (fun u ku =>
      rel ι ι u (K.trans ku (K.trans kt hs)) (K.trans ku (K.trans kt hs)) (rs (X.out s hs x d) (K.trans ku kt))
        (rs j ku) ∧
      ∀ (y : Sec.{v, u} (M s hs x d) u (K.trans ku kt)) (e : E s hs x d u _ y),
        WIat (f u _ y e) u (K.refl u) (X.inp s hs x d u _ y e))
  | _, _, .gn C c, t, kt, j => Loc t (fun u ku => ∀ m : C.C u (K.trans ku kt),
      WIat (c u _ m) u (K.refl u) (rs j ku))

/-- Well-indexedness is stable under restriction. -/
theorem WIat_mono {s : K.P} {hs : K.le s p} (τ : Tr L D M E s hs) (t : K.P) (kt : K.le t s)
    (j : Sec.{v, u} LI t (K.trans kt hs)) (H : WIat X τ t kt j) (u : K.P) (ku : K.le u t) :
    WIat X τ u (K.trans ku kt) (rs j ku) := by
  cases τ with
  | sup x d f => exact Loc.res H u ku
  | gn C c => exact Loc.res H u ku

/-- Well-indexedness has local character. -/
theorem WIat_loc {s : K.P} {hs : K.le s p} (τ : Tr L D M E s hs) (t : K.P) (kt : K.le t s)
    (j : Sec.{v, u} LI t (K.trans kt hs))
    (H : Loc t (fun u ku => WIat X τ u (K.trans ku kt) (rs j ku))) : WIat X τ t kt j := by
  cases τ with
  | sup x d f => exact Loc.join H
  | gn C c => exact Loc.join H

/-- Well-indexedness respects the relations: for two trees that are related at a stage `t` and two indices that are
related at `t`, the first tree is well-indexed at the first index below `t` only if the second tree is
well-indexed at the second index below `t`. -/
theorem WIat_resp (oι : Ok ι) (o : Ok (.w D a b E)) :
    ∀ {s : K.P} {hs : K.le s p} (τ : Tr L D M E s hs) {s' : K.P} {hs' : K.le s' p} (τ' : Tr L D M E s' hs')
      (t : K.P) (kt : K.le t s) (kt' : K.le t s') (j : Sec.{v, u} LI t (K.trans kt hs))
      (j' : Sec.{v, u} LI t (K.trans kt' hs')),
      NR (WA a a) (WB b b) τ τ' t kt kt' → rel ι ι t (K.trans kt hs) (K.trans kt' hs') j j' →
      WIat X τ t kt j → WIat X τ' t kt' j' := by
  intro s hs τ
  induction τ with
  | @sup s hs x d f ih =>
    intro s' hs' τ'
    induction τ' with
    | @sup s' hs' x' d' f' _ =>
      intro t kt kt' j j' n r H
      refine Loc.mono (fun u ku ⟨G, Hu⟩ => ⟨?_, fun y' e' => ?_⟩) (Loc.and (Loc.her n) (Loc.her H))
      · exact rel_trans ι ι ι (ok_refl ι oι u _) (ok_refl ι oι u _)
          (rel_symm ι ι (X.out_rel s hs x d s' hs' x' d' u (K.trans ku kt) (K.trans ku kt') (G u (K.refl u)).1))
          (rel_trans ι ι ι (ok_refl ι oι u _) (ok_refl ι oι u _) (Hu u (K.refl u)).1
            (rel_mono ι ι t _ _ j j' r u ku))
      · refine WIat_loc X _ u (K.refl u) _ (Loc.mono (fun w kw ⟨y, hy, ry⟩ => ?_)
          (o.2.2.2.2.2 s' hs' x' d' s hs x d u (K.trans ku kt') (K.trans ku kt)
            (rel_symm a a (G u (K.refl u)).1) y' ((o.2.2.2.2.1 _ _ _ _ _ _ _).1 e')))
        have e : E s hs x d w _ y := (o.2.2.2.2.1 _ _ _ _ _ _ _).2 hy
        exact ih w _ y e (f' u _ y' e') w (K.refl w) kw _ _
          (((G u (K.refl u)).2 w kw).2 y y' e e' (rel_symm _ _ ry))
          (X.inp_rel s hs x d s' hs' x' d' w _ y e u _ y' e' w (K.refl w) kw (G w kw).1 (rel_symm _ _ ry))
          ((Hu w kw).2 y e)
    | @gn s' hs' C' c' ih' =>
      intro t kt kt' j j' n r H
      exact Loc.mono (fun u ku G m' => ih' u _ m' u (K.trans ku kt) (K.refl u) (rs j ku) (rs j' ku) (G m')
        (rel_mono ι ι t _ _ j j' r u ku) (WIat_mono X _ t kt j H u ku)) n
  | @gn s hs C c ih =>
    intro s' hs' τ' t kt kt' j j' n r H
    cases τ' with
    | sup x' d' f' =>
      refine WIat_loc X _ t kt' j' (Loc.mono (fun u ku ⟨⟨G, Hu⟩, ⟨m⟩⟩ => ?_)
        (Loc.and (Loc.and n H) (Loc.cover C kt)))
      exact ih u _ m (.sup x' d' f') u (K.refl u) (K.trans ku kt') (rs j ku) (rs j' ku) (G m)
        (rel_mono ι ι t _ _ j j' r u ku) (Hu m)
    | gn C' c' =>
      refine Loc.mono (fun u ku ⟨G, Hu⟩ m' => ?_) (Loc.and n (Loc.her H))
      refine WIat_loc X _ u (K.refl u) (rs j' ku) (Loc.mono (fun w kw ⟨m⟩ => ?_) (Loc.cover C (K.trans ku kt)))
      exact ih w _ m (c' u _ m') w (K.refl w) kw (rs j (K.trans kw ku)) (rs (rs j' ku) kw) ((G w kw).2 m m')
        (rel_mono ι ι t _ _ j j' r w (K.trans kw ku)) (Hu w kw m)

/-- A tree is well-indexed only at an index that is related to itself. -/
theorem WIat_idx (oι : Ok ι) : ∀ {s : K.P} {hs : K.le s p} (τ : Tr L D M E s hs) (t : K.P) (kt : K.le t s)
    (j : Sec.{v, u} LI t (K.trans kt hs)), WIat X τ t kt j → rel ι ι t (K.trans kt hs) (K.trans kt hs) j j := by
  intro s hs τ
  induction τ with
  | @sup s hs x d f _ =>
    intro t kt j H
    exact rel_loc ι ι t _ _ j j (Loc.mono (fun u ku G =>
      rel_trans ι ι ι (ok_refl ι oι u _) (ok_refl ι oι u _) (rel_symm ι ι G.1) G.1) H)
  | @gn s hs C c ih =>
    intro t kt j H
    exact rel_loc ι ι t _ _ j j (Loc.mono (fun u ku ⟨G, ⟨m⟩⟩ => ih u _ m u (K.refl u) (rs j ku) (G m))
      (Loc.and H (Loc.cover C kt)))

/-! ## Well-indexed sections -/

section Sections

variable {q : K.P} {h : K.le q p}

/-- The section of trees `z` is well-indexed at the index `j`: the tree at every stage is well-indexed at the
restriction of `j`, below its stage. -/
def WIS (z : Sec.{v, u} (Tr L D M E) q h) (j : Sec.{v, u} LI q h) : Prop :=
  ∀ s (k : K.le s q), WIat X (z s k) s (K.refl s) (rs j k)

variable {X}

/-- Well-indexed sections restrict. -/
theorem WIS_mono {z : Sec.{v, u} (Tr L D M E) q h} {j : Sec.{v, u} LI q h} (H : WIS X z j) (s : K.P)
    (k : K.le s q) : WIS X (rs z k) (rs j k) :=
  fun t kt => H t (K.trans kt k)

/-- A section of trees is well-indexed only at an index that is related to itself. -/
theorem WIS_idx (oι : Ok ι) {z : Sec.{v, u} (Tr L D M E) q h} {j : Sec.{v, u} LI q h} (H : WIS X z j) :
    rel ι ι q h h j j :=
  WIat_idx X oι (z q (K.refl q)) q (K.refl q) j (H q (K.refl q))

variable (oι : Ok ι) (o : Ok (.w D a b E))

include oι o

/-- Well-indexedness respects the relation of the W-type and the relation of indices. -/
theorem WIS_resp {z z' : Sec.{v, u} (Tr L D M E) q h} (hz : el (.w D a b E) q h z)
    (hz' : el (.w D a b E) q h z') (r : rel (.w D a b E) (.w D a b E) q h h z z') {j j' : Sec.{v, u} LI q h}
    (rj : rel ι ι q h h j j') (H : WIS X z j) : WIS X z' j' :=
  fun s k => WIat_resp X oι o (z s k) (z' s k) s (K.refl s) (K.refl s) _ _
    (NR_of_SR (w_per o q) hz hz' (K.refl q) (K.refl q) (K.refl q) r s k s k s (K.refl s) (K.refl s) k)
    (rel_mono ι ι q h h j j' rj s k) (H s k)

/-- An element of the W-type whose tree at its stage is well-indexed is well-indexed. -/
theorem WIS_of_top {z : Sec.{v, u} (Tr L D M E) q h} (hz : el (.w D a b E) q h z) {j : Sec.{v, u} LI q h}
    (H : WIat X (z q (K.refl q)) q (K.refl q) j) : WIS X z j :=
  have hz' : elS (WA a a) (WB b b) q h z := hz
  fun s k => WIat_resp X oι o (z q (K.refl q)) (z s k) s k (K.refl s) (rs j k) (rs j k)
    ((hz' q (K.refl q)).2 s k) (rel_mono ι ι q h h j j (WIat_idx X oι _ q (K.refl q) j H) s k)
    (WIat_mono X _ q (K.refl q) j H s k)

/-- The tree at its stage of an element of the W-type is well-indexed, when the trees at the stages of a cover
are. -/
theorem WIat_of_cover {z : Sec.{v, u} (Tr L D M E) q h} (hz : el (.w D a b E) q h z) {j : Sec.{v, u} LI q h}
    (H : Loc q (fun s k => WIat X (z s k) s (K.refl s) (rs j k))) : WIat X (z q (K.refl q)) q (K.refl q) j :=
  have hz' : elS (WA a a) (WB b b) q h z := hz
  WIat_loc X _ q (K.refl q) j (Loc.mono (fun s k Hs =>
    WIat_resp X oι o (z s k) (z q (K.refl q)) s (K.refl s) k (rs j k) (rs j k)
      ((w_per o s).symm _ _ s _ _ (K.refl s) ((hz' q (K.refl q)).2 s k))
      (WIat_idx X oι _ s (K.refl s) (rs j k) Hs) Hs) H)

/-- Well-indexedness of the elements of the W-type has local character. -/
theorem WIS_loc {z : Sec.{v, u} (Tr L D M E) q h} (hz : el (.w D a b E) q h z) {j : Sec.{v, u} LI q h}
    (H : Loc q (fun _ k => WIS X (rs z k) (rs j k))) : WIS X z j :=
  WIS_of_top oι o hz (WIat_of_cover oι o hz (Loc.mono (fun s _ Hs => Hs s (K.refl s)) H))

end Sections

/-! ## The code of the indexed W-type -/

section Code

variable (E a b) in
/-- The local values of the indexed W-type: a section of trees, a proof that it is an element of the W-type and
a trivial section. -/
abbrev IWL : ∀ q, K.le q p → Type (max v u) :=
  fun q h => (z : Sec.{v, u} (fun q h => Tr L D M E q h) q h) × (_ : PLift (el (.w D a b E) q h z)) ×
    Sec.{v, u} (fun _ _ => PUnit.{max v u + 1}) q (K.refl q)

/-- The indexed W-type at the index `j`: the sum, over the elements of the W-type, of the proofs that the element
is well-indexed at `j`. -/
def iwc (j : Sec.{v, u} LI p (K.refl p)) : Cd Bs p (IWL E a b) :=
  .sigma (fun q h z => el (.w D a b E) q h z) (.w D a b E)
    (fun _ h z _ => .prf (fun _ k => WIS X (rs z k) (rs j (K.trans k h))))

variable {X} (oι : Ok ι) (o : Ok (.w D a b E))

include oι o in
/-- The indexed W-type is a code of the universe, at every raw index. -/
theorem iwc_ok (j : Sec.{v, u} LI p (K.refl p)) : Ok (iwc X j) :=
  ⟨o, fun _ _ _ => Iff.rfl,
    fun _ _ _ d => ⟨fun q' h' H => WIS_loc oι o (el_mono (.w D a b E) d q' h') H,
      fun _ _ H s k => WIS_mono H s k⟩,
    fun _ _ _ d t kt _ d' r => Loc.unit fun u ku =>
      ⟨fun H => WIS_resp oι o (el_mono (.w D a b E) d u (K.trans ku kt)) (el_mono (.w D a b E) d' u ku)
          (rel_mono _ _ t _ _ _ _ r u ku) (WIS_idx oι H) H,
        fun H => WIS_resp oι o (el_mono (.w D a b E) d' u ku) (el_mono (.w D a b E) d u (K.trans ku kt))
          (rel_symm _ _ (rel_mono _ _ t _ _ _ _ r u ku)) (WIS_idx oι H) H⟩⟩

variable {q : K.P} {h : K.le q p}

include oι o in
/-- The indexed W-types at two indices that are related at a stage are equal at that stage. -/
theorem iwc_congr (S : Base.Amalg Bs) {j j' : Sec.{v, u} LI p (K.refl p)}
    (r : rel ι ι q h h (rs j h) (rs j' h)) : eq (iwc X j) (iwc X j') q h h :=
  sigma_congr S (iwc_ok oι o j) (iwc_ok oι o j') (ok_refl _ o q h) (fun s k _ _ d d' rx => Loc.unit fun u ku =>
    ⟨fun H => WIS_resp oι o (el_mono (.w D a b E) d u ku) (el_mono (.w D a b E) d' u ku)
        (rel_mono _ _ s _ _ _ _ rx u ku) (rel_mono ι ι q h h _ _ r u (K.trans ku k)) H,
      fun H => WIS_resp oι o (el_mono (.w D a b E) d' u ku) (el_mono (.w D a b E) d u ku)
        (rel_symm _ _ (rel_mono _ _ s _ _ _ _ rx u ku))
        (rel_symm ι ι (rel_mono ι ι q h h _ _ r u (K.trans ku k))) H⟩)

/-- The element of the indexed W-type at an element of the W-type: the pair with the trivial proof. -/
def ipair (z : Sec.{v, u} (Tr L D M E) q h) (hz : el (.w D a b E) q h z) : Sec.{v, u} (IWL E a b) q h :=
  fun s k => ⟨rs z k, ⟨el_mono (.w D a b E) hz s k⟩, fun _ _ => PUnit.unit⟩

/-- The pair at an element of the W-type is an element of the indexed W-type at `j` exactly when the element is
well-indexed at `j`. -/
theorem el_ipair (j : Sec.{v, u} LI p (K.refl p)) (z : Sec.{v, u} (Tr L D M E) q h)
    (hz : el (.w D a b E) q h z) : el (iwc X j) q h (ipair z hz) ↔ WIS X z (rs j h) :=
  ⟨fun H => (H q (K.refl q)).1 q (K.refl q),
    fun H _ k => ⟨fun _ k' t kt => H t (K.trans kt (K.trans k' k)),
      fun t kt => ⟨el_rel (.w D a b E) (el_mono (.w D a b E) hz t (K.trans kt k)),
        Loc.unit fun _ ku => ⟨fun v kv => H v (K.trans kv (K.trans ku (K.trans kt k))),
          fun v kv => H v (K.trans kv (K.trans ku (K.trans kt k)))⟩⟩⟩⟩

include o in
/-- An element of the indexed W-type at `j` is related to the pair at an element of the W-type that is
well-indexed at `j'` and is related to its first component. -/
theorem ipair_rel' {j j' : Sec.{v, u} LI p (K.refl p)} {w : Sec.{v, u} (IWL E a b) q h}
    (hw : el (iwc X j) q h w) {z' : Sec.{v, u} (Tr L D M E) q h} (hz' : el (.w D a b E) q h z')
    (r : rel (.w D a b E) (.w D a b E) q h h (w q (K.refl q)).1 z') (H' : WIS X z' (rs j' h)) :
    rel (iwc X j) (iwc X j') q h h w (ipair z' hz') :=
  have tr : ∀ {t : K.P} {k : K.le t p} {y₁ y₂ y₃ : Sec.{v, u} (Tr L D M E) t k},
      rel (.w D a b E) (.w D a b E) t k k y₁ y₂ → rel (.w D a b E) (.w D a b E) t k k y₂ y₃ →
      rel (.w D a b E) (.w D a b E) t k k y₁ y₃ :=
    fun {t k _ _ _} r₁ r₂ => rel_trans _ _ _ (ok_refl _ o t k) (ok_refl _ o t k) r₁ r₂
  Loc.unit fun s k t kt =>
    ⟨⟨tr (rel_symm _ _ (rel_mono _ _ s _ _ _ _ ((hw q (K.refl q)).2 s k).1 t kt))
          (rel_mono _ _ q h h _ _ r t (K.trans kt k)),
        Loc.unit fun u ku => ⟨(hw s k).1 u (K.trans ku kt),
          fun v kv => H' v (K.trans kv (K.trans ku (K.trans kt k)))⟩⟩,
      ⟨tr (rel_symm _ _ ((hw q (K.refl q)).2 t (K.trans kt k)).1) (rel_mono _ _ q h h _ _ r t (K.trans kt k)),
        Loc.unit fun u ku => ⟨(hw t (K.trans kt k)).1 u ku,
          fun v kv => H' v (K.trans kv (K.trans ku (K.trans kt k)))⟩⟩⟩

include o in
/-- The pairs at two related elements of the W-type that are well-indexed are related. -/
theorem ipair_rel {j j' : Sec.{v, u} LI p (K.refl p)} {z z' : Sec.{v, u} (Tr L D M E) q h}
    (hz : el (.w D a b E) q h z) (hz' : el (.w D a b E) q h z')
    (r : rel (.w D a b E) (.w D a b E) q h h z z') (H : WIS X z (rs j h)) (H' : WIS X z' (rs j' h)) :
    rel (iwc X j) (iwc X j') q h h (ipair z hz) (ipair z' hz') :=
  ipair_rel' o ((el_ipair j z hz).2 H) hz' r H'

include o in
/-- The elements of the indexed W-type: the first component of an element of the indexed W-type at `j` is an
element of the W-type that is well-indexed at `j`, and the element is related to the pair at its first
component. -/
theorem el_iwc {j : Sec.{v, u} LI p (K.refl p)} {w : Sec.{v, u} (IWL E a b) q h} (hw : el (iwc X j) q h w) :
    WIS X (w q (K.refl q)).1 (rs j h) ∧
      rel (iwc X j) (iwc X j) q h h w (ipair (w q (K.refl q)).1 (w q (K.refl q)).2.1.down) :=
  have H : WIS X (w q (K.refl q)).1 (rs j h) := (hw q (K.refl q)).1 q (K.refl q)
  ⟨H, ipair_rel' o hw _ (el_rel (.w D a b E) (w q (K.refl q)).2.1.down) H⟩

end Code

/-! ## The node and its inversion -/

section Node

variable {X} (oι : Ok ι) (o : Ok (.w D a b E)) {q : K.P} {h : K.le q p}

include oι in
/-- The node on elements is well-indexed at an index that is related to the output index of its shape, when the
sections of subtrees are well-indexed at the input indices of their positions. -/
theorem WIS_wsup (x : Sec.{v, u} L q h) (hx : el a q h x)
    (F : ∀ s (k : K.le s q) u (ku : K.le u s) (y : Sec.{v, u} (M s (K.trans k h) (rs x k) (wdom o hx s k)) u ku),
      E s (K.trans k h) (rs x k) (wdom o hx s k) u ku y → Sec.{v, u} (Tr L D M E) u (K.trans ku (K.trans k h)))
    {j : Sec.{v, u} LI q h} (rj : rel ι ι q h h (X.out q h x (wdom o hx q (K.refl q))) j)
    (HF : ∀ s k u ku y e, WIS X (F s k u ku y e) (X.inp s (K.trans k h) (rs x k) (wdom o hx s k) u ku y e)) :
    WIS X (wsup o x hx F) j :=
  fun s k => Loc.unit fun u ku =>
    ⟨rel_trans ι ι ι (ok_refl ι oι u _) (ok_refl ι oι u _)
        (X.out_rel s _ (rs x k) (wdom o hx s k) q h x (wdom o hx q (K.refl q)) u (K.trans ku (K.refl s))
          (K.trans ku k) (rel_mono a a q h h x x (el_rel a hx) u (K.trans ku k)))
        (rel_mono ι ι q h h _ _ rj u (K.trans ku k)),
      fun y e => HF s k u _ y e u (K.refl u)⟩

include oι in
/-- A well-indexed node on elements: its index is related to the output index of its shape and its sections of
subtrees are well-indexed at the input indices of their positions. -/
theorem WIS_wsup_inv (x : Sec.{v, u} L q h) (hx : el a q h x)
    (F : ∀ s (k : K.le s q) u (ku : K.le u s) (y : Sec.{v, u} (M s (K.trans k h) (rs x k) (wdom o hx s k)) u ku),
      E s (K.trans k h) (rs x k) (wdom o hx s k) u ku y → Sec.{v, u} (Tr L D M E) u (K.trans ku (K.trans k h)))
    (C : WCoh o x hx F) {j : Sec.{v, u} LI q h} (H : WIS X (wsup o x hx F) j) :
    rel ι ι q h h (X.out q h x (wdom o hx q (K.refl q))) j ∧
      ∀ s k u ku y e, WIS X (F s k u ku y e) (X.inp s (K.trans k h) (rs x k) (wdom o hx s k) u ku y e) := by
  refine ⟨rel_loc ι ι q h h _ _ (Loc.mono (fun u ku G => G.1) (H q (K.refl q))), fun s k u ku y e => ?_⟩
  refine WIS_of_top oι o (C.1 s k u ku y e) (WIat_of_cover oι o (C.1 s k u ku y e)
    (Loc.mono (fun v kv G => ?_) (Loc.res (H s k) u ku)))
  have ey := el_mono _ ((o.2.2.2.2.1 _ _ _ _ _ _ _).1 e) v kv
  have e₁ : E s (K.trans k h) (rs x k) (wdom o hx s k) v (K.trans kv ku) (rs y kv) :=
    (o.2.2.2.2.1 _ _ _ _ _ _ _).2 ey
  have ry := el_rel _ ey
  exact WIat_resp X oι o (F s k v _ (rs y kv) e₁ v (K.refl v)) (F s k u ku y e v kv) v (K.refl v) (K.refl v) _ _
    (NR_of_SR (w_per o v) (C.1 s k v _ (rs y kv) e₁) (C.1 s k u ku y e) (K.refl v) kv (K.refl v)
      (C.2 s k v _ (rs y kv) e₁ s k u ku y e v (K.refl v) kv ry) v (K.refl v) v kv v (K.refl v) (K.refl v)
      (K.refl v))
    (X.inp_rel s _ (rs x k) (wdom o hx s k) s _ (rs x k) (wdom o hx s k) v _ (rs y kv) e₁ u ku y e v (K.refl v) kv
      (rel_mono a a q h h x x (el_rel a hx) v (K.trans (K.trans kv ku) k)) ry)
    (G.2 (rs y kv) e₁)

/-- The node of the indexed W-type: the pair at the node on elements with the shape `x` and the sections of
subtrees `F`. -/
def isup (x : Sec.{v, u} L q h) (hx : el a q h x)
    (F : ∀ s (k : K.le s q) u (ku : K.le u s) (y : Sec.{v, u} (M s (K.trans k h) (rs x k) (wdom o hx s k)) u ku),
      E s (K.trans k h) (rs x k) (wdom o hx s k) u ku y → Sec.{v, u} (Tr L D M E) u (K.trans ku (K.trans k h)))
    (C : WCoh o x hx F) : Sec.{v, u} (IWL E a b) q h :=
  ipair (wsup o x hx F) (wsup_el o x hx F C.1 C.2)

include oι in
/-- The node is an element of the indexed W-type at every index that is related to the output index of the shape,
when the sections of subtrees are well-indexed at the input indices of their positions. -/
theorem isup_el (x : Sec.{v, u} L q h) (hx : el a q h x)
    (F : ∀ s (k : K.le s q) u (ku : K.le u s) (y : Sec.{v, u} (M s (K.trans k h) (rs x k) (wdom o hx s k)) u ku),
      E s (K.trans k h) (rs x k) (wdom o hx s k) u ku y → Sec.{v, u} (Tr L D M E) u (K.trans ku (K.trans k h)))
    (C : WCoh o x hx F) {j : Sec.{v, u} LI p (K.refl p)}
    (rj : rel ι ι q h h (X.out q h x (wdom o hx q (K.refl q))) (rs j h))
    (HF : ∀ s k u ku y e, WIS X (F s k u ku y e) (X.inp s (K.trans k h) (rs x k) (wdom o hx s k) u ku y e)) :
    el (iwc X j) q h (isup o x hx F C) :=
  (el_ipair j _ _).2 (WIS_wsup oι o x hx F rj HF)

include oι in
/-- The node respects the relations: two nodes are related, when their shapes are related, their sections of
subtrees are related at related positions and are well-indexed at the input indices, and the indices are related
to the output indices of the shapes. -/
theorem isup_rel (x : Sec.{v, u} L q h) (hx : el a q h x)
    (F : ∀ s (k : K.le s q) u (ku : K.le u s) (y : Sec.{v, u} (M s (K.trans k h) (rs x k) (wdom o hx s k)) u ku),
      E s (K.trans k h) (rs x k) (wdom o hx s k) u ku y → Sec.{v, u} (Tr L D M E) u (K.trans ku (K.trans k h)))
    (C : WCoh o x hx F) (x' : Sec.{v, u} L q h) (hx' : el a q h x')
    (F' : ∀ s (k : K.le s q) u (ku : K.le u s)
      (y : Sec.{v, u} (M s (K.trans k h) (rs x' k) (wdom o hx' s k)) u ku),
      E s (K.trans k h) (rs x' k) (wdom o hx' s k) u ku y → Sec.{v, u} (Tr L D M E) u (K.trans ku (K.trans k h)))
    (C' : WCoh o x' hx' F') (r : rel a a q h h x x')
    (hc : ∀ s (k : K.le s q) u (ku : K.le u s) y e s' (k' : K.le s' q) u' (ku' : K.le u' s') y' e' w
        (kw : K.le w u) (kw' : K.le w u'),
      rel (b s (K.trans k h) (rs x k) (wdom o hx s k)) (b s' (K.trans k' h) (rs x' k') (wdom o hx' s' k')) w
        (K.trans kw ku) (K.trans kw' ku') (rs y kw) (rs y' kw') →
      rel (.w D a b E) (.w D a b E) w (K.trans kw (K.trans ku (K.trans k h)))
        (K.trans kw' (K.trans ku' (K.trans k' h))) (rs (F s k u ku y e) kw) (rs (F' s' k' u' ku' y' e') kw'))
    {j j' : Sec.{v, u} LI p (K.refl p)}
    (rj : rel ι ι q h h (X.out q h x (wdom o hx q (K.refl q))) (rs j h))
    (rj' : rel ι ι q h h (X.out q h x' (wdom o hx' q (K.refl q))) (rs j' h))
    (HF : ∀ s k u ku y e, WIS X (F s k u ku y e) (X.inp s (K.trans k h) (rs x k) (wdom o hx s k) u ku y e))
    (HF' : ∀ s k u ku y e,
      WIS X (F' s k u ku y e) (X.inp s (K.trans k h) (rs x' k) (wdom o hx' s k) u ku y e)) :
    rel (iwc X j) (iwc X j') q h h (isup o x hx F C) (isup o x' hx' F' C') :=
  ipair_rel o _ _ (wsup_rel o x hx F x' hx' F' C.1 C'.1 r hc) (WIS_wsup oι o x hx F rj HF)
    (WIS_wsup oι o x' hx' F' rj' HF')

include oι in
/-- Inversion: every element of the indexed W-type at `j` is, on a cover, related to a node whose output index is
related to `j` and whose sections of subtrees are well-indexed at the input indices of their positions. -/
theorem iw_locally_sup (S : Base.Amalg Bs) {j : Sec.{v, u} LI p (K.refl p)} {w : Sec.{v, u} (IWL E a b) q h}
    (hw : el (iwc X j) q h w) :
    Loc q (fun s k => ∃ (x : Sec.{v, u} L s (K.trans k h)) (hx : el a s (K.trans k h) x)
      (F : ∀ s' (k' : K.le s' s) u (ku : K.le u s')
        (y : Sec.{v, u} (M s' (K.trans k' (K.trans k h)) (rs x k') (wdom o hx s' k')) u ku),
        E s' (K.trans k' (K.trans k h)) (rs x k') (wdom o hx s' k') u ku y →
        Sec.{v, u} (Tr L D M E) u (K.trans ku (K.trans k' (K.trans k h)))) (C : WCoh o x hx F),
      rel ι ι s (K.trans k h) (K.trans k h) (X.out s (K.trans k h) x (wdom o hx s (K.refl s)))
          (rs j (K.trans k h)) ∧
        (∀ s' k' u ku y e, WIS X (F s' k' u ku y e)
          (X.inp s' (K.trans k' (K.trans k h)) (rs x k') (wdom o hx s' k') u ku y e)) ∧
        rel (iwc X j) (iwc X j) s (K.trans k h) (K.trans k h) (rs w k) (isup o x hx F C)) := by
  have hz : el (.w D a b E) q h (w q (K.refl q)).1 := (w q (K.refl q)).2.1.down
  have Hz : WIS X (w q (K.refl q)).1 (rs j h) := (hw q (K.refl q)).1 q (K.refl q)
  refine Loc.mono (fun s k ⟨x, hx, F, C, r⟩ => ?_) (w_locally_sup S o hz)
  have hn := wsup_el o x hx F C.1 C.2
  have Hs : WIS X (wsup o x hx F) (rs j (K.trans k h)) :=
    WIS_resp oι o (el_mono _ hz s k) hn r (rel_mono ι ι q h h _ _ (WIS_idx oι Hz) s k) (WIS_mono Hz s k)
  have I := WIS_wsup_inv oι o x hx F C Hs
  exact ⟨x, hx, F, C, I.1, I.2, ipair_rel' o (el_mono (iwc X j) hw s k) hn
    (rel_trans _ _ _ (ok_refl _ o s _) (ok_refl _ o s _) (rel_symm _ _ ((hw q (K.refl q)).2 s k).1) r) Hs⟩

end Node

/-! ## Induction -/

section Ind

variable {X} (oι : Ok ι) (o : Ok (.w D a b E))
  (P : ∀ s (hs : K.le s p), Sec.{v, u} (Tr L D M E) s hs → Sec.{v, u} LI s hs → Prop)
  (hr : ∀ s hs (z z' : Sec.{v, u} (Tr L D M E) s hs) (j j' : Sec.{v, u} LI s hs), el (.w D a b E) s hs z →
    el (.w D a b E) s hs z' → rel (.w D a b E) (.w D a b E) s hs hs z z' → rel ι ι s hs hs j j' → WIS X z j →
    P s hs z j → P s hs z' j')
  (hl : ∀ s hs (z : Sec.{v, u} (Tr L D M E) s hs) (j : Sec.{v, u} LI s hs), el (.w D a b E) s hs z → WIS X z j →
    Loc s (fun t kt => P t (K.trans kt hs) (rs z kt) (rs j kt)) → P s hs z j)
  (hn : ∀ s (hs : K.le s p) (x : Sec.{v, u} L s hs) (hx : el a s hs x)
    (F : ∀ s' (k : K.le s' s) u (ku : K.le u s')
      (y : Sec.{v, u} (M s' (K.trans k hs) (rs x k) (wdom o hx s' k)) u ku),
      E s' (K.trans k hs) (rs x k) (wdom o hx s' k) u ku y →
      Sec.{v, u} (Tr L D M E) u (K.trans ku (K.trans k hs))),
    WCoh o x hx F →
    (∀ s' k u ku y e, WIS X (F s' k u ku y e) (X.inp s' (K.trans k hs) (rs x k) (wdom o hx s' k) u ku y e)) →
    (∀ s' k u ku y e, P u (K.trans ku (K.trans k hs)) (F s' k u ku y e)
      (X.inp s' (K.trans k hs) (rs x k) (wdom o hx s' k) u ku y e)) →
    P s hs (wsup o x hx F) (X.out s hs x (wdom o hx s (K.refl s))))

include oι hr hl hn in
/-- Induction on the indexed W-type: a predicate on the well-indexed elements of the W-type and their indices that
respects the relations (`hr`), is local (`hl`) and holds at every well-indexed node, at its output index, whose
sections of subtrees satisfy it at their input indices (`hn`) holds at every element of the W-type and every index
at which the element is well-indexed. -/
theorem iw_ind (S : Base.Amalg Bs) {s : K.P} {hs : K.le s p} (z : Sec.{v, u} (Tr L D M E) s hs)
    (hz : el (.w D a b E) s hs z) (j : Sec.{v, u} LI s hs) (H : WIS X z j) : P s hs z j := by
  refine w_ind S o (fun s hs z => ∀ j, WIS X z j → P s hs z j) ?_ ?_ ?_ z hz j H
  · exact fun s hs z z' hz hz' r Q j H' =>
      have Hj := WIS_idx oι H'
      have Hz := WIS_resp oι o hz' hz (rel_symm _ _ r) Hj H'
      hr s hs z z' j j hz hz' r Hj Hz (Q j Hz)
  · exact fun s hs z hz Q j H' => hl s hs z j hz H' (Loc.mono (fun t kt Qt => Qt _ (WIS_mono H' t kt)) Q)
  · intro s hs x hx F C IH j H'
    have I := WIS_wsup_inv oι o x hx F C H'
    have hw := wsup_el o x hx F C.1 C.2
    have Ho : WIS X (wsup o x hx F) (X.out s hs x (wdom o hx s (K.refl s))) :=
      WIS_resp oι o hw hw (el_rel _ hw) (rel_symm ι ι I.1) H'
    exact hr s hs _ _ _ j hw hw (el_rel _ hw) I.1 Ho
      (hn s hs x hx F C I.2 (fun s' k u ku y e => IH s' k u ku y e _ (I.2 s' k u ku y e)))

include oι hr hl hn in
/-- Induction on the elements of the indexed W-type: the predicate holds at the first component of every element of
the indexed W-type at `j` and the restriction of `j`. -/
theorem iwc_ind (S : Base.Amalg Bs) {j : Sec.{v, u} LI p (K.refl p)} {q : K.P} {h : K.le q p}
    {w : Sec.{v, u} (IWL E a b) q h} (hw : el (iwc X j) q h w) : P q h (w q (K.refl q)).1 (rs j h) :=
  iw_ind oι o P hr hl hn S _ (w q (K.refl q)).2.1.down _ ((hw q (K.refl q)).1 q (K.refl q))

end Ind

end Cd

end Sheaf.Glue
