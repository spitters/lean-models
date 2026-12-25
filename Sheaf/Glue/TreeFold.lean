/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Sheaf.Glue.Tree
import Sheaf.Glue.Local

/-!
# The recursor of the W-type of sheaves into a sheaf

Let `K` be a preorder with a topology, `(L, D, M, E)` a signature over a stage `p` with a relation of shapes `RA` and
a relation of positions `RB` (`Sheaf/Glue/Tree.lean`), and `T` a target over `p`: a family with a predicate of
elements, a local partial equivalence relation and an amalgamation (`LE.Target`, `Sheaf/Glue/Local.lean`). This file
has the non-dependent recursor of the trees into `T`.

* `Good`: a family of results for the positions of a shape, elements of the target that respect the relation of
  positions.
* `Alg`: an algebra, a step function from a shape of the domain at a stage and a family of results for its positions
  to a raw element of the target. On good families the value is an element (`step_el`), and two values are related
  at a stage below the stages of two shapes that are related there, when the families are related at related
  positions (`step_rel`). The second law contains the commutation with restriction.
* `Img`: the values of the recursor at a tree, by recursion on the tree. A value at a node is the step at a good
  family of values of the subtrees, or a raw element related to it; a value at a gluing restricts on the cover to raw
  elements related to values of the members.
* `Img_resp`: the values at two related trees are related. `Img_trans`: the values are closed under the relation.
* `foldT`: the recursor on the trees that are elements; the result is an element of the target and a value.
* `foldTS`: the recursor on the sections that are elements, with `foldTS_el`, `foldTS_resp`, `foldTS_res`, the
  computation rule `foldTS_sup` at the node on sections and `foldTS_glS`: the recursor is a morphism for gluing.
* `ImgS`, `foldTS_unique`: a raw element of the target that is a value at every stage is related to the recursor
  (`ImgS_fold`, `ImgS_supS`, `ImgS_glS`: the recursor is one, and the values are closed under the computation rule
  and under gluing).
* `NatAlg`: a test, the algebra of zero and successor on the signature with two shapes.
-/

set_option autoImplicit false

universe v u

namespace Sheaf.Glue

open Sheaf

variable {K : BasePreorder.{v}} [Topology K]

section Fold

variable {p : K.P} {L : ∀ q, K.le q p → Type (max v u)} {D : ∀ q (h : K.le q p), Sec.{v, u} L q h → Prop}
  {M : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h), D q h x → ∀ s, K.le s q → Type (max v u)}
  {E : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h) (d : D q h x) s (k : K.le s q),
    Sec.{v, u} (M q h x d) s k → Prop}
  {N : ∀ q, K.le q p → Type (max v u)}

/-! ## Algebras -/

/-- A family of results for the positions of a shape is good: the results are elements of the target, and the
results at a position and at a related position of a later stage are related. -/
def Good (T : LE.Target.{v, u} N) (RB : PosRel.{v, u} M M) {s : K.P} {hs : K.le s p} (x : Sec.{v, u} L s hs)
    (d : D s hs x)
    (φ : ∀ u (ku : K.le u s) (y : Sec.{v, u} (M s hs x d) u ku), E s hs x d u ku y →
      Sec.{v, u} N u (K.trans ku hs)) : Prop :=
  (∀ u (ku : K.le u s) y e, T.el u (K.trans ku hs) (φ u ku y e)) ∧
  ∀ u (ku : K.le u s) w (kw : K.le w u) (y : Sec.{v, u} (M s hs x d) u ku)
    (y' : Sec.{v, u} (M s hs x d) w (K.trans kw ku)) (e : E s hs x d u ku y) (e' : E s hs x d w _ y'),
    RB s hs x d s hs x d w (K.trans kw ku) (K.trans kw ku) (rs y kw) y' →
    T.r w (K.trans kw (K.trans ku hs)) (rs (φ u ku y e) kw) (φ w (K.trans kw ku) y' e')

/-- An algebra for a signature in a target, below the stage `q₀`. The step takes a shape of the domain at a stage
and a result for every position of the shape at every later stage. -/
structure Alg (T : LE.Target.{v, u} N) (RA : ShapeRel.{v, u} L L) (RB : PosRel.{v, u} M M) (q₀ : K.P) where
  /-- The step. -/
  step : ∀ s (hs : K.le s p) (x : Sec.{v, u} L s hs) (d : D s hs x),
    (∀ u (ku : K.le u s) (y : Sec.{v, u} (M s hs x d) u ku), E s hs x d u ku y → Sec.{v, u} N u (K.trans ku hs)) →
    Sec.{v, u} N s hs
  /-- The step at a good family is an element. -/
  step_el : ∀ s hs x d φ, K.le s q₀ → Good T RB x d φ → T.el s hs (step s hs x d φ)
  /-- The steps at two shapes are related at a stage `t` below the stages of both, when below `t` the shapes are
  related and the results at a stage and at a later stage are related at related positions, in both directions. -/
  step_rel : ∀ s hs x d φ s' hs' x' d' φ' t (kt : K.le t s) (kt' : K.le t s'), K.le t q₀ →
    Good T RB x d φ → Good T RB x' d' φ' →
    (∀ u (ku : K.le u t), RA u (K.trans (K.trans ku kt) hs) (K.trans (K.trans ku kt') hs')
      (rs x (K.trans ku kt)) (rs x' (K.trans ku kt'))) →
    (∀ u (ku : K.le u t) w (kw : K.le w u),
      (∀ (y : Sec.{v, u} (M s hs x d) u (K.trans ku kt))
          (y' : Sec.{v, u} (M s' hs' x' d') w (K.trans kw (K.trans ku kt')))
          (e : E s hs x d u _ y) (e' : E s' hs' x' d' w _ y'),
        RB s hs x d s' hs' x' d' w (K.trans kw (K.trans ku kt)) (K.trans kw (K.trans ku kt')) (rs y kw) y' →
        T.r w (K.trans kw (K.trans (K.trans ku kt) hs)) (rs (φ u _ y e) kw) (φ' w _ y' e')) ∧
      (∀ (y : Sec.{v, u} (M s hs x d) w (K.trans kw (K.trans ku kt)))
          (y' : Sec.{v, u} (M s' hs' x' d') u (K.trans ku kt'))
          (e : E s hs x d w _ y) (e' : E s' hs' x' d' u _ y'),
        RB s hs x d s' hs' x' d' w (K.trans kw (K.trans ku kt)) (K.trans kw (K.trans ku kt')) y (rs y' kw) →
        T.r w (K.trans (K.trans kw (K.trans ku kt)) hs) (φ w _ y e) (rs (φ' u _ y' e') kw))) →
    T.r t (K.trans kt hs) (rs (step s hs x d φ) kt) (rs (step s' hs' x' d' φ') kt')

variable {T : LE.Target.{v, u} N} {RA : ShapeRel.{v, u} L L} {RB : PosRel.{v, u} M M} {q₀ : K.P}

/-- A raw element that is equal or related to `a` is related, after restriction, to what `a` is related to. -/
theorem r_of_eq_or {s : K.P} {hs : K.le s p} {a y : Sec.{v, u} N s hs} (H : y = a ∨ T.r s hs a y) {t : K.P}
    (kt : K.le t s) {z : Sec.{v, u} N t (K.trans kt hs)} (R : T.r t (K.trans kt hs) (rs a kt) z) :
    T.r t (K.trans kt hs) (rs y kt) z :=
  H.elim (fun e => e.symm ▸ R) (fun r => T.r_trans (T.r_symm (T.r_mono r t kt)) R)

/-! ## The values of the recursor -/

/-- The values of the recursor at a tree. A value at a node is the step at a good family of values of the subtrees,
or a raw element related to it. A value at a gluing restricts, at every stage of the cover, to a raw element related
to a value of the member. -/
def Img (A : Alg (E := E) T RA RB q₀) : {s : K.P} → {hs : K.le s p} → Tr L D M E s hs → Sec.{v, u} N s hs → Prop
  | s, hs, .sup x d f, y =>
    ∃ φ : ∀ u (ku : K.le u s) (y : Sec.{v, u} (M s hs x d) u ku), E s hs x d u ku y →
        Sec.{v, u} N u (K.trans ku hs),
      Good T RB x d φ ∧ (∀ u ku y e, Img A (f u ku y e) (φ u ku y e)) ∧
        (y = A.step s hs x d φ ∨ T.r s hs (A.step s hs x d φ) y)
  | s, hs, .gn C c, y => ∀ u (ku : K.le u s) (m : C.C u ku),
    ∃ ym : Sec.{v, u} N u (K.trans ku hs), Img A (c u ku m) ym ∧ T.r u (K.trans ku hs) ym (rs y ku)

/-- The values of the recursor at two related trees are related. -/
theorem Img_resp (A : Alg (E := E) T RA RB q₀) :
    ∀ {s : K.P} {hs : K.le s p} (τ : Tr L D M E s hs) {s' : K.P} {hs' : K.le s' p} (τ' : Tr L D M E s' hs')
      (y : Sec.{v, u} N s hs) (y' : Sec.{v, u} N s' hs') (t : K.P) (kt : K.le t s) (kt' : K.le t s'),
      K.le t q₀ → NR RA RB τ τ' t kt kt' → Img A τ y → Img A τ' y' →
      T.r t (K.trans kt hs) (rs y kt) (rs y' kt') := by
  intro s hs τ
  induction τ with
  | @sup s hs x d f ih =>
    intro s' hs' τ'
    induction τ' with
    | @sup s' hs' x' d' f' _ =>
      intro y y' t kt kt' hq H I I'
      obtain ⟨φ, g, hc, hy⟩ := I
      obtain ⟨φ', g', hc', hy'⟩ := I'
      refine r_of_eq_or hy kt (T.r_symm (r_of_eq_or hy' kt' (T.r_symm ?_)))
      refine T.r_loc (Loc.mono (fun u ku G => ?_) (Loc.her H))
      exact A.step_rel s hs x d φ s' hs' x' d' φ' u (K.trans ku kt) (K.trans ku kt') (K.trans ku hq) g g'
        (fun v kv => (G v kv).1)
        (fun v kv w kw =>
          ⟨fun y y' e e' r => ih v _ y e _ _ _ w kw (K.refl w) (K.trans kw (K.trans kv (K.trans ku hq)))
              (((G v kv).2 w kw).1 y y' e e' r) (hc v _ y e) (hc' w _ y' e'),
            fun y y' e e' r => ih w _ y e _ _ _ w (K.refl w) kw (K.trans kw (K.trans kv (K.trans ku hq)))
              (((G v kv).2 w kw).2 y y' e e' r) (hc w _ y e) (hc' v _ y' e')⟩)
    | @gn s' hs' C' c' ih' =>
      intro y y' t kt kt' hq H I I'
      refine T.r_loc (Loc.mono (fun u ku ⟨G, ⟨m'⟩⟩ => ?_) (Loc.and H (Loc.cover C' kt')))
      obtain ⟨ym, Im, rm⟩ := I' u _ m'
      exact T.r_trans (ih' u _ m' y ym u _ (K.refl u) (K.trans ku hq) (G m') I Im) rm
  | @gn s hs C c ih =>
    intro s' hs' τ'
    cases τ' with
    | sup x' d' f' =>
      intro y y' t kt kt' hq H I I'
      refine T.r_loc (Loc.mono (fun u ku ⟨G, ⟨m⟩⟩ => ?_) (Loc.and H (Loc.cover C kt)))
      obtain ⟨ym, Im, rm⟩ := I u _ m
      exact T.r_trans (T.r_symm rm)
        (ih u _ m (.sup x' d' f') ym y' u (K.refl u) (K.trans ku kt') (K.trans ku hq) (G m) Im I')
    | gn C' c' =>
      intro y y' t kt kt' hq H I I'
      refine T.r_loc (Loc.mono (fun u ku ⟨⟨G, ⟨m⟩⟩, ⟨m'⟩⟩ => ?_)
        (Loc.and (Loc.and H (Loc.cover C kt)) (Loc.cover C' kt')))
      obtain ⟨ym, Im, rm⟩ := I u _ m
      obtain ⟨ym', Im', rm'⟩ := I' u _ m'
      exact T.r_trans (T.r_symm rm) (T.r_trans
        (ih u _ m _ ym ym' u (K.refl u) (K.refl u) (K.trans ku hq) ((G u (K.refl u)).1 m m') Im Im') rm')

/-- The values of the recursor at a tree are closed under the relation of the target. -/
theorem Img_trans (A : Alg (E := E) T RA RB q₀) :
    ∀ {s : K.P} {hs : K.le s p} (τ : Tr L D M E s hs) (y y' : Sec.{v, u} N s hs), Img A τ y → T.r s hs y y' →
      Img A τ y' := by
  intro s hs τ
  cases τ with
  | sup x d f =>
    intro y y' I r
    obtain ⟨φ, g, hc, hy⟩ := I
    exact ⟨φ, g, hc, Or.inr (hy.elim (fun e => e ▸ r) (fun r' => T.r_trans r' r))⟩
  | gn C c =>
    intro y y' I r u ku m
    obtain ⟨ym, Im, rm⟩ := I u ku m
    exact ⟨ym, Im, T.r_trans rm (T.r_mono r u ku)⟩

/-- A family of elements of the target that are values at the subtrees of a node that is an element is good. -/
theorem Good.of_img (A : Alg (E := E) T RA RB q₀) {s : K.P} {hs : K.le s p} {x : Sec.{v, u} L s hs} {d : D s hs x}
    {f : ∀ u (k : K.le u s) (y : Sec.{v, u} (M s hs x d) u k), E s hs x d u k y → Tr L D M E u (K.trans k hs)}
    (e : elN RA RB (.sup x d f)) (hq : K.le s q₀)
    (φ : ∀ u (ku : K.le u s) (y : Sec.{v, u} (M s hs x d) u ku), E s hs x d u ku y →
      Sec.{v, u} N u (K.trans ku hs))
    (hel : ∀ u (ku : K.le u s) y ey, T.el u (K.trans ku hs) (φ u ku y ey))
    (hi : ∀ u ku y ey, Img A (f u ku y ey) (φ u ku y ey)) : Good T RB x d φ :=
  ⟨hel, fun u ku w kw y y' ey ey' r => Img_resp A _ _ _ _ w kw (K.refl w) (K.trans kw (K.trans ku hq))
    (e.2 u ku w kw y y' ey ey' r) (hi u ku y ey) (hi w _ y' ey')⟩

/-! ## The recursor on trees -/

/-- The recursor on the trees that are elements, at the stages below `q₀`: a node goes to the step at the results of
its subtrees, a gluing to the amalgamation in the target of the results of its members. The result is an element of
the target and a value of the recursor at the tree. -/
def foldT (A : Alg (E := E) T RA RB q₀) : {s : K.P} → {hs : K.le s p} → (τ : Tr L D M E s hs) → elN RA RB τ →
    K.le s q₀ → {y : Sec.{v, u} N s hs // T.el s hs y ∧ Img A τ y}
  | s, hs, .sup x d f, e, hq =>
    ⟨A.step s hs x d (fun u ku y ey => (foldT A (f u ku y ey) (e.1 u ku y ey) (K.trans ku hq)).1),
      A.step_el s hs x d _ hq (Good.of_img A e hq _
        (fun u ku y ey => (foldT A (f u ku y ey) (e.1 u ku y ey) (K.trans ku hq)).2.1)
        (fun u ku y ey => (foldT A (f u ku y ey) (e.1 u ku y ey) (K.trans ku hq)).2.2)),
      ⟨_, Good.of_img A e hq _
        (fun u ku y ey => (foldT A (f u ku y ey) (e.1 u ku y ey) (K.trans ku hq)).2.1)
        (fun u ku y ey => (foldT A (f u ku y ey) (e.1 u ku y ey) (K.trans ku hq)).2.2),
        fun u ku y ey => (foldT A (f u ku y ey) (e.1 u ku y ey) (K.trans ku hq)).2.2, Or.inl rfl⟩⟩
  | s, hs, .gn C c, e, hq =>
    ⟨T.gl s hs C (fun u k m => (foldT A (c u k m) (e.1 u k m) (K.trans k hq)).1)
        (fun u k m => (foldT A (c u k m) (e.1 u k m) (K.trans k hq)).2.1)
        (fun u k m w kw m' => Img_resp A _ _ _ _ w kw (K.refl w) (K.trans kw (K.trans k hq)) (e.2 u k w kw m m')
          (foldT A (c u k m) (e.1 u k m) (K.trans k hq)).2.2
          (foldT A (c w _ m') (e.1 w _ m') (K.trans (K.trans kw k) hq)).2.2),
      T.gl_el _ _ _ _ _ _,
      fun u k m => ⟨_, (foldT A (c u k m) (e.1 u k m) (K.trans k hq)).2.2,
        T.gl_spec s hs C (fun u k m => (foldT A (c u k m) (e.1 u k m) (K.trans k hq)).1) _ _ u k m⟩⟩

/-- A value of the recursor at a tree that is an element and is related to itself is related to the recursor. -/
theorem foldT_unique (A : Alg (E := E) T RA RB q₀) {s : K.P} {hs : K.le s p} (τ : Tr L D M E s hs)
    (e : elN RA RB τ) (hq : K.le s q₀) (H : NR RA RB τ τ s (K.refl s) (K.refl s)) (y : Sec.{v, u} N s hs)
    (I : Img A τ y) : T.r s hs y (foldT A τ e hq).1 :=
  Img_resp A τ τ y _ s (K.refl s) (K.refl s) hq H I (foldT A τ e hq).2.2

/-! ## The recursor on sections -/

/-- The recursor on the sections that are elements: the amalgamation over the maximal cover of the results of the
trees. -/
def foldTS (A : Alg (E := E) T RA RB q₀) {q : K.P} {h : K.le q p} (z : Sec.{v, u} (Tr L D M E) q h)
    (hz : elS RA RB q h z) (hq : K.le q q₀) : Sec.{v, u} N q h :=
  T.gl q h (Cover.top q) (fun s k _ => (foldT A (z s k) (hz s k).1 (K.trans k hq)).1)
    (fun s k _ => (foldT A (z s k) (hz s k).1 (K.trans k hq)).2.1)
    (fun s k _ t kt _ => Img_resp A _ _ _ _ t kt (K.refl t) (K.trans kt (K.trans k hq)) ((hz s k).2 t kt)
      (foldT A (z s k) (hz s k).1 (K.trans k hq)).2.2
      (foldT A (z t _) (hz t _).1 (K.trans (K.trans kt k) hq)).2.2)

variable (A : Alg (E := E) T RA RB q₀) {q : K.P} {h : K.le q p}

/-- The recursor at an element is an element of the target. -/
theorem foldTS_el {z : Sec.{v, u} (Tr L D M E) q h} (hz : elS RA RB q h z) (hq : K.le q q₀) :
    T.el q h (foldTS A z hz hq) :=
  T.gl_el _ _ _ _ _ _

/-- The restriction of the recursor at a section is related to the recursor at its tree at that stage. -/
theorem foldTS_spec {z : Sec.{v, u} (Tr L D M E) q h} (hz : elS RA RB q h z) (hq : K.le q q₀) (s : K.P)
    (k : K.le s q) :
    T.r s (K.trans k h) (foldT A (z s k) (hz s k).1 (K.trans k hq)).1 (rs (foldTS A z hz hq) k) :=
  T.gl_spec q h (Cover.top q) (fun s k _ => (foldT A (z s k) (hz s k).1 (K.trans k hq)).1) _ _ s k
    ⟨.leaf, trivial⟩

/-- Related elements go to related elements of the target. -/
theorem foldTS_resp {z z' : Sec.{v, u} (Tr L D M E) q h} (hz : elS RA RB q h z) (hz' : elS RA RB q h z')
    (hq : K.le q q₀) (H : SR RA RB q h h z z') : T.r q h (foldTS A z hz hq) (foldTS A z' hz' hq) :=
  T.r_loc (Loc.mono (fun s k G => T.r_trans (T.r_symm (foldTS_spec A hz hq s k))
    (T.r_trans (Img_resp A _ _ _ _ s (K.refl s) (K.refl s) (K.trans k hq) (G s (K.refl s)).1
      (foldT A (z s k) (hz s k).1 (K.trans k hq)).2.2 (foldT A (z' s k) (hz' s k).1 (K.trans k hq)).2.2)
      (foldTS_spec A hz' hq s k))) H)

/-- The recursor commutes with restriction, up to the relation of the target. -/
theorem foldTS_res {z : Sec.{v, u} (Tr L D M E) q h} (hz : elS RA RB q h z) (hq : K.le q q₀) (s : K.P)
    (k : K.le s q) :
    T.r s (K.trans k h) (rs (foldTS A z hz hq) k) (foldTS A (rs z k) (elS_mono RA RB hz s k) (K.trans k hq)) :=
  T.r_trans (T.r_symm (foldTS_spec A hz hq s k)) (foldTS_spec A (elS_mono RA RB hz s k) (K.trans k hq) s (K.refl s))

/-- The recursor sends the amalgamation of a compatible family of elements to a raw element whose restrictions are
related to the results of the members: the recursor is a morphism for gluing. -/
theorem foldTS_glS (P : TrPer (E := E) RA RB q₀) (hq : K.le q q₀) {V : Cover K q}
    {g : ∀ s (k : K.le s q), V.C s k → Sec.{v, u} (Tr L D M E) s (K.trans k h)}
    (hel : ∀ s k m, elS RA RB s (K.trans k h) (g s k m))
    (hc : ∀ s (k : K.le s q) (m : V.C s k) t (kt : K.le t s) (m' : V.C t (K.trans kt k)),
      SR RA RB t (K.trans kt (K.trans k h)) (K.trans (K.trans kt k) h) (rs (g s k m) kt) (g t (K.trans kt k) m'))
    (s : K.P) (k : K.le s q) (m : V.C s k) :
    T.r s (K.trans k h) (foldTS A (g s k m) (hel s k m) (K.trans k hq))
      (rs (foldTS A (glS (h := h) V g) (glS_el P hq V g hel hc) hq) k) :=
  T.r_trans (foldTS_resp A (hel s k m) (elS_mono RA RB (glS_el P hq V g hel hc) s k) (K.trans k hq)
      (glS_spec P hq V g hel hc s k m))
    (T.r_symm (foldTS_res A (glS_el P hq V g hel hc) hq s k))

/-- The computation rule: the recursor at the node on sections with the shape `x` and the sections of subtrees `F`
is related to the step at `x` and the family of the recursors at the sections of subtrees. The shape is related to
itself and the sections of subtrees are elements and are related at related positions, as for `supS_el`. -/
theorem foldTS_sup (hq : K.le q q₀) (x : Sec.{v, u} L q h) (d : ∀ s (k : K.le s q), D s (K.trans k h) (rs x k))
    (F : ∀ s (k : K.le s q) u (ku : K.le u s) (y : Sec.{v, u} (M s (K.trans k h) (rs x k) (d s k)) u ku),
      E s (K.trans k h) (rs x k) (d s k) u ku y → Sec.{v, u} (Tr L D M E) u (K.trans ku (K.trans k h)))
    (hF : ∀ s k u ku y e, elS RA RB u (K.trans ku (K.trans k h)) (F s k u ku y e))
    (hx : ∀ s (k : K.le s q), RA s (K.trans k h) (K.trans k h) (rs x k) (rs x k))
    (hc : ∀ s (k : K.le s q) u (ku : K.le u s) y e s' (k' : K.le s' q) u' (ku' : K.le u' s') y' e' w
        (kw : K.le w u) (kw' : K.le w u'),
      RB s (K.trans k h) (rs x k) (d s k) s' (K.trans k' h) (rs x k') (d s' k') w (K.trans kw ku)
        (K.trans kw' ku') (rs y kw) (rs y' kw') →
      SR RA RB w (K.trans kw (K.trans ku (K.trans k h))) (K.trans kw' (K.trans ku' (K.trans k' h)))
        (rs (F s k u ku y e) kw) (rs (F s' k' u' ku' y' e') kw'))
    (hz : elS RA RB q h (supS x d F)) :
    T.r q h (foldTS A (supS x d F) hz hq)
      (A.step q h x (d q (K.refl q)) (fun u ku y e =>
        foldTS A (F q (K.refl q) u ku y e) (hF q (K.refl q) u ku y e) (K.trans ku hq))) := by
  have R : ∀ u (ku : K.le u q) y e u' (ku' : K.le u' q) y' e' w (kw : K.le w u) (kw' : K.le w u'),
      RB q h x (d q (K.refl q)) q h x (d q (K.refl q)) w (K.trans kw ku) (K.trans kw' ku') (rs y kw) (rs y' kw') →
      T.r w (K.trans kw (K.trans ku h))
        (rs (foldTS A (F q (K.refl q) u ku y e) (hF q (K.refl q) u ku y e) (K.trans ku hq)) kw)
        (rs (foldTS A (F q (K.refl q) u' ku' y' e') (hF q (K.refl q) u' ku' y' e') (K.trans ku' hq)) kw') :=
    fun u ku y e u' ku' y' e' w kw kw' r =>
      T.r_trans (foldTS_res A (hF q (K.refl q) u ku y e) (K.trans ku hq) w kw)
        (T.r_trans (foldTS_resp A _ _ (K.trans kw (K.trans ku hq))
            (hc q (K.refl q) u ku y e q (K.refl q) u' ku' y' e' w kw kw' r))
          (T.r_symm (foldTS_res A (hF q (K.refl q) u' ku' y' e') (K.trans ku' hq) w kw')))
  have g₂ : Good T RB x (d q (K.refl q)) (fun u ku y e =>
      foldTS A (F q (K.refl q) u ku y e) (hF q (K.refl q) u ku y e) (K.trans ku hq)) :=
    ⟨fun u ku y e => foldTS_el A _ _, fun u ku w kw y y' e e' r => R u ku y e w _ y' e' w kw (K.refl w) r⟩
  have g₁ : Good T RB x (d q (K.refl q)) (fun u ku y e =>
      (foldT A (F q (K.refl q) u ku y e u (K.refl u)) (hF q (K.refl q) u ku y e u (K.refl u)).1
        (K.trans ku hq)).1) :=
    Good.of_img A (hz q (K.refl q)).1 hq _ (fun u ku y e => (foldT A _ _ _).2.1)
      (fun u ku y e => (foldT A _ _ _).2.2)
  refine T.r_trans (T.r_symm (foldTS_spec A hz hq q (K.refl q))) ?_
  exact A.step_rel q h x (d q (K.refl q)) _ q h x (d q (K.refl q)) _ q (K.refl q) (K.refl q) hq g₁ g₂
    (fun u ku => hx u ku)
    (fun u ku w kw =>
      ⟨fun y y' e e' r => T.r_trans
          (T.r_mono (foldTS_spec A (hF q (K.refl q) u ku y e) (K.trans ku hq) u (K.refl u)) w kw)
          (R u ku y e w _ y' e' w kw (K.refl w) r),
        fun y y' e e' r => T.r_trans
          (foldTS_spec A (hF q (K.refl q) w _ y e) (K.trans (K.trans kw ku) hq) w (K.refl w))
          (R w _ y e u ku y' e' w (K.refl w) kw r)⟩)

/-! ## Uniqueness -/

/-- A raw element of the target is a value of the recursor at a section: its restriction to every stage is a value
at the tree of that stage. -/
def ImgS (A : Alg (E := E) T RA RB q₀) {q : K.P} {h : K.le q p} (z : Sec.{v, u} (Tr L D M E) q h)
    (y : Sec.{v, u} N q h) : Prop :=
  ∀ s (k : K.le s q), Img A (z s k) (rs y k)

/-- The recursor at a section is a value at that section. -/
theorem ImgS_fold {z : Sec.{v, u} (Tr L D M E) q h} (hz : elS RA RB q h z) (hq : K.le q q₀) :
    ImgS A z (foldTS A z hz hq) :=
  fun s k => Img_trans A _ _ _ (foldT A (z s k) (hz s k).1 (K.trans k hq)).2.2 (foldTS_spec A hz hq s k)

/-- Uniqueness: a value of the recursor at a section that is an element is related to the recursor. -/
theorem foldTS_unique {z : Sec.{v, u} (Tr L D M E) q h} (hz : elS RA RB q h z) (hq : K.le q q₀)
    (y : Sec.{v, u} N q h) (I : ImgS A z y) : T.r q h y (foldTS A z hz hq) :=
  T.r_loc (Loc.unit fun s k => T.r_trans
    (foldT_unique A (z s k) (hz s k).1 (K.trans k hq) ((hz s k).2 s (K.refl s)) (rs y k) (I s k))
    (foldTS_spec A hz hq s k))

/-- Two values of the recursor at a section that is an element are related. -/
theorem ImgS_unique {z : Sec.{v, u} (Tr L D M E) q h} (hz : elS RA RB q h z) (hq : K.le q q₀)
    (y y' : Sec.{v, u} N q h) (I : ImgS A z y) (I' : ImgS A z y') : T.r q h y y' :=
  T.r_trans (foldTS_unique A hz hq y I) (T.r_symm (foldTS_unique A hz hq y' I'))

/-- The values are closed under the computation rule: a raw element whose restriction to every stage is related to
the step at a good family of values of the sections of subtrees is a value at the node on sections. -/
theorem ImgS_supS (x : Sec.{v, u} L q h) (d : ∀ s (k : K.le s q), D s (K.trans k h) (rs x k))
    (F : ∀ s (k : K.le s q) u (ku : K.le u s) (y : Sec.{v, u} (M s (K.trans k h) (rs x k) (d s k)) u ku),
      E s (K.trans k h) (rs x k) (d s k) u ku y → Sec.{v, u} (Tr L D M E) u (K.trans ku (K.trans k h)))
    (G : ∀ s (k : K.le s q) u (ku : K.le u s) (y : Sec.{v, u} (M s (K.trans k h) (rs x k) (d s k)) u ku),
      E s (K.trans k h) (rs x k) (d s k) u ku y → Sec.{v, u} N u (K.trans ku (K.trans k h)))
    (hG : ∀ s k, Good T RB (rs x k) (d s k) (G s k))
    (hI : ∀ s k u ku y e, ImgS A (F s k u ku y e) (G s k u ku y e))
    (y : Sec.{v, u} N q h)
    (hy : ∀ s (k : K.le s q), T.r s (K.trans k h) (A.step s (K.trans k h) (rs x k) (d s k) (G s k)) (rs y k)) :
    ImgS A (supS x d F) y :=
  fun s k => ⟨G s k, hG s k, fun u ku y e => hI s k u ku y e u (K.refl u), Or.inr (hy s k)⟩

/-- The values are closed under gluing: a raw element whose restrictions to the stages of a cover are related to
values at the members of a family is a value at the amalgamation of the family. -/
theorem ImgS_glS {V : Cover K q} (g : ∀ s (k : K.le s q), V.C s k → Sec.{v, u} (Tr L D M E) s (K.trans k h))
    (G : ∀ s (k : K.le s q), V.C s k → Sec.{v, u} N s (K.trans k h))
    (hI : ∀ s k m, ImgS A (g s k m) (G s k m)) (y : Sec.{v, u} N q h)
    (hy : ∀ s (k : K.le s q) (m : V.C s k), T.r s (K.trans k h) (G s k m) (rs y k)) :
    ImgS A (glS (h := h) V g) y :=
  fun _ k u ku m => ⟨G u (K.trans ku k) m, hI u (K.trans ku k) m u (K.refl u), hy u (K.trans ku k) m⟩

end Fold

/-! ## A test: zero and successor -/

section Nat

/-- The choice between a value that depends on a proof that a Boolean is true and a default. -/
def pick {X : Sort _} : (b : Bool) → (b = true → X) → X → X
  | true, f, _ => f rfl
  | false, _, z => z

/-- A predicate that holds at both values holds at the choice. -/
theorem pick_el {X : Sort _} (Q : X → Prop) : ∀ (b : Bool) (f : b = true → X) (z : X), (∀ e, Q (f e)) → Q z →
    Q (pick b f z)
  | true, _, _, hf, _ => hf rfl
  | false, _, _, _, hz => hz

/-- A relation that holds at both values holds at the choices at two equal Booleans. -/
theorem pick_rel {X X' : Sort _} (R : X → X' → Prop) : ∀ {b b' : Bool}, b = b' → ∀ (f : b = true → X) (z : X)
    (f' : b' = true → X') (z' : X'), (∀ e e', R (f e) (f' e')) → R z z' → R (pick b f z) (pick b' f' z')
  | true, _, rfl, _, _, _, _, hf, _ => hf rfl rfl
  | false, _, rfl, _, _, _, _, _, hz => hz

variable {p : K.P}

/-- The local values of the two shapes, zero (`false`) and successor (`true`). -/
def NatL (p : K.P) : ∀ q, K.le q p → Type (max v u) := fun _ _ => ULift.{max v u} Bool

/-- The shapes of the domain: the constant sections. -/
def NatD : ∀ q (h : K.le q p), Sec.{v, u} (NatL.{v, u} p) q h → Prop :=
  fun q _ x => ∀ u (ku : K.le u q), x u ku = x q (K.refl q)

/-- The local values of the positions: one point. -/
def NatM : ∀ q (h : K.le q p) (x : Sec.{v, u} (NatL.{v, u} p) q h), NatD q h x → ∀ s, K.le s q → Type (max v u) :=
  fun _ _ _ _ _ _ => PUnit.{max v u + 1}

/-- The positions of the domain: all for the successor, none for zero. -/
def NatE : ∀ q (h : K.le q p) (x : Sec.{v, u} (NatL.{v, u} p) q h) (d : NatD q h x) s (k : K.le s q),
    Sec.{v, u} (NatM q h x d) s k → Prop :=
  fun q _ x _ _ _ _ => (x q (K.refl q)).down = true

/-- The relation of shapes: the equality of the values at the stage. -/
def NatRA : ShapeRel.{v, u} (NatL.{v, u} p) (NatL.{v, u} p) :=
  fun t _ _ x x' => x t (K.refl t) = x' t (K.refl t)

/-- The relation of positions: all positions are related. -/
def NatRB : PosRel.{v, u} (NatM.{v, u} (p := p)) (NatM.{v, u} (p := p)) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ => True

variable {N : ∀ q, K.le q p → Type (max v u)}

/-- A zero and a successor in a target: an element at every stage, stable under restriction, and a map of raw
elements that preserves the elements and the relation at the stages below two stages. -/
structure NatData (T : LE.Target.{v, u} N) where
  /-- Zero. -/
  a : ∀ s (hs : K.le s p), Sec.{v, u} N s hs
  a_el : ∀ s hs, T.el s hs (a s hs)
  a_res : ∀ s hs t (kt : K.le t s), T.r t (K.trans kt hs) (rs (a s hs) kt) (a t (K.trans kt hs))
  /-- The successor. -/
  g : ∀ s (hs : K.le s p), Sec.{v, u} N s hs → Sec.{v, u} N s hs
  g_el : ∀ s hs y, T.el s hs y → T.el s hs (g s hs y)
  g_rel : ∀ s hs s' hs' y y' t (kt : K.le t s) (kt' : K.le t s'),
    T.r t (K.trans kt hs) (rs y kt) (rs y' kt') →
    T.r t (K.trans kt hs) (rs (g s hs y) kt) (rs (g s' hs' y') kt')

variable {T : LE.Target.{v, u} N}

/-- The algebra of zero and successor: the step at the shape zero is zero, the step at the shape successor is the
successor of the result at the position of the stage. -/
def NatAlg (S : NatData T) (q₀ : K.P) : Alg (E := NatE.{v, u}) T NatRA.{v, u} NatRB.{v, u} q₀ where
  step := fun s hs x _ φ => pick (x s (K.refl s)).down
    (fun hb => S.g s hs (φ s (K.refl s) (fun _ _ => PUnit.unit) hb)) (S.a s hs)
  step_el := fun s hs x _ φ _ G => pick_el (T.el s hs) _ _ _
    (fun hb => S.g_el s hs _ (G.1 s (K.refl s) (fun _ _ => PUnit.unit) hb)) (S.a_el s hs)
  step_rel := by
    intro s hs x d φ s' hs' x' d' φ' t kt kt' _ G G' hA hB
    have eb : x s (K.refl s) = x' s' (K.refl s') := (d t kt).symm.trans ((hA t (K.refl t)).trans (d' t kt'))
    refine pick_rel (fun y y' => T.r t (K.trans kt hs) (rs y kt) (rs y' kt')) (congrArg ULift.down eb) _ _ _ _
      (fun e e' => ?_) (T.r_trans (S.a_res s hs t kt) (T.r_symm (S.a_res s' hs' t kt')))
    refine S.g_rel s hs s' hs' _ _ t kt kt' ?_
    exact T.r_trans
      (G.2 s (K.refl s) t kt (fun _ _ => PUnit.unit) (fun _ _ => PUnit.unit) e e trivial)
      (T.r_trans
        ((hB t (K.refl t) t (K.refl t)).1 (fun _ _ => PUnit.unit) (fun _ _ => PUnit.unit) e e' trivial)
        (T.r_symm (G'.2 s' (K.refl s') t kt' (fun _ _ => PUnit.unit) (fun _ _ => PUnit.unit) e' e' trivial)))

/-- The tree of zero at a stage: the node with the shape zero. -/
def zeroT (s : K.P) (hs : K.le s p) : Tr (NatL.{v, u} p) NatD NatM NatE s hs :=
  .sup (fun _ _ => ⟨false⟩) (fun _ _ => rfl) (fun _ _ _ e => Bool.noConfusion e)

/-- The tree of one at a stage: the node with the shape successor and the tree of zero at its positions. -/
def oneT (s : K.P) (hs : K.le s p) : Tr (NatL.{v, u} p) NatD NatM NatE s hs :=
  .sup (fun _ _ => ⟨true⟩) (fun _ _ => rfl) (fun u ku _ _ => zeroT u (K.trans ku hs))

/-- The section of one. -/
def oneS (q : K.P) (h : K.le q p) : Sec.{v, u} (Tr (NatL.{v, u} p) NatD NatM NatE) q h :=
  fun s k => oneT s (K.trans k h)

/-- The trees of zero at two stages are related. -/
theorem NR_zeroT {s s' : K.P} (hs : K.le s p) (hs' : K.le s' p) (t : K.P) (kt : K.le t s) (kt' : K.le t s') :
    NR NatRA.{v, u} NatRB.{v, u} (zeroT s hs) (zeroT s' hs') t kt kt' :=
  Loc.unit fun _ _ => ⟨rfl, fun _ _ => ⟨fun _ _ e _ _ => Bool.noConfusion e, fun _ _ e _ _ => Bool.noConfusion e⟩⟩

/-- The trees of one at two stages are related. -/
theorem NR_oneT {s s' : K.P} (hs : K.le s p) (hs' : K.le s' p) (t : K.P) (kt : K.le t s) (kt' : K.le t s') :
    NR NatRA.{v, u} NatRB.{v, u} (oneT s hs) (oneT s' hs') t kt kt' :=
  Loc.unit fun _ _ => ⟨rfl, fun _ _ => ⟨fun _ _ _ _ _ => NR_zeroT _ _ _ _ _, fun _ _ _ _ _ => NR_zeroT _ _ _ _ _⟩⟩

/-- The section of one is an element. -/
theorem elS_oneS (q : K.P) (h : K.le q p) : elS NatRA.{v, u} NatRB.{v, u} q h (oneS q h) :=
  fun _ _ => ⟨⟨fun _ _ _ _ => ⟨fun _ _ _ e => Bool.noConfusion e, fun _ _ _ _ _ _ e _ _ => Bool.noConfusion e⟩,
    fun _ _ _ _ _ _ _ _ _ => NR_zeroT _ _ _ _ _⟩, fun _ _ => NR_oneT _ _ _ _ _⟩

/-- The recursor at the tree of one is the successor of zero. -/
theorem foldT_oneT (S : NatData T) {q₀ s : K.P} (hs : K.le s p) (e : elN NatRA.{v, u} NatRB.{v, u} (oneT s hs))
    (hq : K.le s q₀) : (foldT (NatAlg S q₀) (oneT s hs) e hq).1 = S.g s hs (S.a s hs) :=
  rfl

/-- The recursor at the section of one is related to the successor of zero. -/
theorem foldTS_oneS (S : NatData T) {q₀ q : K.P} (h : K.le q p) (hq : K.le q q₀) :
    T.r q h (foldTS (NatAlg S q₀) (oneS q h) (elS_oneS q h) hq) (S.g q h (S.a q h)) :=
  T.r_symm (foldTS_spec (NatAlg S q₀) (elS_oneS q h) hq q (K.refl q))

end Nat

end Sheaf.Glue
