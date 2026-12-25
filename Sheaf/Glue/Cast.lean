/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Sheaf.Glue.Code

/-!
# The universe of sheaves with gluing: elements, amalgamation and cast

The codes, the relation of elements and the equality of codes are those of `Sheaf/Glue/Code.lean`. Every clause of
the relation of elements holds on a cover, so a raw element that is related to itself is constrained only on a cover.
A cast or an amalgamation that is defined stage by stage needs values that are constrained at every stage.

* `Cd.el c q x`: the raw element `x` is an element of `c` at `q`: it is coherent at every stage below `q`,
  hereditarily. It is stable under restriction (`Cd.el_mono`) and implies `Cd.rel c c q x x` (`Cd.el_rel`).
* `Cd.Ok c`: the codes of the universe. A base code is equal to itself, the domains of the products and sums are the
  elements of the first code, the families are coherent at every stage (`Cd.Coh`), and the propositions of a code of
  proofs form a closed sieve. Such a code is equal to itself at every stage (`Cd.ok_refl`).
* `Cd.glue_amalg`, `Cd.glue_unique`: a glued code of the universe is equal to each code of its family, and it is the
  only such code up to the equality of codes. `Cd.glue_ok`: the codes of the universe are stable under gluing.
* `Cd.Gl c`: the amalgamation of a compatible family of elements over a cover. `Cd.CastSpec a b q`: maps of elements
  at every stage below `q`, in both directions (`Cd.Half`), related to their arguments.
* `Cd.castWith`: the cast between two equal codes of the universe, by recursion on the two codes, given the
  amalgamations of the codes inside them. `Cd.hg`: every code of the universe has amalgamations, hereditarily.
* `Cd.elGl`: the elements of a code of the universe form a sheaf. `Cd.coe`: the cast along an equality of codes, with
  `Cd.coe_el`, `Cd.coe_rel`, `Cd.coe_refl`, `Cd.coe_trans`, `Cd.coe_congr`, `Cd.coe_res`.
* `Cd.pi_congr`, `Cd.sigma_congr`: the formers `Π` and `Σ` respect the equality of codes.
* W-types. The elements of `w D a b E` are the hereditarily coherent sections of trees (`elS`). A W-type of the
  universe satisfies, besides the clauses of a product, that `E` is the elements of the codes of positions and that
  the positions are total at related shapes (`Cd.Tot`). The equality of a W-type with itself contains this totality,
  and the cast that would prove it is defined after `Cd.ok_refl`, so it is a clause of `Cd.Ok`; `Cd.w_ok` proves it
  from the other clauses by the cast. `Cd.castTB`, `Cd.castSB`: the cast of trees along maps of shapes and positions
  that are defined below a stage. `Cd.w_per`: the relation of the trees of a W-type of the universe is a partial
  equivalence relation. `Cd.glW`: the amalgamation, the gluing node. `Cd.halfWW`: the cast between two equal
  W-types. `Cd.w_congr`: the former respects the equality of codes.
* `Cd.idc a x y`: the identity type, a code of proofs. `Cd.idc_ok`, `Cd.idc_congr`, `Cd.el_idc`, `Cd.idc_refl`, and
  the transport along an element of the identity type in a coherent family of codes: `Cd.idc_transport_eq`,
  `Cd.idcTransport`, `Cd.idcTransport_el`, `Cd.idcTransport_rel`.
* `Cd.unitc`, `Cd.emptyc`: the unit type and the empty type, with `Cd.el_unitc`, `Cd.el_emptyc`.
-/

set_option autoImplicit false

universe v u

namespace Sheaf.Glue

open Sheaf

variable {K : BasePreorder.{v}} [Topology K] {Bs : Base.{v, u} K} [Base.Strict Bs]

/-! ## Quotients: composition of the relations of trees, and local character of the compatibility -/

section QuotAux

variable {p₁ p₂ p₃ : K.P} {L₁ : ∀ q, K.le q p₁ → Type (max v u)} {L₂ : ∀ q, K.le q p₂ → Type (max v u)}
  {L₃ : ∀ q, K.le q p₃ → Type (max v u)} {D₁ : QPred.{v, u} L₁} {D₂ : QPred.{v, u} L₂} {D₃ : QPred.{v, u} L₃}
  {R₁ : QEqv.{v, u} L₁} {R₂ : QEqv.{v, u} L₂} {R₃ : QEqv.{v, u} L₃}

/-- The compatibility of the quotienting relations has local character, for a relation of the underlying types that
is stable under restriction. -/
theorem QCompat.of_loc {r : QHet.{v, u} L₁ L₂}
    (hM : ∀ t k k' x x', r t k k' x x' → ∀ w (kw : K.le w t),
      r w (K.trans kw k) (K.trans kw k') (rs x kw) (rs x' kw))
    {t : K.P} {k : K.le t p₁} {k' : K.le t p₂}
    (H : Loc t (fun w kw => QCompat D₁ D₂ R₁ R₂ r w (K.trans kw k) (K.trans kw k'))) :
    QCompat D₁ D₂ R₁ R₂ r t k k' :=
  fun x y x' y' dx dy dx' dy' rx ry =>
    ⟨fun A => Loc.bind H (fun w kw G => (G w (K.refl w) (rs x kw) (rs y kw) (rs x' kw) (rs y' kw) (dx.res w kw)
        (dy.res w kw) (dx'.res w kw) (dy'.res w kw) (hM _ _ _ _ _ rx w kw) (hM _ _ _ _ _ ry w kw)).1
        (Loc.res A w kw)),
      fun A => Loc.bind H (fun w kw G => (G w (K.refl w) (rs x kw) (rs y kw) (rs x' kw) (rs y' kw) (dx.res w kw)
        (dy.res w kw) (dx'.res w kw) (dy'.res w kw) (hM _ _ _ _ _ rx w kw) (hM _ _ _ _ _ ry w kw)).2
        (Loc.res A w kw))⟩

/-- The relation of the trees of quotients is transitive at the stages below `q₀`, under the hypotheses of
`QRel.SR_trans`. -/
theorem QRel.NR_trans {ra₁₂ : QHet.{v, u} L₁ L₂} {ra₂₃ : QHet.{v, u} L₂ L₃} {ra₁₃ : QHet.{v, u} L₁ L₃} (q₀ : K.P)
    (hT : ∀ t (k₁ : K.le t p₁) (k₂ : K.le t p₂) (k₃ : K.le t p₃) x y z, K.le t q₀ →
      ra₁₂ t k₁ k₂ x y → ra₂₃ t k₂ k₃ y z → ra₁₃ t k₁ k₃ x z)
    (hM₁₂ : ∀ t k k' x x', ra₁₂ t k k' x x' → ∀ w (kw : K.le w t),
      ra₁₂ w (K.trans kw k) (K.trans kw k') (rs x kw) (rs x' kw))
    (hM₂₃ : ∀ t k k' x x', ra₂₃ t k k' x x' → ∀ w (kw : K.le w t),
      ra₂₃ w (K.trans kw k) (K.trans kw k') (rs x kw) (rs x' kw))
    (hTot : ∀ t (k₂ : K.le t p₂) (k₃ : K.le t p₃), K.le t q₀ → QTot D₂ D₃ ra₂₃ t k₂ k₃)
    (hC : ∀ t (k₂ : K.le t p₂) (k₃ : K.le t p₃), K.le t q₀ → QCompat D₂ D₃ R₂ R₃ ra₂₃ t k₂ k₃)
    {s₁ : K.P} {hs₁ : K.le s₁ p₁} (τ₁ : LE.{v, u} L₁ s₁ hs₁) {s₂ : K.P} {hs₂ : K.le s₂ p₂}
    (τ₂ : LE.{v, u} L₂ s₂ hs₂) {s₃ : K.P} {hs₃ : K.le s₃ p₃} (τ₃ : LE.{v, u} L₃ s₃ hs₃) (t : K.P)
    (k₁ : K.le t s₁) (k₂ : K.le t s₂) (k₃ : K.le t s₃) (hq : K.le t q₀)
    (A : LE.NR (QRel D₁ D₂ R₁ R₂ ra₁₂) τ₁ τ₂ t k₁ k₂) (B : LE.NR (QRel D₂ D₃ R₂ R₃ ra₂₃) τ₂ τ₃ t k₂ k₃) :
    LE.NR (QRel D₁ D₃ R₁ R₃ ra₁₃) τ₁ τ₃ t k₁ k₃ :=
  NR_trans_loc (E := fun t _ _ _ => K.le t q₀) (fun _ _ _ _ e _ ku => K.trans ku e)
    (fun _ _ _ _ _ _ _ e a b => QRel.comp (fun u ku x y z => hT u _ _ _ x y z (K.trans ku e)) hM₁₂ hM₂₃
      (fun u ku => hTot u _ _ (K.trans ku e)) (fun u ku => hC u _ _ (K.trans ku e)) a b)
    τ₂ τ₁ τ₃ t k₁ k₂ k₃ hq A B

/-- The relation of the trees of quotients is Euclidean at the stages below `q₀`, under the hypotheses of
`QRel.SR_euclid`. -/
theorem QRel.NR_euclid {ra₁₂ : QHet.{v, u} L₁ L₂} {ra₂₃ : QHet.{v, u} L₂ L₃} {ra₁₃ : QHet.{v, u} L₁ L₃} (q₀ : K.P)
    (hE : ∀ t (k₁ : K.le t p₁) (k₂ : K.le t p₂) (k₃ : K.le t p₃) x y z, K.le t q₀ →
      ra₁₂ t k₁ k₂ x y → ra₁₃ t k₁ k₃ x z → ra₂₃ t k₂ k₃ y z)
    (hM₁₂ : ∀ t k k' x x', ra₁₂ t k k' x x' → ∀ w (kw : K.le w t),
      ra₁₂ w (K.trans kw k) (K.trans kw k') (rs x kw) (rs x' kw))
    (hM₁₃ : ∀ t k k' x x', ra₁₃ t k k' x x' → ∀ w (kw : K.le w t),
      ra₁₃ w (K.trans kw k) (K.trans kw k') (rs x kw) (rs x' kw))
    (hTot : ∀ t (k₁ : K.le t p₁) (k₃ : K.le t p₃), K.le t q₀ → QTot D₁ D₃ ra₁₃ t k₁ k₃)
    (hC : ∀ t (k₁ : K.le t p₁) (k₃ : K.le t p₃), K.le t q₀ → QCompat D₁ D₃ R₁ R₃ ra₁₃ t k₁ k₃)
    {s₁ : K.P} {hs₁ : K.le s₁ p₁} (τ₁ : LE.{v, u} L₁ s₁ hs₁) {s₂ : K.P} {hs₂ : K.le s₂ p₂}
    (τ₂ : LE.{v, u} L₂ s₂ hs₂) {s₃ : K.P} {hs₃ : K.le s₃ p₃} (τ₃ : LE.{v, u} L₃ s₃ hs₃) (t : K.P)
    (k₁ : K.le t s₁) (k₂ : K.le t s₂) (k₃ : K.le t s₃) (hq : K.le t q₀)
    (A : LE.NR (QRel D₁ D₂ R₁ R₂ ra₁₂) τ₁ τ₂ t k₁ k₂) (B : LE.NR (QRel D₁ D₃ R₁ R₃ ra₁₃) τ₁ τ₃ t k₁ k₃) :
    LE.NR (QRel D₂ D₃ R₂ R₃ ra₂₃) τ₂ τ₃ t k₂ k₃ :=
  QRel.NR_trans (ra₁₂ := ra₁₂.conv) (ra₂₃ := ra₁₃) (ra₁₃ := ra₂₃) q₀
    (fun t k₂ k₁ k₃ y x z ht a b => hE t k₁ k₂ k₃ x y z ht a b)
    (fun t k₂ k₁ y x a w kw => hM₁₂ t k₁ k₂ x y a w kw) hM₁₃ hTot hC τ₂ τ₁ τ₃ t k₂ k₁ k₃ hq
    (LE.NR_mono_rel (fun t k₂ k₁ y x a => (QRel.symm_iff D₁ D₂ R₁ R₂ ra₁₂ t k₁ k₂ x y).1 a) τ₂ τ₁ t k₂ k₁
      (LE.NR_symm_mp τ₁ τ₂ t k₁ k₂ A)) B

end QuotAux

/-! ## The action on local elements of a map of elements that is defined below a stage

The action `LE.mapEl` of `Sheaf/Glue/Local.lean` takes a map of the elements at all stages. The cast between two codes
that are equal at a stage `q` gives a map of elements at the stages below `q` only, so the action is repeated here for
maps that are defined below `q`, with the relation of a tree and its image. -/

section LocalCast

variable {p p' : K.P} {L : ∀ q, K.le q p → Type (max v u)} {L' : ∀ q, K.le q p' → Type (max v u)}
  {E : QPred.{v, u} L} {Q : QHet.{v, u} L L} {q : K.P} (h : K.le q p) (h' : K.le q p')
  (f : ∀ s (k : K.le s q) (x : Sec.{v, u} L s (K.trans k h)), E s (K.trans k h) x →
    Sec.{v, u} L' s (K.trans k h'))

/-- The action on a tree at a stage below `q` that is an element of a map `f` of the elements at the stages below
`q`. -/
def mapElB : {s : K.P} → {hs : K.le s p} → (τ : LE.{v, u} L s hs) → LE.elN E Q τ → (k : K.le s q) →
    LE.{v, u} L' s (K.trans k h')
  | s, _, .ret x, e, k => .ret (f s k x e)
  | _, _, .gn C c, e, k => .gn C (fun u ku m => mapElB (c u ku m) (e.1 u ku m) (K.trans ku k))

/-- The action on a section of trees at a stage below `q` that is an element. -/
def mapElSB {s : K.P} (k : K.le s q) (z : Sec.{v, u} (LE.{v, u} L) s (K.trans k h)) (hz : LE.elS E Q z) :
    Sec.{v, u} (LE.{v, u} L') s (K.trans k h') :=
  fun u ku => mapElB h h' f (z u ku) (hz u ku).1 (K.trans ku k)

variable {E' : QPred.{v, u} L'} {Q₁₂ : QHet.{v, u} L L'} {Q' : QHet.{v, u} L' L'}
  (hf : ∀ s (k : K.le s q) x e u (ku : K.le u s),
    Q₁₂ u (K.trans ku (K.trans k h)) (K.trans ku (K.trans k h')) (rs x ku) (rs (f s k x e) ku))
  (hS : ∀ {s : K.P} {hs : K.le s p} (τ : LE.{v, u} L s hs) {s' : K.P} {hs' : K.le s' p} (τ' : LE.{v, u} L s' hs')
    (t : K.P) (kt : K.le t s) (kt' : K.le t s'), K.le t q → LE.NR Q τ τ' t kt kt' → LE.NR Q τ' τ t kt' kt)
  (hT : ∀ {s₁ : K.P} {hs₁ : K.le s₁ p} (τ₁ : LE.{v, u} L s₁ hs₁) {s₂ : K.P} {hs₂ : K.le s₂ p}
    (τ₂ : LE.{v, u} L s₂ hs₂) {s₃ : K.P} {hs₃ : K.le s₃ p'} (τ₃ : LE.{v, u} L' s₃ hs₃) (t : K.P)
    (k₁ : K.le t s₁) (k₂ : K.le t s₂) (k₃ : K.le t s₃), K.le t q → LE.NR Q τ₁ τ₂ t k₁ k₂ →
    LE.NR Q₁₂ τ₂ τ₃ t k₂ k₃ → LE.NR Q₁₂ τ₁ τ₃ t k₁ k₃)

include hf hS hT

/-- An element among the trees at a stage below `q` is related to its image. -/
theorem mapElB_NR : ∀ {s : K.P} {hs : K.le s p} (τ : LE.{v, u} L s hs) (e : LE.elN E Q τ) (k : K.le s q)
    (t : K.P) (kt : K.le t s), LE.NR Q₁₂ τ (mapElB h h' f τ e k) t kt kt := by
  intro s hs τ
  induction τ with
  | @ret s hs x =>
    intro e k t kt
    exact Loc.unit fun u ku => hf s k x e u (K.trans ku kt)
  | @gn s hs C c ih =>
    intro e k t kt
    refine Loc.unit (fun u ku w kw => ?_)
    have hw : K.le w q := K.trans kw (K.trans ku (K.trans kt k))
    exact ⟨fun m m' => hT _ _ _ w _ _ _ hw (e.2 u _ m w kw m') (ih w _ m' (e.1 w _ m') _ w (K.refl w)),
      fun m m' => hT _ _ _ w _ _ _ hw (hS _ _ w _ _ hw (e.2 u _ m' w kw m)) (ih u _ m' (e.1 u _ m') _ w kw)⟩

/-- An element among the sections of trees at a stage below `q` is related to its image. -/
theorem mapElSB_SR {s : K.P} (k : K.le s q) {z : Sec.{v, u} (LE.{v, u} L) s (K.trans k h)}
    (hz : LE.elS E Q z) : LE.SR Q₁₂ z (mapElSB h h' f k z hz) :=
  Loc.unit fun u ku t kt =>
    have ht : K.le t q := K.trans kt (K.trans ku k)
    ⟨hT _ _ _ t _ _ _ ht ((hz u ku).2 t kt) (mapElB_NR h h' f hf hS hT _ (hz t _).1 _ t (K.refl t)),
      hT _ _ _ t _ _ _ ht (hS _ _ t _ _ ht ((hz u ku).2 t kt)) (mapElB_NR h h' f hf hS hT _ (hz u ku).1 _ t kt)⟩

variable (hfE : ∀ s k x e, E' s (K.trans k h') (f s k x e))
  (hE : ∀ {s₁ : K.P} {hs₁ : K.le s₁ p} (τ₁ : LE.{v, u} L s₁ hs₁) {s₂ : K.P} {hs₂ : K.le s₂ p'}
    (τ₂ : LE.{v, u} L' s₂ hs₂) {s₃ : K.P} {hs₃ : K.le s₃ p'} (τ₃ : LE.{v, u} L' s₃ hs₃) (t : K.P)
    (k₁ : K.le t s₁) (k₂ : K.le t s₂) (k₃ : K.le t s₃), K.le t q → LE.NR Q₁₂ τ₁ τ₂ t k₁ k₂ →
    LE.NR Q₁₂ τ₁ τ₃ t k₁ k₃ → LE.NR Q' τ₂ τ₃ t k₂ k₃)

include hE

/-- The images of two related elements among the trees are related. -/
theorem mapElB_congr {s : K.P} {hs : K.le s p} (τ : LE.{v, u} L s hs) (e : LE.elN E Q τ) {s₂ : K.P}
    {hs₂ : K.le s₂ p} (τ₂ : LE.{v, u} L s₂ hs₂) (e₂ : LE.elN E Q τ₂) (k : K.le s q) (k₂ : K.le s₂ q) (t : K.P)
    (kt : K.le t s) (kt₂ : K.le t s₂) (H : LE.NR Q τ τ₂ t kt kt₂) :
    LE.NR Q' (mapElB h h' f τ e k) (mapElB h h' f τ₂ e₂ k₂) t kt kt₂ :=
  have hq : K.le t q := K.trans kt k
  hE _ _ _ t _ _ _ hq (mapElB_NR h h' f hf hS hT τ e k t kt)
    (hT _ _ _ t _ _ _ hq H (mapElB_NR h h' f hf hS hT τ₂ e₂ k₂ t kt₂))

include hfE

/-- The image of an element among the trees is an element. -/
theorem mapElB_el : ∀ {s : K.P} {hs : K.le s p} (τ : LE.{v, u} L s hs) (e : LE.elN E Q τ) (k : K.le s q),
    LE.elN E' Q' (mapElB h h' f τ e k) := by
  intro s hs τ
  induction τ with
  | @ret s hs x => exact fun e k => hfE s k x e
  | @gn s hs C c ih =>
    intro e k
    exact ⟨fun u ku m => ih u ku m (e.1 u ku m) _, fun u ku m w kw m' =>
      mapElB_congr h h' f hf hS hT hE _ (e.1 u _ m) _ (e.1 w _ m') _ _ w kw (K.refl w) (e.2 u ku m w kw m')⟩

/-- The image of an element among the sections of trees at a stage below `q` is an element. -/
theorem mapElSB_el {s : K.P} (k : K.le s q) {z : Sec.{v, u} (LE.{v, u} L) s (K.trans k h)}
    (hz : LE.elS E Q z) : LE.elS E' Q' (mapElSB h h' f k z hz) :=
  fun u ku => ⟨mapElB_el h h' f hf hS hT hfE hE _ (hz u ku).1 _, fun t kt =>
    mapElB_congr h h' f hf hS hT hE _ (hz u ku).1 _ (hz t _).1 _ _ t kt (K.refl t) ((hz u ku).2 t kt)⟩

end LocalCast

namespace Cd

/-! ## Coherent elements and the codes of the universe -/

/-- The raw element is coherent at every stage, hereditarily. -/
def el : {p : K.P} → {L : ∀ q, K.le q p → Type (max v u)} → Cd Bs p L → (q : K.P) → (h : K.le q p) →
    Sec.{v, u} L q h → Prop
  | _, _, .base t, q, h, x => Base.Strict.el t q h x
  | _, _, .pi _ a b, q, h, f => ∀ s (k : K.le s q),
      (∀ x d, el (b s (K.trans k h) x d) s (K.refl s) (f s k x d)) ∧
      ∀ t (kt : K.le t s) x x' d d', rel a a t (K.trans kt (K.trans k h)) (K.trans kt (K.trans k h)) (rs x kt) x' →
        rel (b s (K.trans k h) x d) (b t (K.trans kt (K.trans k h)) x' d') t kt (K.refl t)
          (rs (f s k x d) kt) (f t (K.trans kt k) x' d')
  | _, _, .sigma _ a b, q, h, z => ∀ s (k : K.le s q),
      el (b s (K.trans k h) (z s k).1 (z s k).2.1.down) s (K.refl s) (z s k).2.2 ∧
      ∀ t (kt : K.le t s),
        rel a a t (K.trans kt (K.trans k h)) (K.trans kt (K.trans k h)) (rs (z s k).1 kt) (z t (K.trans kt k)).1 ∧
        rel (b s (K.trans k h) (z s k).1 (z s k).2.1.down)
          (b t (K.trans kt (K.trans k h)) (z t (K.trans kt k)).1 (z t (K.trans kt k)).2.1.down) t kt (K.refl t)
          (rs (z s k).2.2 kt) (z t (K.trans kt k)).2.2
  | _, _, .prf G, q, h, _ => ∀ s (k : K.le s q), G s (K.trans k h)
  | _, _, .w _ a b _, q, h, z =>
    elS (fun t k k' => rel a a t k k')
      (fun s hs x d s' hs' x' d' t k k' => rel (b s hs x d) (b s' hs' x' d') t k k') q h z
  | _, _, .quot D a R, _, _, z => LE.elS (QHer D) (QRel D D R R (fun t k k' => rel a a t k k')) z
  | _, _, .glue C φ, q, h, x => ∀ s (k : K.le s q),
      (∀ m : C.C s (K.trans k h), el (φ s (K.trans k h) m) s (K.refl s) (x s k m)) ∧
      ∀ t (kt : K.le t s) (m : C.C s (K.trans k h)) (m' : C.C t (K.trans kt (K.trans k h))),
        rel (φ s (K.trans k h) m) (φ t (K.trans kt (K.trans k h)) m') t kt (K.refl t)
          (rs (x s k m) kt) (x t (K.trans kt k) m')

section Dep

variable {p : K.P} {L : ∀ q, K.le q p → Type (max v u)} {D : ∀ q (h : K.le q p), Sec.{v, u} L q h → Prop}
  {M : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h), D q h x → ∀ s, K.le s q → Type (max v u)}

/-- The family of a product or of a sum is coherent at every stage. -/
abbrev Coh (a : Cd Bs p L) (b : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h) (d : D q h x), Cd Bs q (M q h x d)) :
    Prop :=
  ∀ s (hs : K.le s p) x d t (kt : K.le t s) x' d',
    rel a a t (K.trans kt hs) (K.trans kt hs) (rs x kt) x' →
    eq (b s hs x d) (b t (K.trans kt hs) x' d') t kt (K.refl t)

/-- The positions of a W-type are total at related shapes, at every stage: every element of the code of positions
of a shape is related, on a cover, to an element of the code of positions of a shape that is related to it after
restriction. For the codes of the universe this follows from the cast (`Cd.w_ok`). -/
abbrev Tot (a : Cd Bs p L) (b : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h) (d : D q h x), Cd Bs q (M q h x d)) :
    Prop :=
  ∀ s (hs : K.le s p) (x : Sec.{v, u} L s hs) (d : D s hs x) s' (hs' : K.le s' p) (x' : Sec.{v, u} L s' hs')
    (d' : D s' hs' x') t (kt : K.le t s) (kt' : K.le t s'),
    rel a a t (K.trans kt hs) (K.trans kt' hs') (rs x kt) (rs x' kt') →
    ∀ y : Sec.{v, u} (M s hs x d) t kt, el (b s hs x d) t kt y → Loc t (fun w kw =>
      ∃ y' : Sec.{v, u} (M s' hs' x' d') w (K.trans kw kt'), el (b s' hs' x' d') w (K.trans kw kt') y' ∧
        rel (b s hs x d) (b s' hs' x' d') w (K.trans kw kt) (K.trans kw kt') (rs y kw) y')

end Dep

/-- The codes of the universe, hereditarily: a base code is equal to itself, the predicates `D` are the coherent
elements of the domains, the families are coherent at every stage, and the propositions of a code of proofs form a
closed sieve. For a W-type moreover `E` is the coherent elements of the codes of positions and the positions are
total at related shapes. For a quotient `D` is the coherent elements of the underlying code and the quotienting
relation is compatible with the relation of the underlying code: at related elements it holds on a cover together
(`QCompat`). The relations constrain a raw code only on a cover; the coherence here is at every stage. -/
def Ok : {p : K.P} → {L : ∀ q, K.le q p → Type (max v u)} → Cd Bs p L → Prop
  | p, _, .base t => ∀ q (h : K.le q p), Bs.e t t q h h
  | _, _, .pi D a b => Ok a ∧ (∀ q h x, D q h x ↔ el a q h x) ∧ (∀ q h x d, Ok (b q h x d)) ∧ Coh a b
  | _, _, .sigma D a b => Ok a ∧ (∀ q h x, D q h x ↔ el a q h x) ∧ (∀ q h x d, Ok (b q h x d)) ∧ Coh a b
  | p, _, .prf G => (∀ q (h : K.le q p), Loc q (fun s k => G s (K.trans k h)) → G q h) ∧
      ∀ q (h : K.le q p), G q h → ∀ s (k : K.le s q), G s (K.trans k h)
  | _, _, .w D a b E => Ok a ∧ (∀ q h x, D q h x ↔ el a q h x) ∧ (∀ q h x d, Ok (b q h x d)) ∧ Coh a b ∧
      (∀ q h x d s k y, E q h x d s k y ↔ el (b q h x d) s k y) ∧ Tot a b
  | p, _, .quot D a R => Ok a ∧ (∀ q h x, D q h x ↔ el a q h x) ∧
      ∀ t (k k' : K.le t p), QCompat D D R R (fun t k k' => rel a a t k k') t k k'
  | p, _, .glue C φ => (∀ q h m, Ok (φ q h m)) ∧
      ∀ s (hs : K.le s p) (m : C.C s hs) t (kt : K.le t s) (m' : C.C t (K.trans kt hs)),
        eq (φ s hs m) (φ t (K.trans kt hs) m') t kt (K.refl t)

section El

variable {p : K.P} {L : ∀ q, K.le q p → Type (max v u)}

/-- Coherent elements restrict. -/
theorem el_mono (c : Cd Bs p L) {q : K.P} {h : K.le q p} {x : Sec.{v, u} L q h} (H : el c q h x) (s : K.P)
    (k : K.le s q) : el c s (K.trans k h) (rs x k) := by
  cases c with
  | base t => exact Base.Strict.el_mono H s k
  | pi D a b => exact fun s' k' => H s' (K.trans k' k)
  | sigma D a b => exact fun s' k' => H s' (K.trans k' k)
  | prf G => exact fun s' k' => H s' (K.trans k' k)
  | w D a b E =>
    exact elS_mono (fun t k k' => rel a a t k k')
      (fun s hs x d s' hs' x' d' t k k' => rel (b s hs x d) (b s' hs' x' d') t k k') H s k
  | quot D a R => exact LE.elS_mono H k
  | glue C φ => exact fun s' k' => H s' (K.trans k' k)

/-- A coherent element is related to itself. -/
theorem el_rel (c : Cd Bs p L) {q : K.P} {h : K.le q p} {x : Sec.{v, u} L q h} (H : el c q h x) :
    rel c c q h h x x := by
  cases c with
  | base t => exact Base.Strict.el_rel H
  | pi D a b =>
    exact Loc.unit fun s k t kt =>
      ⟨fun x x' d d' r => (H s k).2 t kt x x' d d' r,
        fun x x' d d' r => rel_symm _ _ ((H s k).2 t kt x' x d' d (rel_symm _ _ r))⟩
  | sigma D a b =>
    exact Loc.unit fun s k t kt =>
      ⟨(H s k).2 t kt, rel_symm _ _ ((H s k).2 t kt).1, rel_symm _ _ ((H s k).2 t kt).2⟩
  | prf G => exact Loc.unit fun s k => ⟨H s k, H s k⟩
  | w D a b E =>
    exact elS_SR (fun t k k' => rel a a t k k')
      (fun s hs x d s' hs' x' d' t k k' => rel (b s hs x d) (b s' hs' x' d') t k k')
      (fun _ _ _ _ _ r => rel_symm _ _ r) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ r => rel_symm _ _ r) H
  | quot D a R =>
    exact LE.elS_SR (E := QHer D) (Q := QRel D D R R (fun t k k' => rel a a t k k'))
      (fun t k k' x y A => QRel.symm_self (ra := fun t k k' => rel a a t k k')
        (fun _ _ _ _ _ r => rel_symm a a r) t k k' x y A) H
  | glue C φ =>
    exact Loc.unit fun s k t kt =>
      ⟨fun m m' => (H s k).2 t kt m m', fun m m' => rel_symm _ _ ((H s k).2 t kt m' m)⟩

/-- Every element of the domain of a quotient is related to an element of the domain, at every stage: the domain is
the elements of the underlying code. -/
theorem quot_tot {D : ∀ q (h : K.le q p), Sec.{v, u} L q h → Prop} {a : Cd Bs p L}
    (hD : ∀ q h x, D q h x ↔ el a q h x) (t : K.P) (k k' : K.le t p) :
    QTot D D (fun t k k' => rel a a t k k') t k k' :=
  fun x d => Loc.unit fun w kw => ⟨rs x kw, d.res w kw, el_rel a ((hD _ _ _).1 (d w kw))⟩

end El

/-! ## The equality of two codes of the universe holds at every stage -/

section Dom

variable {p : K.P} {L : ∀ q, K.le q p → Type (max v u)} {D : ∀ q (h : K.le q p), Sec.{v, u} L q h → Prop}
  {a : Cd Bs p L}

theorem dom_mono (hD : ∀ q h x, D q h x ↔ el a q h x) {q : K.P} {h : K.le q p} {x : Sec.{v, u} L q h}
    (d : D q h x) {s : K.P} (k : K.le s q) : D s (K.trans k h) (rs x k) :=
  (hD _ _ _).2 (el_mono a ((hD _ _ _).1 d) s k)

theorem dom_rel (hD : ∀ q h x, D q h x ↔ el a q h x) {q : K.P} {h : K.le q p} {x : Sec.{v, u} L q h}
    (d : D q h x) : rel a a q h h x x :=
  el_rel a ((hD _ _ _).1 d)

/-- The codes of a coherent family at two arguments at any two stages are equal below both, where the restrictions
of the arguments are related. -/
theorem coh2 {M : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h), D q h x → ∀ s, K.le s q → Type (max v u)}
    {b : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h) (d : D q h x), Cd Bs q (M q h x d)}
    (hD : ∀ q h x, D q h x ↔ el a q h x) (hc : Coh a b) (s : K.P) (hs : K.le s p) (x : Sec.{v, u} L s hs)
    (d : D s hs x) (s' : K.P) (hs' : K.le s' p) (x' : Sec.{v, u} L s' hs') (d' : D s' hs' x') (t : K.P)
    (kt : K.le t s) (kt' : K.le t s')
    (r : rel a a t (K.trans kt hs) (K.trans kt' hs') (rs x kt) (rs x' kt')) :
    eq (b s hs x d) (b s' hs' x' d') t kt kt' :=
  eq_trans _ (b t (K.trans kt hs) (rs x kt) (dom_mono hD d kt)) _
    (hc s hs x d t kt (rs x kt) (dom_mono hD d kt) (rel_mono a a s _ _ x x (dom_rel hD d) t kt))
    (eq_trans _ (b t (K.trans kt' hs') (rs x' kt') (dom_mono hD d' kt')) _
      (hc t (K.trans kt hs) (rs x kt) (dom_mono hD d kt) t (K.refl t) (rs x' kt') (dom_mono hD d' kt') r)
      (eq_symm _ _ (hc s' hs' x' d' t kt' (rs x' kt') (dom_mono hD d' kt')
        (rel_mono a a s' _ _ x' x' (dom_rel hD d') t kt'))))

end Dom

/-- A code of the universe is equal to itself at every stage. -/
theorem ok_refl {p : K.P} {L : ∀ q, K.le q p → Type (max v u)} (c : Cd Bs p L) :
    Ok c → ∀ q (h : K.le q p), eq c c q h h := by
  induction c with
  | base t => exact fun o q h => o q h
  | pi D a b iha _ =>
    intro o q h
    exact Loc.unit fun s k => ⟨iha o.1 s _,
      fun t kt => ⟨fun x x' d d' r => o.2.2.2 s _ x d t kt x' d' r,
        fun x x' d d' r => eq_symm _ _ (o.2.2.2 s _ x' d' t kt x d (rel_symm _ _ r))⟩,
      fun x d => Loc.unit fun t kt => ⟨rs x kt, dom_mono o.2.1 d kt, rel_mono a a _ _ _ _ _ (dom_rel o.2.1 d) t kt⟩,
      fun x d => Loc.unit fun t kt => ⟨rs x kt, dom_mono o.2.1 d kt, rel_mono a a _ _ _ _ _ (dom_rel o.2.1 d) t kt⟩⟩
  | sigma D a b iha _ =>
    intro o q h
    exact Loc.unit fun s k => ⟨iha o.1 s _,
      fun t kt => ⟨fun x x' d d' r => o.2.2.2 s _ x d t kt x' d' r,
        fun x x' d d' r => eq_symm _ _ (o.2.2.2 s _ x' d' t kt x d (rel_symm _ _ r))⟩,
      fun x d => Loc.unit fun t kt => ⟨rs x kt, dom_mono o.2.1 d kt, rel_mono a a _ _ _ _ _ (dom_rel o.2.1 d) t kt⟩,
      fun x d => Loc.unit fun t kt => ⟨rs x kt, dom_mono o.2.1 d kt, rel_mono a a _ _ _ _ _ (dom_rel o.2.1 d) t kt⟩⟩
  | prf G => exact fun _ q h => Loc.unit fun s k => Iff.rfl
  | w D a b E iha _ =>
    intro o q h
    have hD := o.2.1
    have hE := o.2.2.2.2.1
    have tot := o.2.2.2.2.2
    exact Loc.unit fun t k => ⟨iha o.1 t _,
      fun s hs x d s' hs' x' d' kt kt' r => ⟨coh2 o.2.1 o.2.2.2.1 s hs x d s' hs' x' d' t kt kt' r,
        fun u ku ktu y e => Loc.mono (fun w kw ⟨y', hy', ry⟩ => ⟨y', (hE _ _ _ _ _ _ _).2 hy', ry⟩)
          (tot s hs x d s' hs' x' d' t kt kt' r (rs y ktu) (el_mono _ ((hE _ _ _ _ _ _ _).1 e) t ktu)),
        fun u ku ktu y' e' =>
          Loc.mono (fun w kw ⟨y, hy, ry⟩ => ⟨y, (hE _ _ _ _ _ _ _).2 hy, rel_symm _ _ ry⟩)
            (tot s' hs' x' d' s hs x d t kt' kt (rel_symm _ _ r) (rs y' ktu)
              (el_mono _ ((hE _ _ _ _ _ _ _).1 e') t ktu))⟩,
      fun s hs x d kt => Loc.unit fun w kw =>
        ⟨rs x (K.trans kw kt), dom_mono hD d _, rel_mono a a _ _ _ _ _ (dom_rel hD d) w _⟩,
      fun s hs x d kt => Loc.unit fun w kw =>
        ⟨rs x (K.trans kw kt), dom_mono hD d _, rel_mono a a _ _ _ _ _ (dom_rel hD d) w _⟩⟩
  | quot D a R iha =>
    intro o q h
    exact Loc.unit fun t k => ⟨iha o.1 t _, quot_tot o.2.1 t _ _,
      fun x d => Loc.unit fun w kw => ⟨rs x kw, d.res w kw, el_rel a ((o.2.1 _ _ _).1 (d w kw))⟩, o.2.2 t _ _⟩
  | glue C φ _ =>
    intro o q h
    exact Loc.unit fun s k t kt =>
      ⟨fun m m' => o.2 s _ m t kt m', fun m m' => eq_symm _ _ (o.2 s _ m' t kt m)⟩

section Strict

variable {p p' : K.P} {L : ∀ q, K.le q p → Type (max v u)} {L' : ∀ q, K.le q p' → Type (max v u)}
  {D : ∀ q (h : K.le q p), Sec.{v, u} L q h → Prop}
  {M : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h), D q h x → ∀ s, K.le s q → Type (max v u)}
  {D' : ∀ q (h : K.le q p'), Sec.{v, u} L' q h → Prop}
  {M' : ∀ q (h : K.le q p') (x : Sec.{v, u} L' q h), D' q h x → ∀ s, K.le s q → Type (max v u)}
  {a : Cd Bs p L} {b : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h) (d : D q h x), Cd Bs q (M q h x d)}
  {a' : Cd Bs p' L'} {b' : ∀ q (h : K.le q p') (x : Sec.{v, u} L' q h) (d : D' q h x), Cd Bs q (M' q h x d)}
  {q : K.P} {h : K.le q p} {h' : K.le q p'}

omit [Base.Strict Bs] in
/-- The domains of two equal products or sums are equal. -/
theorem eqB_dom (E : EqB a b a' b' q h h') : eq a a' q h h' :=
  eq_loc a a' q h h' (Loc.mono (fun _ _ H => H.1) E)

/-- The families of two equal products or sums of the universe are equal at every stage, at related arguments. -/
theorem eqB_strict (hD : ∀ q h x, D q h x ↔ el a q h x) (hc : Coh a b) (hD' : ∀ q h x, D' q h x ↔ el a' q h x)
    (hc' : Coh a' b') (E : EqB a b a' b' q h h') {s : K.P} (k : K.le s q) (x : Sec.{v, u} L s (K.trans k h))
    (x' : Sec.{v, u} L' s (K.trans k h')) (d : D s _ x) (d' : D' s _ x')
    (r : rel a a' s (K.trans k h) (K.trans k h') x x') :
    eq (b s _ x d) (b' s _ x' d') s (K.refl s) (K.refl s) := by
  refine eq_loc _ _ s _ _ (Loc.mono (fun u ku H => ?_) (Loc.res E s k))
  have e1 := (H.2.1 u (K.refl u)).1 (rs x ku) (rs x' ku) (dom_mono hD d ku) (dom_mono hD' d' ku)
    (rel_mono a a' s _ _ x x' r u ku)
  exact eq_trans _ _ _
    (eq_trans _ _ _ (hc s _ x d u ku (rs x ku) (dom_mono hD d ku) (rel_mono a a s _ _ x x (dom_rel hD d) u ku)) e1)
    (eq_symm _ _ (hc' s _ x' d' u ku (rs x' ku) (dom_mono hD' d' ku)
      (rel_mono a' a' s _ _ x' x' (dom_rel hD' d') u ku)))

end Strict

/-! ## A glued code of the universe and the codes of its family -/

/-- Every piece of a code of the universe is equal to the code. -/
theorem eq_piece {p : K.P} {L : ∀ q, K.le q p → Type (max v u)} (x : Cd Bs p L) :
    Ok x → ∀ s (ks : K.le s p) (α : Pc x s ks), eq (piece x s ks α).cd x s (piece x s ks α).le ks := by
  induction x with
  | base t => exact fun o s ks _ => o s ks
  | pi D a b _ _ => exact fun o s ks _ => ok_refl (.pi D a b) o s ks
  | sigma D a b _ _ => exact fun o s ks _ => ok_refl (.sigma D a b) o s ks
  | prf G => exact fun o s ks _ => ok_refl (.prf G) o s ks
  | w D a b E _ _ => exact fun o s ks _ => ok_refl (.w D a b E) o s ks
  | quot D a R _ => exact fun o s ks _ => ok_refl (.quot D a R) o s ks
  | glue C φ ih =>
    intro o s ks m
    refine (eq_pieces (φ s ks m) (.glue C φ) s (K.refl s) ks).2 (Loc.unit fun u ku t kt =>
      ⟨fun α β => eq_trans _ (φ s ks m) _ (eq_mono _ _ _ _ _ (ih s ks m (o.1 s ks m) u ku α) t kt)
          (o.2 s ks m t _ β),
        fun α β => eq_trans _ (φ s ks m) _ (ih s ks m (o.1 s ks m) t _ α)
          (eq_mono _ _ _ _ _ (o.2 s ks m u ku β) t kt)⟩)

section Glue

variable {p p' : K.P} {C : Cover K p} {L : ∀ q (h : K.le q p), C.C q h → ∀ s, K.le s q → Type (max v u)}
  {φ : ∀ q (h : K.le q p) (m : C.C q h), Cd Bs q (L q h m)} {L' : ∀ q, K.le q p' → Type (max v u)}
  {c : Cd Bs p' L'} {q : K.P} {h : K.le q p} {h' : K.le q p'}

/-- A glued code of the universe is equal to each code of its family, at the stage of that code. -/
theorem glue_amalg (o : Ok (.glue C φ)) (s : K.P) (hs : K.le s p) (m : C.C s hs) :
    eq (φ s hs m) (.glue C φ) s (K.refl s) hs :=
  eq_piece (.glue C φ) o s hs m

theorem eq_glue_elim (o : Ok (.glue C φ)) (E : eq (.glue C φ) c q h h') (s : K.P) (k : K.le s q)
    (m : C.C s (K.trans k h)) : eq (φ s _ m) c s (K.refl s) (K.trans k h') :=
  eq_trans _ _ _ (glue_amalg o s _ m) (eq_mono _ _ _ _ _ E s k)

/-- A code that is equal, on a cover, to every code of the family is equal to the glued code. -/
theorem eq_glue_intro (o : Ok (.glue C φ))
    (H : Loc q (fun s k => ∀ m : C.C s (K.trans k h), eq (φ s _ m) c s (K.refl s) (K.trans k h'))) :
    eq (.glue C φ) c q h h' :=
  eq_loc _ _ _ _ _ (Loc.mono (fun s _ Hs => Hs.2.elim fun m =>
    eq_trans _ _ _ (eq_symm _ _ (glue_amalg o s _ m)) (Hs.1 m)) (Loc.and H (Loc.cover C h)))

/-- Gluing is unique: a code equal to every code of the family is equal to the glued code. -/
theorem glue_unique (o : Ok (.glue C φ))
    (H : ∀ s (k : K.le s q) (m : C.C s (K.trans k h)), eq c (φ s _ m) s (K.trans k h') (K.refl s)) :
    eq c (.glue C φ) q h' h :=
  eq_symm _ _ (eq_glue_intro o (Loc.unit fun s k m => eq_symm _ _ (H s k m)))

end Glue

/-- Every piece of a coherent element is related to the element. -/
theorem rel_piece {p : K.P} {L : ∀ q, K.le q p → Type (max v u)} (x : Cd Bs p L) :
    Ok x → ∀ q (h : K.le q p) (e : Sec.{v, u} L q h), el x q h e → ∀ s (k : K.le s q)
      (α : Pc x s (K.trans k h)),
      rel (piece x s _ α).cd x s (piece x s _ α).le (K.trans k h) ((piece x s _ α).el (rs e k)) (rs e k) := by
  induction x with
  | base t => exact fun _ q h e H s k _ => rel_mono (.base t) (.base t) q h h e e (el_rel _ H) s k
  | pi D a b _ _ => exact fun _ q h e H s k _ => rel_mono (.pi D a b) (.pi D a b) q h h e e (el_rel _ H) s k
  | sigma D a b _ _ =>
    exact fun _ q h e H s k _ => rel_mono (.sigma D a b) (.sigma D a b) q h h e e (el_rel _ H) s k
  | prf G => exact fun _ q h e H s k _ => rel_mono (.prf G) (.prf G) q h h e e (el_rel _ H) s k
  | w D a b E _ _ =>
    exact fun _ q h e H s k _ => rel_mono (.w D a b E) (.w D a b E) q h h e e (el_rel _ H) s k
  | quot D a R _ =>
    exact fun _ q h e H s k _ => rel_mono (.quot D a R) (.quot D a R) q h h e e (el_rel _ H) s k
  | glue C φ ih =>
    intro o q h e H s k m
    refine (rel_pieces (φ s _ m) (.glue C φ) s (K.refl s) (K.trans k h) _ _).2 (Loc.unit fun u ku t kt =>
      ⟨fun α β => rel_trans _ (φ s _ m) _
          (eq_mono _ _ _ _ _ (eq_piece (φ s _ m) (o.1 _ _ _) u ku α) t kt) (o.2 s _ m t _ β)
          (rel_mono (piece (φ s _ m) u ku α).cd (φ s _ m) u _ _ _ _
            (ih s _ m (o.1 _ _ _) s (K.refl s) (e s k m) ((H s k).1 m) u ku α) t kt)
          ((H s k).2 t (K.trans kt ku) m β),
        fun α β => rel_trans _ (φ s _ m) _
          (eq_piece (φ s _ m) (o.1 _ _ _) t (K.trans kt ku) α) (eq_mono _ _ _ _ _ (o.2 s _ m u ku β) t kt)
          (ih s _ m (o.1 _ _ _) s (K.refl s) (e s k m) ((H s k).1 m) t (K.trans kt ku) α)
          (rel_mono (φ s _ m) (φ u _ β) u _ _ _ _ ((H s k).2 u ku m β) t kt)⟩)

section GlueEl

variable {p p' : K.P} {C : Cover K p} {L : ∀ q (h : K.le q p), C.C q h → ∀ s, K.le s q → Type (max v u)}
  {φ : ∀ q (h : K.le q p) (m : C.C q h), Cd Bs q (L q h m)} {L' : ∀ q, K.le q p' → Type (max v u)}
  {c : Cd Bs p' L'} {q : K.P} {h : K.le q p} {h' : K.le q p'}
  {e : Sec.{v, u} (fun q h => (m : C.C q h) → Sec.{v, u} (L q h m) q (K.refl q)) q h}

/-- A component of a coherent element of a glued code is related to the element. -/
theorem rel_glue_member (o : Ok (.glue C φ)) (He : el (.glue C φ) q h e) (s : K.P) (k : K.le s q)
    (m : C.C s (K.trans k h)) :
    rel (φ s _ m) (.glue C φ) s (K.refl s) (K.trans k h) (e s k m) (rs e k) :=
  rel_piece (.glue C φ) o q h e He s k m

/-- An element is related to a coherent element of a glued code when it is to its components, on a cover. -/
theorem rel_glue_intro (o : Ok (.glue C φ)) (E : eq (.glue C φ) c q h h') (He : el (.glue C φ) q h e)
    {y : Sec.{v, u} L' q h'}
    (H : Loc q (fun s k => ∀ m : C.C s (K.trans k h),
      rel (φ s _ m) c s (K.refl s) (K.trans k h') (e s k m) (rs y k))) :
    rel (.glue C φ) c q h h' e y :=
  rel_loc _ _ _ _ _ _ _ (Loc.mono (fun s k Hs => Hs.2.elim fun m =>
    rel_trans (.glue C φ) (φ s _ m) c (eq_symm _ _ (glue_amalg o s _ m)) (eq_glue_elim o E s k m)
      (rel_symm _ _ (rel_glue_member o He s k m)) (Hs.1 m)) (Loc.and H (Loc.cover C h)))

end GlueEl

/-! ## Amalgamations and casts -/

section Defs

variable {p p' : K.P} {L : ∀ q, K.le q p → Type (max v u)} {L' : ∀ q, K.le q p' → Type (max v u)}

/-- A family of elements over a cover is compatible. -/
abbrev Compat (c : Cd Bs p L) (q : K.P) (h : K.le q p) (V : Cover K q)
    (g : ∀ s (k : K.le s q), V.C s k → Sec.{v, u} L s (K.trans k h)) : Prop :=
  ∀ s (k : K.le s q) (m : V.C s k) t (kt : K.le t s) (m' : V.C t (K.trans kt k)),
    rel c c t (K.trans kt (K.trans k h)) (K.trans kt (K.trans k h)) (rs (g s k m) kt) (g t (K.trans kt k) m')

/-- An amalgamation of the compatible families of coherent elements of a code, at every stage. -/
abbrev Gl (c : Cd Bs p L) : Type (max v u) :=
  ∀ q (h : K.le q p) (V : Cover K q) (g : ∀ s (k : K.le s q), V.C s k → Sec.{v, u} L s (K.trans k h)),
    (∀ s k m, el c s (K.trans k h) (g s k m)) → Compat c q h V g →
    {y : Sec.{v, u} L q h // el c q h y ∧ ∀ s k m, rel c c s (K.trans k h) (K.trans k h) (g s k m) (rs y k)}

/-- A map of the coherent elements of `a` to those of `b`, at every stage below `q`, coherent with the relation. -/
abbrev Half (a : Cd Bs p L) (b : Cd Bs p' L') (q : K.P) (h : K.le q p) (h' : K.le q p') : Type (max v u) :=
  {f : ∀ s (k : K.le s q) (x : Sec.{v, u} L s (K.trans k h)), el a s (K.trans k h) x →
      Sec.{v, u} L' s (K.trans k h') //
    ∀ s k x hx, el b s (K.trans k h') (f s k x hx) ∧ rel a b s (K.trans k h) (K.trans k h') x (f s k x hx)}

/-- A cast between the coherent elements of two codes, in both directions. -/
abbrev CastSpec (a : Cd Bs p L) (b : Cd Bs p' L') (q : K.P) (h : K.le q p) (h' : K.le q p') : Type (max v u) :=
  Half a b q h h' × Half b a q h' h

/-- A map of elements from a map with its properties. -/
def Half.of {a : Cd Bs p L} {b : Cd Bs p' L'} {q : K.P} {h : K.le q p} {h' : K.le q p'}
    (F : ∀ s (k : K.le s q) (x : Sec.{v, u} L s (K.trans k h)), el a s (K.trans k h) x →
      {y : Sec.{v, u} L' s (K.trans k h') // el b s (K.trans k h') y ∧ rel a b s (K.trans k h) (K.trans k h') x y}) :
    Half a b q h h' :=
  ⟨fun s k x hx => (F s k x hx).1, fun s k x hx => (F s k x hx).2⟩

/-- Local candidates for the image of an element glue to an image: the amalgamation in the target. -/
def glueCands (a : Cd Bs p L) (b : Cd Bs p' L') (gb : Gl b) {q : K.P} {h : K.le q p} {h' : K.le q p'}
    (E : eq a b q h h') (x : Sec.{v, u} L q h) (V : Cover K q)
    (cand : ∀ u (k : K.le u q), V.C u k → Sec.{v, u} L' u (K.trans k h'))
    (hc : ∀ u k m, el b u (K.trans k h') (cand u k m) ∧
      rel a b u (K.trans k h) (K.trans k h') (rs x k) (cand u k m)) :
    {y : Sec.{v, u} L' q h' // el b q h' y ∧ rel a b q h h' x y} :=
  have cp : Compat b q h' V cand := fun s k m t kt m' =>
    (laws a b b).relE t (K.trans (K.trans kt k) h) (K.trans (K.trans kt k) h') (K.trans (K.trans kt k) h') _ _ _
      (eq_mono a b q h h' E t (K.trans kt k)) (eq_mono a b q h h' E t (K.trans kt k))
      (rel_mono a b s _ _ _ _ (hc s k m).2 t kt) (hc t _ m').2
  let y := gb q h' V cand (fun s k m => (hc s k m).1) cp
  ⟨y.1, y.2.1, rel_loc a b q h h' x y.1 (Loc.of_cover V fun s k m => Loc.unit fun t kt =>
    rel_mono a b s _ _ _ _ (rel_trans a b b (eq_mono a b q h h' E s k)
      (eq_right a b (eq_mono a b q h h' E s k)) (hc s k m).2 (y.2.2 s k m)) t kt)⟩

/-- Where the empty sieve covers, every code has an element: the amalgamation of the empty family. -/
def botElem (b : Cd Bs p' L') (gb : Gl b) {s : K.P} (hs : K.le s p') (H : Bot s) :
    {y : Sec.{v, u} L' s hs // el b s hs y} :=
  let y := gb s hs (Loc.toCover H) (fun u _ m => (m.2 u (K.refl u)).elim) (fun u _ m => (m.2 u (K.refl u)).elim)
    (fun u _ m => (m.2 u (K.refl u)).elim)
  ⟨y.1, y.2.1⟩

/-- The cast where the empty sieve covers. -/
def halfOfBot (a : Cd Bs p L) (b : Cd Bs p' L') (gb : Gl b) {q : K.P} {h : K.le q p} {h' : K.le q p'}
    (H : Bot q) : Half a b q h h' :=
  ⟨fun s k _ _ => (botElem b gb (K.trans k h') (Loc.res H s k)).1,
    fun s k _ _ => ⟨(botElem b gb (K.trans k h') (Loc.res H s k)).2, rel_of_bot a b s _ _ _ _ (Loc.res H s k)⟩⟩

end Defs

section GlueCast

variable {p p' : K.P} {C : Cover K p} {L : ∀ q (h : K.le q p), C.C q h → ∀ s, K.le s q → Type (max v u)}
  {φ : ∀ q (h : K.le q p) (m : C.C q h), Cd Bs q (L q h m)} {L' : ∀ q, K.le q p' → Type (max v u)}
  {q : K.P} {h : K.le q p} {h' : K.le q p'}

/-- The cast out of a glued code: the amalgamation in the target of the casts of the components. No member of the
cover is chosen. -/
def halfFromGlue (o : Ok (.glue C φ)) (c : Cd Bs p' L') (gc : Gl c) (E : eq (.glue C φ) c q h h')
    (cs : ∀ s (k : K.le s q) (m : C.C s (K.trans k h)), Half (φ s _ m) c s (K.refl s) (K.trans k h')) :
    Half (.glue C φ) c q h h' :=
  Half.of fun s k x hx =>
    glueCands (.glue C φ) c gc (eq_mono _ _ _ _ _ E s k) x (Cover.res (K.trans k h) C)
      (fun u ku m => (cs u (K.trans ku k) m).1 u (K.refl u) (x u ku m) ((hx u ku).1 m))
      (fun u ku m => ⟨((cs u (K.trans ku k) m).2 u (K.refl u) (x u ku m) ((hx u ku).1 m)).1,
        rel_trans (.glue C φ) (φ u _ m) c (eq_symm _ _ (glue_amalg o u _ m))
          (eq_glue_elim o E u (K.trans ku k) m) (rel_symm _ _ (rel_glue_member o hx u ku m))
          ((cs u (K.trans ku k) m).2 u (K.refl u) (x u ku m) ((hx u ku).1 m)).2⟩)

variable (o : Ok (.glue C φ)) (c : Cd Bs p' L') (E : eq c (.glue C φ) q h' h)
  (cs : ∀ s (k : K.le s q) (m : C.C s (K.trans k h)), Half c (φ s _ m) s (K.trans k h') (K.refl s))

/-- The map into a glued code: at every member, the cast to its code. -/
def toGlueMap (s : K.P) (k : K.le s q) (x : Sec.{v, u} L' s (K.trans k h')) (hx : el c s (K.trans k h') x) :
    Sec.{v, u} (fun q h => (m : C.C q h) → Sec.{v, u} (L q h m) q (K.refl q)) s (K.trans k h) :=
  fun u ku m => (cs u (K.trans ku k) m).1 u (K.refl u) (rs x ku) (el_mono c hx u ku)

include o E in
theorem toGlueMap_el (s : K.P) (k : K.le s q) (x : Sec.{v, u} L' s (K.trans k h'))
    (hx : el c s (K.trans k h') x) :
    el (.glue C φ) s (K.trans k h) (toGlueMap (h := h) (h' := h') c cs s k x hx) := by
  have ec : ∀ u (ku : K.le u q) (m : C.C u (K.trans ku h)), eq c (φ u _ m) u (K.trans ku h') (K.refl u) :=
    fun u ku m => eq_symm _ _ (eq_glue_elim o (eq_symm _ _ E) u ku m)
  exact fun u ku => ⟨fun m => ((cs u (K.trans ku k) m).2 u (K.refl u) _ _).1, fun t kt m m' =>
    (laws c (φ u _ m) (φ t _ m')).relE t _ _ _ _ _ _ (eq_mono _ _ _ _ _ (ec u (K.trans ku k) m) t kt)
      (ec t (K.trans kt (K.trans ku k)) m')
      (rel_mono c (φ u _ m) u _ _ _ _ ((cs u (K.trans ku k) m).2 u (K.refl u) _ _).2 t kt)
      ((cs t (K.trans kt (K.trans ku k)) m').2 t (K.refl t) _ _).2⟩

/-- The cast into a glued code. -/
def halfToGlue : Half c (.glue C φ) q h' h :=
  ⟨toGlueMap (h := h) (h' := h') c cs, fun s k x hx => ⟨toGlueMap_el o c E cs s k x hx,
    rel_symm _ _ (rel_glue_intro o (eq_symm _ _ (eq_mono _ _ _ _ _ E s k)) (toGlueMap_el o c E cs s k x hx)
      (Loc.unit fun u ku m => rel_symm _ _ ((cs u (K.trans ku k) m).2 u (K.refl u) _ _).2))⟩⟩

end GlueCast

section Formers

variable {p p' : K.P} {L : ∀ q, K.le q p → Type (max v u)} {L' : ∀ q, K.le q p' → Type (max v u)}
  {D : ∀ q (h : K.le q p), Sec.{v, u} L q h → Prop}
  {M : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h), D q h x → ∀ s, K.le s q → Type (max v u)}
  {D' : ∀ q (h : K.le q p'), Sec.{v, u} L' q h → Prop}
  {M' : ∀ q (h : K.le q p') (x : Sec.{v, u} L' q h), D' q h x → ∀ s, K.le s q → Type (max v u)}
  {a : Cd Bs p L} {b : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h) (d : D q h x), Cd Bs q (M q h x d)}
  {a' : Cd Bs p' L'} {b' : ∀ q (h : K.le q p') (x : Sec.{v, u} L' q h) (d : D' q h x), Cd Bs q (M' q h x d)}
  {q : K.P} {h : K.le q p} {h' : K.le q p'}
  (hD : ∀ q h x, D q h x ↔ el a q h x) (hc : Coh a b) (hD' : ∀ q h x, D' q h x ↔ el a' q h x) (hc' : Coh a' b')
  (E : EqB a b a' b' q h h')
  (cb : ∀ w (kw : K.le w q) x d x' d',
    eq (b w (K.trans kw h) x d) (b' w (K.trans kw h') x' d') w (K.refl w) (K.refl w) →
    Half (b w (K.trans kw h) x d) (b' w (K.trans kw h') x' d') w (K.refl w) (K.refl w))

/-- The argument of a function on the first domain for an argument of the second: its cast. -/
def piArg (ca : Half a' a q h' h) (w : K.P) (kw : K.le w q) (x' : Sec.{v, u} L' w (K.trans kw h'))
    (d' : D' w _ x') :
    {x : Sec.{v, u} L w (K.trans kw h) // D w _ x ∧ rel a a' w (K.trans kw h) (K.trans kw h') x x'} :=
  ⟨ca.1 w kw x' ((hD' _ _ _).1 d'), (hD _ _ _).2 (ca.2 w kw x' ((hD' _ _ _).1 d')).1,
    rel_symm _ _ (ca.2 w kw x' ((hD' _ _ _).1 d')).2⟩

/-- The cast on products: conjugation by the casts of the domain and of the codomains, stage by stage. -/
def piMap (ca : Half a' a q h' h) (s : K.P) (k : K.le s q)
    (f : Sec.{v, u} (fun q h => (x : Sec.{v, u} L q h) → (d : D q h x) → Sec.{v, u} (M q h x d) q (K.refl q)) s
      (K.trans k h))
    (hf : el (.pi D a b) s (K.trans k h) f) :
    Sec.{v, u} (fun q h => (x : Sec.{v, u} L' q h) → (d : D' q h x) → Sec.{v, u} (M' q h x d) q (K.refl q)) s
      (K.trans k h') :=
  fun w kw x' d' =>
    let A := piArg hD hD' ca w (K.trans kw k) x' d'
    (cb w (K.trans kw k) A.1 A.2.1 x' d' (eqB_strict hD hc hD' hc' E (K.trans kw k) A.1 x' A.2.1 d' A.2.2)).1
      w (K.refl w) (f w kw A.1 A.2.1) ((hf w kw).1 A.1 A.2.1)

theorem piMap_el (ca : Half a' a q h' h) (s : K.P) (k : K.le s q) f (hf : el (.pi D a b) s (K.trans k h) f) :
    el (.pi D' a' b') s (K.trans k h') (piMap hD hc hD' hc' E cb ca s k f hf) := by
  intro w kw
  have ea : ∀ t (kt : K.le t q), eq a a' t (K.trans kt h) (K.trans kt h') := fun t kt =>
    eq_mono a a' q h h' (eqB_dom E) t kt
  refine ⟨fun x' d' => ?_, fun t kt x' x'' d' d'' r => ?_⟩
  · exact ((cb w (K.trans kw k) _ _ x' d' _).2 w (K.refl w) _ _).1
  · let A := piArg hD hD' ca w (K.trans kw k) x' d'
    let A' := piArg hD hD' ca t (K.trans kt (K.trans kw k)) x'' d''
    have e₁ := eqB_strict hD hc hD' hc' E (K.trans kw k) A.1 x' A.2.1 d' A.2.2
    have e₂ := eqB_strict hD hc hD' hc' E (K.trans kt (K.trans kw k)) A'.1 x'' A'.2.1 d'' A'.2.2
    have s₁ := ((cb w (K.trans kw k) A.1 A.2.1 x' d' e₁).2 w (K.refl w) (f w kw A.1 A.2.1)
      ((hf w kw).1 A.1 A.2.1)).2
    have s₂ := ((cb t (K.trans kt (K.trans kw k)) A'.1 A'.2.1 x'' d'' e₂).2 t (K.refl t)
      (f t (K.trans kt kw) A'.1 A'.2.1) ((hf t (K.trans kt kw)).1 A'.1 A'.2.1)).2
    have et := ea t (K.trans kt (K.trans kw k))
    have raa : rel a a t _ _ (rs A.1 kt) A'.1 :=
      rel_trans a a' a et (eq_symm _ _ et)
        (rel_trans a a' a' et (eq_right _ _ et) (rel_mono a a' w _ _ _ _ A.2.2 t kt) r) (rel_symm _ _ A'.2.2)
    have e₃ := hc w _ A.1 A.2.1 t kt A'.1 A'.2.1 raa
    exact rel_trans _ (b w _ A.1 A.2.1) _ (eq_symm _ _ (eq_mono _ _ _ _ _ e₁ t kt)) (eq_trans _ _ _ e₃ e₂)
      (rel_symm _ _ (rel_mono _ _ _ _ _ _ _ s₁ t kt))
      (rel_trans _ (b t _ A'.1 A'.2.1) _ e₃ e₂ ((hf w kw).2 t kt A.1 A'.1 A.2.1 A'.2.1 raa) s₂)

theorem piMap_rel (ca : Half a' a q h' h) (s : K.P) (k : K.le s q) f (hf : el (.pi D a b) s (K.trans k h) f) :
    rel (.pi D a b) (.pi D' a' b') s (K.trans k h) (K.trans k h') f (piMap hD hc hD' hc' E cb ca s k f hf) := by
  have ea : ∀ t (kt : K.le t q), eq a a' t (K.trans kt h) (K.trans kt h') := fun t kt =>
    eq_mono a a' q h h' (eqB_dom E) t kt
  refine Loc.unit fun w kw t kt => ⟨fun x x' d d' r => ?_, fun x x' d d' r => ?_⟩
  · let A := piArg hD hD' ca t (K.trans kt (K.trans kw k)) x' d'
    have e₂ := eqB_strict hD hc hD' hc' E (K.trans kt (K.trans kw k)) A.1 x' A.2.1 d' A.2.2
    have s₂ := ((cb t (K.trans kt (K.trans kw k)) A.1 A.2.1 x' d' e₂).2 t (K.refl t)
      (f t (K.trans kt kw) A.1 A.2.1) ((hf t (K.trans kt kw)).1 A.1 A.2.1)).2
    have et := ea t (K.trans kt (K.trans kw k))
    have raa : rel a a t _ _ (rs x kt) A.1 := rel_trans a a' a et (eq_symm _ _ et) r (rel_symm _ _ A.2.2)
    exact rel_trans _ (b t _ A.1 A.2.1) _ (hc w _ x d t kt A.1 A.2.1 raa) e₂
      ((hf w kw).2 t kt x A.1 d A.2.1 raa) s₂
  · let A := piArg hD hD' ca w (K.trans kw k) x' d'
    have e₁ := eqB_strict hD hc hD' hc' E (K.trans kw k) A.1 x' A.2.1 d' A.2.2
    have s₁ := ((cb w (K.trans kw k) A.1 A.2.1 x' d' e₁).2 w (K.refl w) (f w kw A.1 A.2.1)
      ((hf w kw).1 A.1 A.2.1)).2
    have et := ea t (K.trans kt (K.trans kw k))
    have raa : rel a a t _ _ (rs A.1 kt) x :=
      rel_trans a a' a et (eq_symm _ _ et) (rel_mono a a' w _ _ _ _ A.2.2 t kt) (rel_symm _ _ r)
    exact rel_trans _ (b w _ A.1 A.2.1) _ (eq_symm _ _ (hc w _ A.1 A.2.1 t kt x d raa))
      (eq_mono _ _ _ _ _ e₁ t kt) (rel_symm _ _ ((hf w kw).2 t kt A.1 x A.2.1 d raa))
      (rel_mono _ _ _ _ _ _ _ s₁ t kt)

/-- The cast from a product to an equal product. -/
def halfPiPi (ca : Half a' a q h' h) : Half (.pi D a b) (.pi D' a' b') q h h' :=
  ⟨piMap hD hc hD' hc' E cb ca, fun s k f hf =>
    ⟨piMap_el hD hc hD' hc' E cb ca s k f hf, piMap_rel hD hc hD' hc' E cb ca s k f hf⟩⟩

/-- The cast on sums: componentwise, stage by stage. -/
def sigMap (ca : Half a a' q h h') (s : K.P) (k : K.le s q)
    (z : Sec.{v, u} (fun q h => (x : Sec.{v, u} L q h) × (d : PLift (D q h x)) ×
      Sec.{v, u} (M q h x d.down) q (K.refl q)) s (K.trans k h))
    (hz : el (.sigma D a b) s (K.trans k h) z) :
    Sec.{v, u} (fun q h => (x : Sec.{v, u} L' q h) × (d : PLift (D' q h x)) ×
      Sec.{v, u} (M' q h x d.down) q (K.refl q)) s (K.trans k h') :=
  fun w kw =>
    ⟨ca.1 w (K.trans kw k) (z w kw).1 ((hD _ _ _).1 (z w kw).2.1.down),
      ⟨(hD' _ _ _).2 (ca.2 w (K.trans kw k) (z w kw).1 ((hD _ _ _).1 (z w kw).2.1.down)).1⟩,
      (cb w (K.trans kw k) (z w kw).1 (z w kw).2.1.down _
        ((hD' _ _ _).2 (ca.2 w (K.trans kw k) (z w kw).1 ((hD _ _ _).1 (z w kw).2.1.down)).1)
        (eqB_strict hD hc hD' hc' E (K.trans kw k) (z w kw).1 _ (z w kw).2.1.down _
          (ca.2 w (K.trans kw k) (z w kw).1 ((hD _ _ _).1 (z w kw).2.1.down)).2)).1
        w (K.refl w) (z w kw).2.2 (hz w kw).1⟩

theorem sigMap_spec (ca : Half a a' q h h') (s : K.P) (k : K.le s q) z
    (hz : el (.sigma D a b) s (K.trans k h) z) :
    el (.sigma D' a' b') s (K.trans k h') (sigMap hD hc hD' hc' E cb ca s k z hz) ∧
      rel (.sigma D a b) (.sigma D' a' b') s (K.trans k h) (K.trans k h') z
        (sigMap hD hc hD' hc' E cb ca s k z hz) := by
  have ea : ∀ t (kt : K.le t q), eq a a' t (K.trans kt h) (K.trans kt h') := fun t kt =>
    eq_mono a a' q h h' (eqB_dom E) t kt
  -- the facts at one stage
  have F : ∀ w (kw : K.le w s),
      rel a a' w _ _ (z w kw).1 (sigMap hD hc hD' hc' E cb ca s k z hz w kw).1 ∧
      eq (b w _ (z w kw).1 (z w kw).2.1.down)
        (b' w _ (sigMap hD hc hD' hc' E cb ca s k z hz w kw).1
          (sigMap hD hc hD' hc' E cb ca s k z hz w kw).2.1.down) w (K.refl w) (K.refl w) ∧
      el (b' w _ (sigMap hD hc hD' hc' E cb ca s k z hz w kw).1
          (sigMap hD hc hD' hc' E cb ca s k z hz w kw).2.1.down) w (K.refl w)
        (sigMap hD hc hD' hc' E cb ca s k z hz w kw).2.2 ∧
      rel (b w _ (z w kw).1 (z w kw).2.1.down)
        (b' w _ (sigMap hD hc hD' hc' E cb ca s k z hz w kw).1
          (sigMap hD hc hD' hc' E cb ca s k z hz w kw).2.1.down) w (K.refl w) (K.refl w)
        (z w kw).2.2 (sigMap hD hc hD' hc' E cb ca s k z hz w kw).2.2 := fun w kw =>
    ⟨(ca.2 w (K.trans kw k) (z w kw).1 ((hD _ _ _).1 (z w kw).2.1.down)).2,
      eqB_strict hD hc hD' hc' E (K.trans kw k) (z w kw).1 _ (z w kw).2.1.down _
        (ca.2 w (K.trans kw k) (z w kw).1 ((hD _ _ _).1 (z w kw).2.1.down)).2,
      ((cb w (K.trans kw k) (z w kw).1 (z w kw).2.1.down _ _ _).2 w (K.refl w) (z w kw).2.2 (hz w kw).1).1,
      ((cb w (K.trans kw k) (z w kw).1 (z w kw).2.1.down _ _ _).2 w (K.refl w) (z w kw).2.2 (hz w kw).1).2⟩
  -- the facts at a stage and a later stage
  have G : ∀ w (kw : K.le w s) t (kt : K.le t w),
      (rel a' a' t _ _ (rs (sigMap hD hc hD' hc' E cb ca s k z hz w kw).1 kt)
          (sigMap hD hc hD' hc' E cb ca s k z hz t (K.trans kt kw)).1 ∧
        rel (b' w _ (sigMap hD hc hD' hc' E cb ca s k z hz w kw).1
            (sigMap hD hc hD' hc' E cb ca s k z hz w kw).2.1.down)
          (b' t _ (sigMap hD hc hD' hc' E cb ca s k z hz t (K.trans kt kw)).1
            (sigMap hD hc hD' hc' E cb ca s k z hz t (K.trans kt kw)).2.1.down) t kt (K.refl t)
          (rs (sigMap hD hc hD' hc' E cb ca s k z hz w kw).2.2 kt)
          (sigMap hD hc hD' hc' E cb ca s k z hz t (K.trans kt kw)).2.2) ∧
      (rel a a' t _ _ (rs (z w kw).1 kt) (sigMap hD hc hD' hc' E cb ca s k z hz t (K.trans kt kw)).1 ∧
        rel (b w _ (z w kw).1 (z w kw).2.1.down)
          (b' t _ (sigMap hD hc hD' hc' E cb ca s k z hz t (K.trans kt kw)).1
            (sigMap hD hc hD' hc' E cb ca s k z hz t (K.trans kt kw)).2.1.down) t kt (K.refl t)
          (rs (z w kw).2.2 kt) (sigMap hD hc hD' hc' E cb ca s k z hz t (K.trans kt kw)).2.2) ∧
      (rel a a' t _ _ (z t (K.trans kt kw)).1 (rs (sigMap hD hc hD' hc' E cb ca s k z hz w kw).1 kt) ∧
        rel (b t _ (z t (K.trans kt kw)).1 (z t (K.trans kt kw)).2.1.down)
          (b' w _ (sigMap hD hc hD' hc' E cb ca s k z hz w kw).1
            (sigMap hD hc hD' hc' E cb ca s k z hz w kw).2.1.down) t (K.refl t) kt
          (z t (K.trans kt kw)).2.2 (rs (sigMap hD hc hD' hc' E cb ca s k z hz w kw).2.2 kt)) := by
    intro w kw t kt
    have et := ea t (K.trans kt (K.trans kw k))
    obtain ⟨rw, ew, _, sw⟩ := F w kw
    obtain ⟨rt, e_t, _, st⟩ := F t (K.trans kt kw)
    obtain ⟨V₁, V₂⟩ := (hz w kw).2 t kt
    have rwt := rel_mono a a' w _ _ _ _ rw t kt
    have e₃ := hc w _ (z w kw).1 (z w kw).2.1.down t kt (z t (K.trans kt kw)).1 (z t (K.trans kt kw)).2.1.down V₁
    have ewt := eq_mono _ _ _ _ _ ew t kt
    have swt := rel_mono _ _ _ _ _ _ _ sw t kt
    have c1 := rel_trans _ (b t _ (z t (K.trans kt kw)).1 (z t (K.trans kt kw)).2.1.down) _ e₃ e_t V₂ st
    exact ⟨⟨rel_trans a' a a' (eq_symm _ _ et) et (rel_symm _ _ rwt)
          (rel_trans a a a' (eq_left _ _ et) et V₁ rt),
        rel_trans _ (b w _ (z w kw).1 (z w kw).2.1.down) _ (eq_symm _ _ ewt) (eq_trans _ _ _ e₃ e_t)
          (rel_symm _ _ swt) c1⟩,
      ⟨rel_trans a a a' (eq_left _ _ et) et V₁ rt, c1⟩,
      ⟨rel_trans a a a' (eq_left _ _ et) et (rel_symm _ _ V₁) rwt,
        rel_trans _ (b w _ (z w kw).1 (z w kw).2.1.down) _ (eq_symm _ _ e₃) ewt (rel_symm _ _ V₂) swt⟩⟩
  exact ⟨fun w kw => ⟨(F w kw).2.2.1, fun t kt => (G w kw t kt).1⟩,
    Loc.unit fun w kw t kt => ⟨(G w kw t kt).2.1, (G w kw t kt).2.2⟩⟩

/-- The cast from a sum to an equal sum. -/
def halfSigmaSigma (ca : Half a a' q h h') : Half (.sigma D a b) (.sigma D' a' b') q h h' :=
  ⟨sigMap hD hc hD' hc' E cb ca, fun s k z hz => sigMap_spec hD hc hD' hc' E cb ca s k z hz⟩

end Formers

/-! ## The cast of trees below a stage

The cast of `Sheaf/Glue/Tree.lean` takes a map of shapes at all stages. The cast between two codes that are equal at a
stage `q` gives a map of shapes at the stages below `q` only, so the cast of trees is repeated here for maps that are
defined below `q`. -/

section TreeCast

variable {p p' : K.P} {L : ∀ q, K.le q p → Type (max v u)} {D : ∀ q (h : K.le q p), Sec.{v, u} L q h → Prop}
  {M : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h), D q h x → ∀ s, K.le s q → Type (max v u)}
  {E : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h) (d : D q h x) s (k : K.le s q),
    Sec.{v, u} (M q h x d) s k → Prop}
  {L' : ∀ q, K.le q p' → Type (max v u)} {D' : ∀ q (h : K.le q p'), Sec.{v, u} L' q h → Prop}
  {M' : ∀ q (h : K.le q p') (x : Sec.{v, u} L' q h), D' q h x → ∀ s, K.le s q → Type (max v u)}
  {E' : ∀ q (h : K.le q p') (x : Sec.{v, u} L' q h) (d : D' q h x) s (k : K.le s q),
    Sec.{v, u} (M' q h x d) s k → Prop}
  {q : K.P} (h : K.le q p) (h' : K.le q p')
  (φ : ∀ s (k : K.le s q) (x : Sec.{v, u} L s (K.trans k h)), D s (K.trans k h) x →
    Sec.{v, u} L' s (K.trans k h'))
  (φD : ∀ s k x d, D' s (K.trans k h') (φ s k x d))
  (ψ : ∀ s (k : K.le s q) (x : Sec.{v, u} L s (K.trans k h)) (d : D s (K.trans k h) x) u (ku : K.le u s)
    (y' : Sec.{v, u} (M' s (K.trans k h') (φ s k x d) (φD s k x d)) u ku),
    E' s (K.trans k h') (φ s k x d) (φD s k x d) u ku y' → Sec.{v, u} (M s (K.trans k h) x d) u ku)
  (ψE : ∀ s k x d u ku y' e', E s (K.trans k h) x d u ku (ψ s k x d u ku y' e'))

/-- The cast of a tree at a stage below `q` along a map `φ` of the shapes at the stages below `q` and a map `ψ` of
the positions in the other direction. -/
def castTB : {s : K.P} → {hs : K.le s p} → Tr L D M E s hs → (k : K.le s q) → Tr L' D' M' E' s (K.trans k h')
  | s, _, .sup x d f, k => .sup (φ s k x d) (φD s k x d) (fun u ku y' e' =>
      castTB (f u ku (ψ s k x d u ku y' e') (ψE s k x d u ku y' e')) (K.trans ku k))
  | _, _, .gn C c, k => .gn C (fun u ku m => castTB (c u ku m) (K.trans ku k))

/-- The cast of a section of trees at a stage below `q`. -/
def castSB {s : K.P} (k : K.le s q) (z : Sec.{v, u} (Tr L D M E) s (K.trans k h)) :
    Sec.{v, u} (Tr L' D' M' E') s (K.trans k h') :=
  fun u ku => castTB h h' φ φD ψ ψE (z u ku) (K.trans ku k)

variable {RA : ShapeRel.{v, u} L L} {RB : PosRel.{v, u} M M} {RA' : ShapeRel.{v, u} L L'}
  {RB' : PosRel.{v, u} M M'} {RA'' : ShapeRel.{v, u} L' L'} {RB'' : PosRel.{v, u} M' M'}
  (hφ : ∀ s (k : K.le s q) x d u (ku : K.le u s),
    RA' u (K.trans ku (K.trans k h)) (K.trans ku (K.trans k h')) (rs x ku) (rs (φ s k x d) ku))
  (hψ : ∀ s (k : K.le s q) x d u (ku : K.le u s) y' e' w (kw : K.le w u),
    RB' s (K.trans k h) x d s (K.trans k h') (φ s k x d) (φD s k x d) w (K.trans kw ku) (K.trans kw ku)
      (rs (ψ s k x d u ku y' e') kw) (rs y' kw))
  (hBB : ∀ s (k : K.le s q) x d w (kw : K.le w s) (y₁ y₂ : Sec.{v, u} (M s (K.trans k h) x d) w kw)
      (y' : Sec.{v, u} (M' s (K.trans k h') (φ s k x d) (φD s k x d)) w kw),
    RB' s (K.trans k h) x d s (K.trans k h') (φ s k x d) (φD s k x d) w kw kw y₁ y' →
    RB' s (K.trans k h) x d s (K.trans k h') (φ s k x d) (φD s k x d) w kw kw y₂ y' →
    RB s (K.trans k h) x d s (K.trans k h) x d w kw kw y₁ y₂)
  (hS : ∀ {s : K.P} {hs : K.le s p} (τ : Tr L D M E s hs) {s' : K.P} {hs' : K.le s' p} (τ' : Tr L D M E s' hs')
    (t : K.P) (kt : K.le t s) (kt' : K.le t s'), K.le t q → NR RA RB τ τ' t kt kt' → NR RA RB τ' τ t kt' kt)
  (hT : ∀ {s₁ : K.P} {hs₁ : K.le s₁ p} (τ₁ : Tr L D M E s₁ hs₁) {s₂ : K.P} {hs₂ : K.le s₂ p}
    (τ₂ : Tr L D M E s₂ hs₂) {s₃ : K.P} {hs₃ : K.le s₃ p'} (τ₃ : Tr L' D' M' E' s₃ hs₃) (t : K.P)
    (k₁ : K.le t s₁) (k₂ : K.le t s₂) (k₃ : K.le t s₃), K.le t q → NR RA RB τ₁ τ₂ t k₁ k₂ →
    NR RA' RB' τ₂ τ₃ t k₂ k₃ → NR RA' RB' τ₁ τ₃ t k₁ k₃)

include hφ hψ hBB hS hT

/-- An element among the trees at a stage below `q` is related to its cast. -/
theorem castTB_NR : ∀ {s : K.P} {hs : K.le s p} (τ : Tr L D M E s hs), elN RA RB τ → ∀ (k : K.le s q) (t : K.P)
    (kt : K.le t s), NR RA' RB' τ (castTB h h' φ φD ψ ψE τ k) t kt kt := by
  intro s hs τ
  induction τ with
  | @sup s hs x d f ih =>
    intro hτ k t kt
    refine Loc.unit (fun u ku => ⟨hφ s k x d u _, fun w kw =>
      ⟨fun y y' e e' r => ?_, fun y y' e e' r => ?_⟩⟩)
    · have hw : K.le w q := K.trans kw (K.trans ku (K.trans kt k))
      have r1 := hBB s k x d w _ _ _ _ r (hψ s k x d w _ y' e' w (K.refl w))
      have n1 := hτ.2 u _ w kw y _ e (ψE s k x d w _ y' e') r1
      exact hT _ _ _ w _ _ _ hw n1 (ih w _ _ _ (hτ.1 w _ _ _) _ w (K.refl w))
    · have hw : K.le w q := K.trans kw (K.trans ku (K.trans kt k))
      have r1 := hBB s k x d w _ _ _ _ (hψ s k x d u _ y' e' w kw) r
      have n1 := hτ.2 u _ w kw _ y (ψE s k x d u _ y' e') e r1
      exact hT _ _ _ w _ _ _ hw (hS _ _ w _ _ hw n1) (ih u _ _ _ (hτ.1 u _ _ _) _ w kw)
  | @gn s hs C c ih =>
    intro hτ k t kt
    refine Loc.unit (fun u ku w kw => ?_)
    have hw : K.le w q := K.trans kw (K.trans ku (K.trans kt k))
    exact ⟨fun m m' => hT _ _ _ w _ _ _ hw (hτ.2 u _ w kw m m') (ih w _ m' (hτ.1 w _ m') _ w (K.refl w)),
      fun m m' => hT _ _ _ w _ _ _ hw (hS _ _ w _ _ hw (hτ.2 u _ w kw m' m))
        (ih u _ m' (hτ.1 u _ m') _ w kw)⟩

variable
  (hψ2 : ∀ s (k : K.le s q) x d u (ku : K.le u s) w (kw : K.le w u) y' y'' e' e'',
    RB'' s (K.trans k h') (φ s k x d) (φD s k x d) s (K.trans k h') (φ s k x d) (φD s k x d) w (K.trans kw ku)
      (K.trans kw ku) (rs y' kw) y'' →
    RB s (K.trans k h) x d s (K.trans k h) x d w (K.trans kw ku) (K.trans kw ku)
      (rs (ψ s k x d u ku y' e') kw) (ψ s k x d w (K.trans kw ku) y'' e''))
  (hE : ∀ {s₁ : K.P} {hs₁ : K.le s₁ p} (τ₁ : Tr L D M E s₁ hs₁) {s₂ : K.P} {hs₂ : K.le s₂ p'}
    (τ₂ : Tr L' D' M' E' s₂ hs₂) {s₃ : K.P} {hs₃ : K.le s₃ p'} (τ₃ : Tr L' D' M' E' s₃ hs₃) (t : K.P)
    (k₁ : K.le t s₁) (k₂ : K.le t s₂) (k₃ : K.le t s₃), K.le t q → NR RA' RB' τ₁ τ₂ t k₁ k₂ →
    NR RA' RB' τ₁ τ₃ t k₁ k₃ → NR RA'' RB'' τ₂ τ₃ t k₂ k₃)

include hE

/-- The casts of two related elements among the trees are related. -/
theorem castTB_congr {s : K.P} {hs : K.le s p} (τ : Tr L D M E s hs) (hτ : elN RA RB τ) {s₂ : K.P}
    {hs₂ : K.le s₂ p} (τ₂ : Tr L D M E s₂ hs₂) (hτ₂ : elN RA RB τ₂) (k : K.le s q) (k₂ : K.le s₂ q) (t : K.P)
    (kt : K.le t s) (kt₂ : K.le t s₂) (H : NR RA RB τ τ₂ t kt kt₂) :
    NR RA'' RB'' (castTB h h' φ φD ψ ψE τ k) (castTB h h' φ φD ψ ψE τ₂ k₂) t kt kt₂ :=
  have hq : K.le t q := K.trans kt k
  hE _ _ _ t _ _ _ hq (castTB_NR h h' φ φD ψ ψE hφ hψ hBB hS hT τ hτ k t kt)
    (hT _ _ _ t _ _ _ hq H (castTB_NR h h' φ φD ψ ψE hφ hψ hBB hS hT τ₂ hτ₂ k₂ t kt₂))

include hψ2

/-- The cast of an element among the trees is an element. -/
theorem castTB_el : ∀ {s : K.P} {hs : K.le s p} (τ : Tr L D M E s hs), elN RA RB τ → ∀ (k : K.le s q),
    elN RA'' RB'' (castTB h h' φ φD ψ ψE τ k) := by
  intro s hs τ
  induction τ with
  | @sup s hs x d f ih =>
    intro hτ k
    exact ⟨fun u ku y' e' => ih u ku _ _ (hτ.1 u ku _ _) _, fun u ku w kw y' y'' e' e'' r =>
      castTB_congr h h' φ φD ψ ψE hφ hψ hBB hS hT hE _ (hτ.1 u _ _ _) _ (hτ.1 w _ _ _) _ _ w kw (K.refl w)
        (hτ.2 u ku w kw _ _ _ _ (hψ2 s k x d u ku w kw y' y'' e' e'' r))⟩
  | @gn s hs C c ih =>
    intro hτ k
    exact ⟨fun u ku m => ih u ku m (hτ.1 u ku m) _, fun u ku w kw m m' =>
      castTB_congr h h' φ φD ψ ψE hφ hψ hBB hS hT hE _ (hτ.1 u _ m) _ (hτ.1 w _ m') _ _ w kw (K.refl w)
        (hτ.2 u ku w kw m m')⟩

omit hψ2 hE in
/-- An element among the sections of trees at a stage below `q` is related to its cast. -/
theorem castSB_SR {s : K.P} (k : K.le s q) {z : Sec.{v, u} (Tr L D M E) s (K.trans k h)}
    (hz : elS RA RB s (K.trans k h) z) : SR RA' RB' s (K.trans k h) (K.trans k h') z (castSB h h' φ φD ψ ψE k z) :=
  Loc.unit fun u ku t kt =>
    have ht : K.le t q := K.trans kt (K.trans ku k)
    ⟨hT _ _ _ t _ _ _ ht ((hz u ku).2 t kt)
        (castTB_NR h h' φ φD ψ ψE hφ hψ hBB hS hT _ (hz t _).1 _ t (K.refl t)),
      hT _ _ _ t _ _ _ ht (hS _ _ t _ _ ht ((hz u ku).2 t kt))
        (castTB_NR h h' φ φD ψ ψE hφ hψ hBB hS hT _ (hz u ku).1 _ t kt)⟩

/-- The cast of an element among the sections of trees at a stage below `q` is an element. -/
theorem castSB_el {s : K.P} (k : K.le s q) {z : Sec.{v, u} (Tr L D M E) s (K.trans k h)}
    (hz : elS RA RB s (K.trans k h) z) : elS RA'' RB'' s (K.trans k h') (castSB h h' φ φD ψ ψE k z) :=
  fun u ku => ⟨castTB_el h h' φ φD ψ ψE hφ hψ hBB hS hT hψ2 hE _ (hz u ku).1 _, fun t kt =>
    castTB_congr h h' φ φD ψ ψE hφ hψ hBB hS hT hE _ (hz u ku).1 _ (hz t _).1 _ _ t kt (K.refl t)
      ((hz u ku).2 t kt)⟩

end TreeCast

/-! ## W-types: the relation of trees, the amalgamation and the cast -/

section W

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

/-- The relation of the shapes of two W-types. -/
abbrev WA (a : Cd Bs p L) (a' : Cd Bs p' L') : ShapeRel.{v, u} L L' :=
  fun t k k' => rel a a' t k k'

/-- The relation of the positions of two W-types. -/
abbrev WB (b : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h) (d : D q h x), Cd Bs q (M q h x d))
    (b' : ∀ q (h : K.le q p') (x : Sec.{v, u} L' q h) (d : D' q h x), Cd Bs q (M' q h x d)) :
    PosRel.{v, u} M M' :=
  fun s hs x d s' hs' x' d' t k k' => rel (b s hs x d) (b' s' hs' x' d') t k k'

/-- The relation of the trees of a W-type of the universe is symmetric and transitive. -/
theorem w_per (o : Ok (.w D a b E)) (q₀ : K.P) : TrPer (E := E) (WA a a) (WB b b) q₀ :=
  TrPer.of_laws _ _ q₀ (fun _ _ _ _ _ r => rel_symm _ _ r) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ r => rel_symm _ _ r)
    (fun t k₁ _ _ _ _ _ _ r r' => rel_trans a a a (ok_refl a o.1 t k₁) (ok_refl a o.1 t k₁) r r')
    (fun s₁ hs₁ x₁ d₁ s₂ hs₂ x₂ d₂ s₃ hs₃ x₃ d₃ t k₁ k₂ k₃ y₁ y₂ y₃ _ A12 _ A13 B12 B13 =>
      (laws (b s₁ hs₁ x₁ d₁) (b s₂ hs₂ x₂ d₂) (b s₃ hs₃ x₃ d₃)).relE t k₁ k₂ k₃ y₁ y₂ y₃
        (coh2 o.2.1 o.2.2.2.1 _ _ _ _ _ _ _ _ t k₁ k₂ A12) (coh2 o.2.1 o.2.2.2.1 _ _ _ _ _ _ _ _ t k₁ k₃ A13)
        B12 B13)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ R w kw => rel_mono _ _ _ _ _ _ _ R w kw)
    (fun s₁ hs₁ x₁ d₁ s₂ hs₂ x₂ d₂ t k₁ k₂ _ A12 y₁ e₁ =>
      Loc.mono (fun _ _ ⟨y₂, hy, ry⟩ => ⟨y₂, (o.2.2.2.2.1 _ _ _ _ _ _ _).2 hy, ry⟩)
        (o.2.2.2.2.2 s₁ hs₁ x₁ d₁ s₂ hs₂ x₂ d₂ t k₁ k₂ A12 y₁ ((o.2.2.2.2.1 _ _ _ _ _ _ _).1 e₁)))

/-- The amalgamation in a W-type: at every stage, the gluing of the trees of the family. -/
def glW (o : Ok (.w D a b E)) : Gl (.w D a b E) :=
  fun q h V g he hc => ⟨glS (h := h) V g, glS_el (w_per o q) (K.refl q) V g he hc,
    fun s k m => glS_spec (w_per o q) (K.refl q) V g he hc s k m⟩

variable {q : K.P} {h : K.le q p} {h' : K.le q p'}

omit [Base.Strict Bs] in
/-- The codes of shapes of two equal W-types are equal. -/
theorem eqW_dom (e : EqWB a b E a' b' E' q h h') : eq a a' q h h' :=
  eq_loc a a' q h h' (Loc.mono (fun _ _ H => H.1) e)

omit [Base.Strict Bs] in
/-- The codes of positions of two equal W-types are equal at every stage below the stage of the equality, at two
shapes whose restrictions are related. -/
theorem eqW_at (e : EqWB a b E a' b' E' q h h') (s : K.P) (hs : K.le s p) (x : Sec.{v, u} L s hs) (d : D s hs x)
    (s' : K.P) (hs' : K.le s' p') (x' : Sec.{v, u} L' s' hs') (d' : D' s' hs' x') (t : K.P) (kt : K.le t s)
    (kt' : K.le t s') (ktq : K.le t q)
    (r : rel a a' t (K.trans kt hs) (K.trans kt' hs') (rs x kt) (rs x' kt')) :
    eq (b s hs x d) (b' s' hs' x' d') t kt kt' :=
  eq_loc _ _ t kt kt' (Loc.mono (fun u ku H => (H.2.1 s hs x d s' hs' x' d' (K.trans ku kt) (K.trans ku kt')
    (rel_mono a a' t _ _ _ _ r u ku)).1) (Loc.res e t ktq))

omit [Base.Strict Bs] in
/-- Every position of a shape of the first of two equal W-types is related, on a cover, to a position of a related
shape of the second. -/
theorem totW_at (e : EqWB a b E a' b' E' q h h') (s : K.P) (hs : K.le s p) (x : Sec.{v, u} L s hs) (d : D s hs x)
    (s' : K.P) (hs' : K.le s' p') (x' : Sec.{v, u} L' s' hs') (d' : D' s' hs' x') (t : K.P) (kt : K.le t s)
    (kt' : K.le t s') (ktq : K.le t q)
    (r : rel a a' t (K.trans kt hs) (K.trans kt' hs') (rs x kt) (rs x' kt'))
    (y : Sec.{v, u} (M s hs x d) t kt) (hy : E s hs x d t kt y) :
    Loc t (fun w kw => ∃ y' : Sec.{v, u} (M' s' hs' x' d') w (K.trans kw kt'), E' s' hs' x' d' w _ y' ∧
      rel (b s hs x d) (b' s' hs' x' d') w (K.trans kw kt) (K.trans kw kt') (rs y kw) y') :=
  Loc.bind (Loc.res e t ktq) fun u ku H =>
    ((H u (K.refl u)).2.1 s hs x d s' hs' x' d' (K.trans ku kt) (K.trans ku kt')
      (rel_mono a a' t _ _ _ _ r u ku)).2.1 t kt ku y hy

omit [Base.Strict Bs] in
/-- Every position of a shape of the second of two equal W-types is related, on a cover, to a position of a related
shape of the first. -/
theorem totW_at' (e : EqWB a b E a' b' E' q h h') (s : K.P) (hs : K.le s p) (x : Sec.{v, u} L s hs)
    (d : D s hs x) (s' : K.P) (hs' : K.le s' p') (x' : Sec.{v, u} L' s' hs') (d' : D' s' hs' x') (t : K.P)
    (kt : K.le t s) (kt' : K.le t s') (ktq : K.le t q)
    (r : rel a a' t (K.trans kt hs) (K.trans kt' hs') (rs x kt) (rs x' kt'))
    (y' : Sec.{v, u} (M' s' hs' x' d') t kt') (hy' : E' s' hs' x' d' t kt' y') :
    Loc t (fun w kw => ∃ y : Sec.{v, u} (M s hs x d) w (K.trans kw kt), E s hs x d w _ y ∧
      rel (b s hs x d) (b' s' hs' x' d') w (K.trans kw kt) (K.trans kw kt') y (rs y' kw)) :=
  Loc.bind (Loc.res e t ktq) fun u ku H =>
    ((H u (K.refl u)).2.1 s hs x d s' hs' x' d' (K.trans ku kt) (K.trans ku kt')
      (rel_mono a a' t _ _ _ _ r u ku)).2.2 t kt' ku y' hy'

/-- The relation of the trees of a W-type of the universe composes with the relation of its trees and the trees of
an equal W-type, below the stage of the equality. -/
theorem w_transL (o : Ok (.w D a b E)) (e : EqWB a b E a' b' E' q h h') :
    ∀ {s₁ : K.P} {hs₁ : K.le s₁ p} (τ₁ : Tr L D M E s₁ hs₁) {s₂ : K.P} {hs₂ : K.le s₂ p}
      (τ₂ : Tr L D M E s₂ hs₂) {s₃ : K.P} {hs₃ : K.le s₃ p'} (τ₃ : Tr L' D' M' E' s₃ hs₃) (t : K.P)
      (k₁ : K.le t s₁) (k₂ : K.le t s₂) (k₃ : K.le t s₃), K.le t q → NR (WA a a) (WB b b) τ₁ τ₂ t k₁ k₂ →
      NR (WA a a') (WB b b') τ₂ τ₃ t k₂ k₃ → NR (WA a a') (WB b b') τ₁ τ₃ t k₁ k₃ :=
  NR_trans (RA₁₂ := WA a a) (RA₂₃ := WA a a') (RA₁₃ := WA a a') (RB₁₂ := WB b b) (RB₂₃ := WB b b')
    (RB₁₃ := WB b b') q
    (fun t k₁ _ _ _ _ _ kt r r' =>
      rel_trans a a a' (ok_refl a o.1 t k₁) (eq_mono a a' q h h' (eqW_dom e) t kt) r r')
    (fun s₁ hs₁ x₁ d₁ s₂ hs₂ x₂ d₂ s₃ hs₃ x₃ d₃ t k₁ k₂ k₃ y₁ y₂ y₃ kt A12 _ A13 B12 B13 =>
      (laws (b s₁ hs₁ x₁ d₁) (b s₂ hs₂ x₂ d₂) (b' s₃ hs₃ x₃ d₃)).relE t k₁ k₂ k₃ y₁ y₂ y₃
        (coh2 o.2.1 o.2.2.2.1 _ _ _ _ _ _ _ _ t k₁ k₂ A12) (eqW_at e _ _ _ _ _ _ _ _ t k₁ k₃ kt A13) B12 B13)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ R w kw => rel_mono _ _ _ _ _ _ _ R w kw)
    (fun s₁ hs₁ x₁ d₁ s₂ hs₂ x₂ d₂ t k₁ k₂ _ A12 y₁ e₁ =>
      Loc.mono (fun _ _ ⟨y₂, hy, ry⟩ => ⟨y₂, (o.2.2.2.2.1 _ _ _ _ _ _ _).2 hy, ry⟩)
        (o.2.2.2.2.2 s₁ hs₁ x₁ d₁ s₂ hs₂ x₂ d₂ t k₁ k₂ A12 y₁ ((o.2.2.2.2.1 _ _ _ _ _ _ _).1 e₁)))

/-- The relation of the trees of two equal W-types is Euclidean below the stage of the equality: two trees of the
second that are related to one tree of the first are related. -/
theorem w_euclidR (o' : Ok (.w D' a' b' E')) (e : EqWB a b E a' b' E' q h h') :
    ∀ {s₁ : K.P} {hs₁ : K.le s₁ p} (τ₁ : Tr L D M E s₁ hs₁) {s₂ : K.P} {hs₂ : K.le s₂ p'}
      (τ₂ : Tr L' D' M' E' s₂ hs₂) {s₃ : K.P} {hs₃ : K.le s₃ p'} (τ₃ : Tr L' D' M' E' s₃ hs₃) (t : K.P)
      (k₁ : K.le t s₁) (k₂ : K.le t s₂) (k₃ : K.le t s₃), K.le t q → NR (WA a a') (WB b b') τ₁ τ₂ t k₁ k₂ →
      NR (WA a a') (WB b b') τ₁ τ₃ t k₁ k₃ → NR (WA a' a') (WB b' b') τ₂ τ₃ t k₂ k₃ :=
  NR_euclid (RA₁₂ := WA a a') (RA₂₃ := WA a' a') (RA₁₃ := WA a a') (RB₁₂ := WB b b') (RB₂₃ := WB b' b')
    (RB₁₃ := WB b b') q
    (fun t k₁ k₂ k₃ x y z kt r r' => (laws a a' a').relE t k₁ k₂ k₃ x y z
      (eq_mono a a' q h h' (eqW_dom e) t kt) (eq_mono a a' q h h' (eqW_dom e) t kt) r r')
    (fun s₁ hs₁ x₁ d₁ s₂ hs₂ x₂ d₂ s₃ hs₃ x₃ d₃ t k₁ k₂ k₃ y₁ y₂ y₃ kt A12 _ A23 B12 B23 =>
      (laws (b s₁ hs₁ x₁ d₁) (b' s₂ hs₂ x₂ d₂) (b' s₃ hs₃ x₃ d₃)).relT t k₁ k₂ k₃ y₁ y₂ y₃
        (eqW_at e _ _ _ _ _ _ _ _ t k₁ k₂ kt A12) (coh2 o'.2.1 o'.2.2.2.1 _ _ _ _ _ _ _ _ t k₂ k₃ A23) B12 B23)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ R w kw => rel_mono _ _ _ _ _ _ _ R w kw)
    (fun s₁ hs₁ x₁ d₁ s₂ hs₂ x₂ d₂ t k₁ k₂ kt A12 y₂ e₂ =>
      totW_at' e s₁ hs₁ x₁ d₁ s₂ hs₂ x₂ d₂ t k₁ k₂ kt A12 y₂ e₂)

variable (o : Ok (.w D a b E)) (o' : Ok (.w D' a' b' E')) (e : EqWB a b E a' b' E' q h h')
  (cb : ∀ w (kw : K.le w q) x d x' d',
    eq (b w (K.trans kw h) x d) (b' w (K.trans kw h') x' d') w (K.refl w) (K.refl w) →
    Half (b' w (K.trans kw h') x' d') (b w (K.trans kw h) x d) w (K.refl w) (K.refl w))
  (ca : Half a a' q h h')

/-- The image of a shape: its cast. -/
def wPhi (s : K.P) (k : K.le s q) (x : Sec.{v, u} L s (K.trans k h)) (d : D s (K.trans k h) x) :
    Sec.{v, u} L' s (K.trans k h') :=
  ca.1 s k x ((o.2.1 _ _ _).1 d)

include o' in
theorem wPhi_spec (s : K.P) (k : K.le s q) (x : Sec.{v, u} L s (K.trans k h)) (d : D s (K.trans k h) x) :
    D' s (K.trans k h') (wPhi o ca s k x d) ∧ rel a a' s (K.trans k h) (K.trans k h') x (wPhi o ca s k x d) :=
  ⟨(o'.2.1 _ _ _).2 (ca.2 s k x ((o.2.1 _ _ _).1 d)).1, (ca.2 s k x ((o.2.1 _ _ _).1 d)).2⟩

include e in
/-- The codes of positions at a shape and at its image are equal. -/
theorem wPhi_eq (s : K.P) (k : K.le s q) (x : Sec.{v, u} L s (K.trans k h)) (d : D s (K.trans k h) x) :
    eq (b s (K.trans k h) x d) (b' s (K.trans k h') (wPhi o ca s k x d) (wPhi_spec o o' ca s k x d).1) s
      (K.refl s) (K.refl s) :=
  eqW_at e _ _ x d _ _ _ _ s (K.refl s) (K.refl s) k (wPhi_spec o o' ca s k x d).2

/-- The position of a shape for a position of its image: its cast. -/
def wPsi (s : K.P) (k : K.le s q) (x : Sec.{v, u} L s (K.trans k h)) (d : D s (K.trans k h) x) (u : K.P)
    (ku : K.le u s)
    (y' : Sec.{v, u} (M' s (K.trans k h') (wPhi o ca s k x d) (wPhi_spec o o' ca s k x d).1) u ku)
    (e' : E' s (K.trans k h') (wPhi o ca s k x d) (wPhi_spec o o' ca s k x d).1 u ku y') :
    Sec.{v, u} (M s (K.trans k h) x d) u ku :=
  (cb s k x d _ _ (wPhi_eq o o' e ca s k x d)).1 u ku y' ((o'.2.2.2.2.1 _ _ _ _ _ _ _).1 e')

theorem wPsi_spec (s : K.P) (k : K.le s q) (x : Sec.{v, u} L s (K.trans k h)) (d : D s (K.trans k h) x)
    (u : K.P) (ku : K.le u s)
    (y' : Sec.{v, u} (M' s (K.trans k h') (wPhi o ca s k x d) (wPhi_spec o o' ca s k x d).1) u ku)
    (e' : E' s (K.trans k h') (wPhi o ca s k x d) (wPhi_spec o o' ca s k x d).1 u ku y') :
    E s (K.trans k h) x d u ku (wPsi o o' e cb ca s k x d u ku y' e') ∧
      rel (b' s (K.trans k h') (wPhi o ca s k x d) (wPhi_spec o o' ca s k x d).1) (b s (K.trans k h) x d) u ku ku
        y' (wPsi o o' e cb ca s k x d u ku y' e') :=
  ⟨(o.2.2.2.2.1 _ _ _ _ _ _ _).2
      ((cb s k x d _ _ (wPhi_eq o o' e ca s k x d)).2 u ku y' ((o'.2.2.2.2.1 _ _ _ _ _ _ _).1 e')).1,
    ((cb s k x d _ _ (wPhi_eq o o' e ca s k x d)).2 u ku y' ((o'.2.2.2.2.1 _ _ _ _ _ _ _).1 e')).2⟩

/-- The cast on trees: the shapes are cast, the positions are cast backwards, stage by stage. -/
def wMap (s : K.P) (k : K.le s q) (z : Sec.{v, u} (Tr L D M E) s (K.trans k h)) :
    Sec.{v, u} (Tr L' D' M' E') s (K.trans k h') :=
  castSB h h' (wPhi o ca) (fun s k x d => (wPhi_spec o o' ca s k x d).1) (wPsi o o' e cb ca)
    (fun s k x d u ku y' e' => (wPsi_spec o o' e cb ca s k x d u ku y' e').1) k z

theorem wMap_spec (s : K.P) (k : K.le s q) (z : Sec.{v, u} (Tr L D M E) s (K.trans k h))
    (hz : el (.w D a b E) s (K.trans k h) z) :
    el (.w D' a' b' E') s (K.trans k h') (wMap o o' e cb ca s k z) ∧
      rel (.w D a b E) (.w D' a' b' E') s (K.trans k h) (K.trans k h') z (wMap o o' e cb ca s k z) := by
  have hφ : ∀ s (k : K.le s q) (x : Sec.{v, u} L s (K.trans k h)) (d : D s (K.trans k h) x) u (ku : K.le u s),
      rel a a' u (K.trans ku (K.trans k h)) (K.trans ku (K.trans k h')) (rs x ku) (rs (wPhi o ca s k x d) ku) :=
    fun s k x d u ku => rel_mono a a' s _ _ _ _ (wPhi_spec o o' ca s k x d).2 u ku
  have hψ : ∀ s (k : K.le s q) (x : Sec.{v, u} L s (K.trans k h)) (d : D s (K.trans k h) x) u (ku : K.le u s)
      y' e' w (kw : K.le w u),
      rel (b s (K.trans k h) x d) (b' s (K.trans k h') (wPhi o ca s k x d) (wPhi_spec o o' ca s k x d).1) w
        (K.trans kw ku) (K.trans kw ku) (rs (wPsi o o' e cb ca s k x d u ku y' e') kw) (rs y' kw) :=
    fun s k x d u ku y' e' w kw =>
      rel_symm _ _ (rel_mono _ _ u _ _ _ _ (wPsi_spec o o' e cb ca s k x d u ku y' e').2 w kw)
  have hBB : ∀ s (k : K.le s q) (x : Sec.{v, u} L s (K.trans k h)) (d : D s (K.trans k h) x) w (kw : K.le w s)
      (y₁ y₂ : Sec.{v, u} (M s (K.trans k h) x d) w kw)
      (y' : Sec.{v, u} (M' s (K.trans k h') (wPhi o ca s k x d) (wPhi_spec o o' ca s k x d).1) w kw),
      rel (b s (K.trans k h) x d) (b' s (K.trans k h') (wPhi o ca s k x d) (wPhi_spec o o' ca s k x d).1) w kw kw
        y₁ y' →
      rel (b s (K.trans k h) x d) (b' s (K.trans k h') (wPhi o ca s k x d) (wPhi_spec o o' ca s k x d).1) w kw kw
        y₂ y' →
      rel (b s (K.trans k h) x d) (b s (K.trans k h) x d) w kw kw y₁ y₂ :=
    fun s k x d w kw y₁ y₂ y' r₁ r₂ =>
      rel_trans _ (b' s (K.trans k h') (wPhi o ca s k x d) (wPhi_spec o o' ca s k x d).1) _
        (eq_mono _ _ _ _ _ (wPhi_eq o o' e ca s k x d) w kw)
        (eq_symm _ _ (eq_mono _ _ _ _ _ (wPhi_eq o o' e ca s k x d) w kw)) r₁ (rel_symm _ _ r₂)
  have hψ2 : ∀ s (k : K.le s q) (x : Sec.{v, u} L s (K.trans k h)) (d : D s (K.trans k h) x) u (ku : K.le u s)
      w (kw : K.le w u) y' y'' e' e'',
      rel (b' s (K.trans k h') (wPhi o ca s k x d) (wPhi_spec o o' ca s k x d).1)
        (b' s (K.trans k h') (wPhi o ca s k x d) (wPhi_spec o o' ca s k x d).1) w (K.trans kw ku) (K.trans kw ku)
        (rs y' kw) y'' →
      rel (b s (K.trans k h) x d) (b s (K.trans k h) x d) w (K.trans kw ku) (K.trans kw ku)
        (rs (wPsi o o' e cb ca s k x d u ku y' e') kw) (wPsi o o' e cb ca s k x d w (K.trans kw ku) y'' e'') :=
    fun s k x d u ku w kw y' y'' e' e'' r =>
      have eB := eq_mono _ _ _ _ _ (wPhi_eq o o' e ca s k x d) w (K.trans kw ku)
      rel_trans _ (b' s (K.trans k h') (wPhi o ca s k x d) (wPhi_spec o o' ca s k x d).1) _ eB (eq_symm _ _ eB)
        (rel_trans _ (b' s (K.trans k h') (wPhi o ca s k x d) (wPhi_spec o o' ca s k x d).1) _ eB
          (eq_right _ _ eB)
          (rel_symm _ _ (rel_mono _ _ u _ _ _ _ (wPsi_spec o o' e cb ca s k x d u ku y' e').2 w kw)) r)
        (wPsi_spec o o' e cb ca s k x d w (K.trans kw ku) y'' e'').2
  exact ⟨castSB_el (RA := WA a a) (RB := WB b b) (RA' := WA a a') (RB' := WB b b') (RA'' := WA a' a')
      (RB'' := WB b' b') h h' _ _ _ _ hφ hψ hBB (w_per o q).symm (w_transL o e) hψ2 (w_euclidR o' e) k hz,
    castSB_SR (RA := WA a a) (RB := WB b b) (RA' := WA a a') (RB' := WB b b') h h' _ _ _ _ hφ hψ hBB
      (w_per o q).symm (w_transL o e) k hz⟩

/-- The cast from a W-type to an equal W-type. -/
def halfWW : Half (.w D a b E) (.w D' a' b' E') q h h' :=
  ⟨fun s k z _ => wMap o o' e cb ca s k z, fun s k z hz => wMap_spec o o' e cb ca s k z hz⟩

end W

/-! ## Quotients: the relation of local elements, the amalgamation and the cast -/

section Quot

variable {p p' : K.P} {L : ∀ q, K.le q p → Type (max v u)} {L' : ∀ q, K.le q p' → Type (max v u)}
  {D : ∀ q (h : K.le q p), Sec.{v, u} L q h → Prop}
  {R : ∀ q (h : K.le q p), Sec.{v, u} L q h → Sec.{v, u} L q h → Prop}
  {D' : ∀ q (h : K.le q p'), Sec.{v, u} L' q h → Prop}
  {R' : ∀ q (h : K.le q p'), Sec.{v, u} L' q h → Sec.{v, u} L' q h → Prop}
  {a : Cd Bs p L} {a' : Cd Bs p' L'}

/-- The relation of the raw elements of two quotients. -/
abbrev QQ (D : ∀ q (h : K.le q p), Sec.{v, u} L q h → Prop) (a : Cd Bs p L)
    (R : ∀ q (h : K.le q p), Sec.{v, u} L q h → Sec.{v, u} L q h → Prop)
    (D' : ∀ q (h : K.le q p'), Sec.{v, u} L' q h → Prop) (a' : Cd Bs p' L')
    (R' : ∀ q (h : K.le q p'), Sec.{v, u} L' q h → Sec.{v, u} L' q h → Prop) : QHet.{v, u} L L' :=
  QRel D D' R R' (fun t k k' => rel a a' t k k')

/-- The relation of the trees of a quotient of the universe is symmetric and transitive. -/
theorem quot_per (o : Ok (.quot D a R)) (q₀ : K.P) : NPer (QQ D a R D a R) q₀ :=
  QRel.nper q₀ (fun _ _ _ _ _ r => rel_symm a a r)
    (fun t k₁ _ _ _ _ _ _ r r' => rel_trans a a a (ok_refl a o.1 t k₁) (ok_refl a o.1 t k₁) r r')
    (fun _ _ _ _ _ r w kw => rel_mono a a _ _ _ _ _ r w kw)
    (fun t k k' _ => quot_tot o.2.1 t k k') (fun t k k' _ => o.2.2 t k k')

/-- The amalgamation in a quotient: at every stage, the gluing of the local elements of the family. -/
def glQuot (o : Ok (.quot D a R)) : Gl (.quot D a R) :=
  fun q h V g he hc => ⟨LE.glS (h := h) V g, QRel.glS_el (quot_per o q) (K.refl q) he hc,
    fun s k m => QRel.glS_spec (quot_per o q) (K.refl q) he hc s k m⟩

variable {q : K.P} {h : K.le q p} {h' : K.le q p'}

omit [Base.Strict Bs] in
/-- The underlying codes of two equal quotients are equal. -/
theorem eqQ_dom (e : EqQB D a R D' a' R' q h h') : eq a a' q h h' :=
  eq_loc a a' q h h' (Loc.mono (fun _ _ H => H.1) e)

omit [Base.Strict Bs] in
/-- The quotienting relations of two equal quotients are compatible at every stage below the stage of the
equality. -/
theorem eqQ_compat (e : EqQB D a R D' a' R' q h h') (t : K.P) (kt : K.le t q) (k : K.le t p) (k' : K.le t p') :
    QCompat D D' R R' (fun t k k' => rel a a' t k k') t k k' :=
  QCompat.of_loc (fun _ _ _ _ _ r w kw => rel_mono a a' _ _ _ _ _ r w kw)
    (Loc.mono (fun _ _ H => H.2.2.2) (Loc.res e t kt))

/-- The relation of the trees of a quotient of the universe composes with the relation of its trees and the trees of
an equal quotient, below the stage of the equality, when every element of the first domain is related to one of the
second. -/
theorem quot_transL (o : Ok (.quot D a R)) (e : EqQB D a R D' a' R' q h h')
    (tot : ∀ t, K.le t q → ∀ (k : K.le t p) (k' : K.le t p'), QTot D D' (fun t k k' => rel a a' t k k') t k k')
    {s₁ : K.P} {hs₁ : K.le s₁ p} (τ₁ : LE.{v, u} L s₁ hs₁) {s₂ : K.P} {hs₂ : K.le s₂ p}
    (τ₂ : LE.{v, u} L s₂ hs₂) {s₃ : K.P} {hs₃ : K.le s₃ p'} (τ₃ : LE.{v, u} L' s₃ hs₃) (t : K.P)
    (k₁ : K.le t s₁) (k₂ : K.le t s₂) (k₃ : K.le t s₃) (hq : K.le t q)
    (A : LE.NR (QQ D a R D a R) τ₁ τ₂ t k₁ k₂) (B : LE.NR (QQ D a R D' a' R') τ₂ τ₃ t k₂ k₃) :
    LE.NR (QQ D a R D' a' R') τ₁ τ₃ t k₁ k₃ :=
  QRel.NR_trans (ra₁₂ := fun t k k' => rel a a t k k') (ra₂₃ := fun t k k' => rel a a' t k k')
    (ra₁₃ := fun t k k' => rel a a' t k k') q
    (fun t k₁ _ _ _ _ _ kt r r' =>
      rel_trans a a a' (ok_refl a o.1 t k₁) (eq_mono a a' q h h' (eqQ_dom e) t kt) r r')
    (fun _ _ _ _ _ r w kw => rel_mono a a _ _ _ _ _ r w kw)
    (fun _ _ _ _ _ r w kw => rel_mono a a' _ _ _ _ _ r w kw)
    (fun t k₂ k₃ kt => tot t kt k₂ k₃) (fun t k₂ k₃ kt => eqQ_compat e t kt k₂ k₃) τ₁ τ₂ τ₃ t k₁ k₂ k₃ hq A B

omit [Base.Strict Bs] in
/-- The relation of the trees of two equal quotients is Euclidean below the stage of the equality: two trees of the
second that are related to one tree of the first are related. -/
theorem quot_euclidR (e : EqQB D a R D' a' R' q h h')
    (tot : ∀ t, K.le t q → ∀ (k : K.le t p) (k' : K.le t p'), QTot D D' (fun t k k' => rel a a' t k k') t k k')
    {s₁ : K.P} {hs₁ : K.le s₁ p} (τ₁ : LE.{v, u} L s₁ hs₁) {s₂ : K.P} {hs₂ : K.le s₂ p'}
    (τ₂ : LE.{v, u} L' s₂ hs₂) {s₃ : K.P} {hs₃ : K.le s₃ p'} (τ₃ : LE.{v, u} L' s₃ hs₃) (t : K.P)
    (k₁ : K.le t s₁) (k₂ : K.le t s₂) (k₃ : K.le t s₃) (hq : K.le t q)
    (A : LE.NR (QQ D a R D' a' R') τ₁ τ₂ t k₁ k₂) (B : LE.NR (QQ D a R D' a' R') τ₁ τ₃ t k₁ k₃) :
    LE.NR (QQ D' a' R' D' a' R') τ₂ τ₃ t k₂ k₃ :=
  QRel.NR_euclid (ra₁₂ := fun t k k' => rel a a' t k k') (ra₂₃ := fun t k k' => rel a' a' t k k')
    (ra₁₃ := fun t k k' => rel a a' t k k') q
    (fun t k₁ k₂ k₃ x y z kt r r' => (laws a a' a').relE t k₁ k₂ k₃ x y z
      (eq_mono a a' q h h' (eqQ_dom e) t kt) (eq_mono a a' q h h' (eqQ_dom e) t kt) r r')
    (fun _ _ _ _ _ r w kw => rel_mono a a' _ _ _ _ _ r w kw)
    (fun _ _ _ _ _ r w kw => rel_mono a a' _ _ _ _ _ r w kw)
    (fun t k₁ k₃ kt => tot t kt k₁ k₃) (fun t k₁ k₃ kt => eqQ_compat e t kt k₁ k₃) τ₁ τ₂ τ₃ t k₁ k₂ k₃ hq A B

variable (o : Ok (.quot D a R)) (o' : Ok (.quot D' a' R')) (e : EqQB D a R D' a' R' q h h')
  (ca : Half a a' q h h')

/-- The image of a raw element of the domain: its cast. -/
def qPhi (s : K.P) (k : K.le s q) (x : Sec.{v, u} L s (K.trans k h)) (d : QHer D s (K.trans k h) x) :
    Sec.{v, u} L' s (K.trans k h') :=
  ca.1 s k x ((o.2.1 _ _ _).1 (d s (K.refl s)))

include o' in
theorem qPhi_spec (s : K.P) (k : K.le s q) (x : Sec.{v, u} L s (K.trans k h)) (d : QHer D s (K.trans k h) x) :
    QHer D' s (K.trans k h') (qPhi o ca s k x d) ∧
      rel a a' s (K.trans k h) (K.trans k h') x (qPhi o ca s k x d) :=
  ⟨fun u ku => (o'.2.1 _ _ _).2 (el_mono a' (ca.2 s k x ((o.2.1 _ _ _).1 (d s (K.refl s)))).1 u ku),
    (ca.2 s k x ((o.2.1 _ _ _).1 (d s (K.refl s)))).2⟩

include o o' ca in
/-- Every element of the domain of the first of two equal quotients is related to an element of the domain of the
second, at every stage below the stage of the equality: its cast. -/
theorem quot_tot12 (t : K.P) (kt : K.le t q) (k : K.le t p) (k' : K.le t p') :
    QTot D D' (fun t k k' => rel a a' t k k') t k k' :=
  fun x d => Loc.unit fun w kw => ⟨rs (qPhi o ca t kt x d) kw, (qPhi_spec o o' ca t kt x d).1.res w kw,
    rel_mono a a' t _ _ _ _ (qPhi_spec o o' ca t kt x d).2 w kw⟩

/-- The cast on local elements: the raw elements at the leaves are cast, stage by stage. -/
def qMap (s : K.P) (k : K.le s q) (z : Sec.{v, u} (LE.{v, u} L) s (K.trans k h))
    (hz : el (.quot D a R) s (K.trans k h) z) : Sec.{v, u} (LE.{v, u} L') s (K.trans k h') :=
  mapElSB (E := QHer D) (Q := QQ D a R D a R) h h' (qPhi o ca) k z hz

include o' e in
theorem qMap_spec (s : K.P) (k : K.le s q) (z : Sec.{v, u} (LE.{v, u} L) s (K.trans k h))
    (hz : el (.quot D a R) s (K.trans k h) z) :
    el (.quot D' a' R') s (K.trans k h') (qMap o ca s k z hz) ∧
      rel (.quot D a R) (.quot D' a' R') s (K.trans k h) (K.trans k h') z (qMap o ca s k z hz) := by
  have hf : ∀ s (k : K.le s q) (x : Sec.{v, u} L s (K.trans k h)) (d : QHer D s (K.trans k h) x) u
      (ku : K.le u s), QQ D a R D' a' R' u (K.trans ku (K.trans k h)) (K.trans ku (K.trans k h')) (rs x ku)
        (rs (qPhi o ca s k x d) ku) :=
    fun s k x d u ku => ⟨rs x ku, rs (qPhi o ca s k x d) ku, .refl _, d.res u ku,
      (qPhi_spec o o' ca s k x d).1.res u ku, rel_mono a a' s _ _ _ _ (qPhi_spec o o' ca s k x d).2 u ku,
      .refl _⟩
  have tot := quot_tot12 o o' ca
  exact ⟨mapElSB_el (E' := QHer D') (Q₁₂ := QQ D a R D' a' R') (Q' := QQ D' a' R' D' a' R') h h' _ hf
      (quot_per o q).symm (quot_transL o e tot) (fun s k x d => (qPhi_spec o o' ca s k x d).1)
      (quot_euclidR e tot) k hz,
    mapElSB_SR (Q₁₂ := QQ D a R D' a' R') h h' _ hf (quot_per o q).symm (quot_transL o e tot) k hz⟩

/-- The cast from a quotient to an equal quotient. -/
def halfQQ : Half (.quot D a R) (.quot D' a' R') q h h' :=
  ⟨fun s k z hz => qMap o ca s k z hz, fun s k z hz => qMap_spec o o' e ca s k z hz⟩

end Quot

/-! ## The cast, given amalgamations

As on the one-point preorder, the cast out of a glued code needs the amalgamation of the target, and the amalgamation
of a sum needs the cast. The cast takes the amalgamations of all codes that occur (`HG`). -/

/-- An amalgamation for a code and for every code inside it. -/
def HG : {p : K.P} → {L : ∀ q, K.le q p → Type (max v u)} → Cd Bs p L → Type (max v u)
  | _, _, .base t => Gl (.base t)
  | _, _, .pi D a b => Gl (.pi D a b) × HG a × (∀ q h x d, HG (b q h x d))
  | _, _, .sigma D a b => Gl (.sigma D a b) × HG a × (∀ q h x d, HG (b q h x d))
  | _, _, .prf G => Gl (Cd.prf (Bs := Bs) G)
  | _, _, .w D a b E => Gl (.w D a b E) × HG a × (∀ q h x d, HG (b q h x d))
  | _, _, .quot D a R => Gl (.quot D a R) × HG a
  | _, _, .glue C φ => Gl (.glue C φ) × (∀ q h m, HG (φ q h m))

/-- The amalgamation of the code itself. -/
def HG.top : {p : K.P} → {L : ∀ q, K.le q p → Type (max v u)} → (c : Cd Bs p L) → HG c → Gl c
  | _, _, .base _, H => H
  | _, _, .pi _ _ _, H => H.1
  | _, _, .sigma _ _ _, H => H.1
  | _, _, .prf _, H => H
  | _, _, .w _ _ _ _, H => H.1
  | _, _, .quot _ _ _, H => H.1
  | _, _, .glue _ _, H => H.1

variable (S : Base.Amalg Bs)

/-- The cast between two base codes. -/
def halfBaseBase {p p' : K.P} (t : Bs.T p) (t' : Bs.T p') {q : K.P} {h : K.le q p} {h' : K.le q p'}
    (E : Bs.e t t' q h h') : Half (.base t) (.base t') q h h' :=
  ⟨fun s k x hx => S.cast t t' s _ _ (Bs.e_mono E s k) x hx,
    fun s _ x hx => ⟨S.cast_el t t' s _ _ _ x hx, S.cast_spec t t' s _ _ _ x hx⟩⟩

/-- The cast from a base code, by recursion on the second code. -/
def castBaseAux {p : K.P} (t : Bs.T p) (gt : Gl (Cd.base (Bs := Bs) t)) :
    {p' : K.P} → {L' : ∀ q, K.le q p' → Type (max v u)} → (c : Cd Bs p' L') → HG c → Ok c →
    (q : K.P) → (h : K.le q p) → (h' : K.le q p') → eq (.base t) c q h h' → CastSpec (.base t) c q h h'
  | _, _, .base t', _, _, _, _, _, e => (halfBaseBase S t t' e, halfBaseBase S t' t (Bs.e_symm e))
  | _, _, .pi _ _ _, H, _, _, _, _, e => (halfOfBot _ _ H.1 e, halfOfBot _ _ gt e)
  | _, _, .sigma _ _ _, H, _, _, _, _, e => (halfOfBot _ _ H.1 e, halfOfBot _ _ gt e)
  | _, _, .prf _, H, _, _, _, _, e => (halfOfBot _ _ H e, halfOfBot _ _ gt e)
  | _, _, .w _ _ _ _, H, _, _, _, _, e => (halfOfBot _ _ H.1 e, halfOfBot _ _ gt e)
  | _, _, .quot _ _ _, H, _, _, _, _, e => (halfOfBot _ _ H.1 e, halfOfBot _ _ gt e)
  | _, _, .glue _ ψ, H, o, _, h, _, e =>
    (halfToGlue o (.base t) e (fun s k m => (castBaseAux t gt (ψ s _ m) (H.2 s _ m) (o.1 s _ m) s (K.trans k h)
        (K.refl s) (eq_symm _ _ (eq_glue_elim o (eq_symm _ _ e) s k m))).1),
      halfFromGlue o (.base t) gt (eq_symm _ _ e) (fun s k m => (castBaseAux t gt (ψ s _ m) (H.2 s _ m)
        (o.1 s _ m) s (K.trans k h) (K.refl s) (eq_symm _ _ (eq_glue_elim o (eq_symm _ _ e) s k m))).2))

/-- The cast between two codes of proofs that are equal at a stage: the unique raw element. It is an element because
the two propositions are equivalent on a cover and the propositions of the target form a closed sieve. -/
def halfPrfPrf {p p' : K.P} (G : ∀ q, K.le q p → Prop) (G' : ∀ q, K.le q p' → Prop)
    (o' : Ok (Cd.prf (Bs := Bs) G')) {q : K.P} {h : K.le q p} {h' : K.le q p'}
    (E : eq (Cd.prf (Bs := Bs) G) (Cd.prf (Bs := Bs) G') q h h') :
    Half (Cd.prf (Bs := Bs) G) (Cd.prf (Bs := Bs) G') q h h' :=
  ⟨fun _ _ _ _ _ _ => PUnit.unit, fun s k _ hx =>
    have H : ∀ t (kt : K.le t s), G' t (K.trans kt (K.trans k h')) := fun t kt =>
      o'.1 t _ (Loc.mono (fun u ku H => H.1 (hx u (K.trans ku kt))) (Loc.res E t (K.trans kt k)))
    ⟨H, Loc.unit fun t kt => ⟨hx t kt, H t kt⟩⟩⟩

/-- The cast from a code of proofs, by recursion on the second code. -/
def castPrfAux {p : K.P} (G : ∀ q, K.le q p → Prop) (gt : Gl (Cd.prf (Bs := Bs) G))
    (og : Ok (Cd.prf (Bs := Bs) G)) :
    {p' : K.P} → {L' : ∀ q, K.le q p' → Type (max v u)} → (c : Cd Bs p' L') → HG c → Ok c →
    (q : K.P) → (h : K.le q p) → (h' : K.le q p') → eq (.prf G) c q h h' → CastSpec (.prf G) c q h h'
  | _, _, .base _, H, _, _, _, _, e => (halfOfBot _ _ H e, halfOfBot _ _ gt e)
  | _, _, .pi _ _ _, H, _, _, _, _, e => (halfOfBot _ _ H.1 e, halfOfBot _ _ gt e)
  | _, _, .sigma _ _ _, H, _, _, _, _, e => (halfOfBot _ _ H.1 e, halfOfBot _ _ gt e)
  | _, _, .prf G', _, o', _, _, _, e =>
    (halfPrfPrf G G' o' e, halfPrfPrf G' G og (eq_symm (Cd.prf (Bs := Bs) G) (Cd.prf (Bs := Bs) G') e))
  | _, _, .w _ _ _ _, H, _, _, _, _, e => (halfOfBot _ _ H.1 e, halfOfBot _ _ gt e)
  | _, _, .quot _ _ _, H, _, _, _, _, e => (halfOfBot _ _ H.1 e, halfOfBot _ _ gt e)
  | _, _, .glue _ ψ, H, o, _, h, _, e =>
    (halfToGlue o (.prf G) e (fun s k m => (castPrfAux G gt og (ψ s _ m) (H.2 s _ m) (o.1 s _ m) s (K.trans k h)
        (K.refl s) (eq_symm _ _ (eq_glue_elim o (eq_symm _ _ e) s k m))).1),
      halfFromGlue o (.prf G) gt (eq_symm _ _ e) (fun s k m => (castPrfAux G gt og (ψ s _ m) (H.2 s _ m)
        (o.1 s _ m) s (K.trans k h) (K.refl s) (eq_symm _ _ (eq_glue_elim o (eq_symm _ _ e) s k m))).2))

section Aux

variable {p : K.P} {L : ∀ q, K.le q p → Type (max v u)} {D : ∀ q (h : K.le q p), Sec.{v, u} L q h → Prop}
  {M : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h), D q h x → ∀ s, K.le s q → Type (max v u)}
  {a₁ : Cd Bs p L} {b₁ : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h) (d : D q h x), Cd Bs q (M q h x d)}
  (hD : ∀ q h x, D q h x ↔ el a₁ q h x) (hc : Coh a₁ b₁)
  (ca : {p' : K.P} → {L' : ∀ q, K.le q p' → Type (max v u)} → (a' : Cd Bs p' L') → HG a' → Ok a' →
    (q : K.P) → (h : K.le q p) → (h' : K.le q p') → eq a₁ a' q h h' → CastSpec a₁ a' q h h')
  (cb : (w : K.P) → (hw : K.le w p) → (x : Sec.{v, u} L w hw) → (d : D w hw x) → {p' : K.P} →
    {L' : ∀ q, K.le q p' → Type (max v u)} → (c' : Cd Bs p' L') → HG c' → Ok c' →
    (q : K.P) → (h : K.le q w) → (h' : K.le q p') → eq (b₁ w hw x d) c' q h h' →
    CastSpec (b₁ w hw x d) c' q h h')

/-- The cast from a product, by recursion on the second code. -/
def castPiAux (ga : Gl (.pi D a₁ b₁)) :
    {p' : K.P} → {L' : ∀ q, K.le q p' → Type (max v u)} → (c : Cd Bs p' L') → HG c → Ok c →
    (q : K.P) → (h : K.le q p) → (h' : K.le q p') → eq (.pi D a₁ b₁) c q h h' →
    CastSpec (.pi D a₁ b₁) c q h h'
  | _, _, .base _, H, _, _, _, _, e => (halfOfBot _ _ H e, halfOfBot _ _ ga e)
  | _, _, .pi D' a' b', H, o, q, h, h', e =>
    (halfPiPi hD hc o.2.1 o.2.2.2 e
        (fun w _ x d x' d' e' => (cb w _ x d (b' w _ x' d') (H.2.2 w _ x' d') (o.2.2.1 w _ x' d') w (K.refl w)
          (K.refl w) e').1)
        (ca a' H.2.1 o.1 q h h' (eqB_dom e)).2,
      halfPiPi o.2.1 o.2.2.2 hD hc (eq_symm (.pi D a₁ b₁) (.pi D' a' b') e)
        (fun w _ x' d' x d e' => (cb w _ x d (b' w _ x' d') (H.2.2 w _ x' d') (o.2.2.1 w _ x' d') w (K.refl w)
          (K.refl w) (eq_symm _ _ e')).2)
        (ca a' H.2.1 o.1 q h h' (eqB_dom e)).1)
  | _, _, .sigma _ _ _, H, _, _, _, _, e => (halfOfBot _ _ H.1 e, halfOfBot _ _ ga e)
  | _, _, .prf _, H, _, _, _, _, e => (halfOfBot _ _ H e, halfOfBot _ _ ga e)
  | _, _, .w _ _ _ _, H, _, _, _, _, e => (halfOfBot _ _ H.1 e, halfOfBot _ _ ga e)
  | _, _, .quot _ _ _, H, _, _, _, _, e => (halfOfBot _ _ H.1 e, halfOfBot _ _ ga e)
  | _, _, .glue _ ψ, H, o, _, h, _, e =>
    (halfToGlue o (.pi D a₁ b₁) e (fun s k m => (castPiAux ga (ψ s _ m) (H.2 s _ m) (o.1 s _ m) s (K.trans k h)
        (K.refl s) (eq_symm _ _ (eq_glue_elim o (eq_symm _ _ e) s k m))).1),
      halfFromGlue o (.pi D a₁ b₁) ga (eq_symm _ _ e) (fun s k m => (castPiAux ga (ψ s _ m) (H.2 s _ m)
        (o.1 s _ m) s (K.trans k h) (K.refl s) (eq_symm _ _ (eq_glue_elim o (eq_symm _ _ e) s k m))).2))

/-- The cast from a sum, by recursion on the second code. -/
def castSigmaAux (ga : Gl (.sigma D a₁ b₁)) :
    {p' : K.P} → {L' : ∀ q, K.le q p' → Type (max v u)} → (c : Cd Bs p' L') → HG c → Ok c →
    (q : K.P) → (h : K.le q p) → (h' : K.le q p') → eq (.sigma D a₁ b₁) c q h h' →
    CastSpec (.sigma D a₁ b₁) c q h h'
  | _, _, .base _, H, _, _, _, _, e => (halfOfBot _ _ H e, halfOfBot _ _ ga e)
  | _, _, .pi _ _ _, H, _, _, _, _, e => (halfOfBot _ _ H.1 e, halfOfBot _ _ ga e)
  | _, _, .sigma D' a' b', H, o, q, h, h', e =>
    (halfSigmaSigma hD hc o.2.1 o.2.2.2 e
        (fun w _ x d x' d' e' => (cb w _ x d (b' w _ x' d') (H.2.2 w _ x' d') (o.2.2.1 w _ x' d') w (K.refl w)
          (K.refl w) e').1)
        (ca a' H.2.1 o.1 q h h' (eqB_dom e)).1,
      halfSigmaSigma o.2.1 o.2.2.2 hD hc (eq_symm (.sigma D a₁ b₁) (.sigma D' a' b') e)
        (fun w _ x' d' x d e' => (cb w _ x d (b' w _ x' d') (H.2.2 w _ x' d') (o.2.2.1 w _ x' d') w (K.refl w)
          (K.refl w) (eq_symm _ _ e')).2)
        (ca a' H.2.1 o.1 q h h' (eqB_dom e)).2)
  | _, _, .prf _, H, _, _, _, _, e => (halfOfBot _ _ H e, halfOfBot _ _ ga e)
  | _, _, .w _ _ _ _, H, _, _, _, _, e => (halfOfBot _ _ H.1 e, halfOfBot _ _ ga e)
  | _, _, .quot _ _ _, H, _, _, _, _, e => (halfOfBot _ _ H.1 e, halfOfBot _ _ ga e)
  | _, _, .glue _ ψ, H, o, _, h, _, e =>
    (halfToGlue o (.sigma D a₁ b₁) e (fun s k m => (castSigmaAux ga (ψ s _ m) (H.2 s _ m) (o.1 s _ m) s
        (K.trans k h) (K.refl s) (eq_symm _ _ (eq_glue_elim o (eq_symm _ _ e) s k m))).1),
      halfFromGlue o (.sigma D a₁ b₁) ga (eq_symm _ _ e) (fun s k m => (castSigmaAux ga (ψ s _ m) (H.2 s _ m)
        (o.1 s _ m) s (K.trans k h) (K.refl s) (eq_symm _ _ (eq_glue_elim o (eq_symm _ _ e) s k m))).2))

end Aux

section AuxW

variable {p : K.P} {L : ∀ q, K.le q p → Type (max v u)} {D : ∀ q (h : K.le q p), Sec.{v, u} L q h → Prop}
  {M : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h), D q h x → ∀ s, K.le s q → Type (max v u)}
  {E : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h) (d : D q h x) s (k : K.le s q),
    Sec.{v, u} (M q h x d) s k → Prop}
  {a₁ : Cd Bs p L} {b₁ : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h) (d : D q h x), Cd Bs q (M q h x d)}
  (ow : Ok (.w D a₁ b₁ E))
  (ca : {p' : K.P} → {L' : ∀ q, K.le q p' → Type (max v u)} → (a' : Cd Bs p' L') → HG a' → Ok a' →
    (q : K.P) → (h : K.le q p) → (h' : K.le q p') → eq a₁ a' q h h' → CastSpec a₁ a' q h h')
  (cb : (w : K.P) → (hw : K.le w p) → (x : Sec.{v, u} L w hw) → (d : D w hw x) → {p' : K.P} →
    {L' : ∀ q, K.le q p' → Type (max v u)} → (c' : Cd Bs p' L') → HG c' → Ok c' →
    (q : K.P) → (h : K.le q w) → (h' : K.le q p') → eq (b₁ w hw x d) c' q h h' →
    CastSpec (b₁ w hw x d) c' q h h')

/-- The cast from a W-type, by recursion on the second code. -/
def castWAux (ga : Gl (.w D a₁ b₁ E)) :
    {p' : K.P} → {L' : ∀ q, K.le q p' → Type (max v u)} → (c : Cd Bs p' L') → HG c → Ok c →
    (q : K.P) → (h : K.le q p) → (h' : K.le q p') → eq (.w D a₁ b₁ E) c q h h' →
    CastSpec (.w D a₁ b₁ E) c q h h'
  | _, _, .base _, H, _, _, _, _, e => (halfOfBot _ _ H e, halfOfBot _ _ ga e)
  | _, _, .pi _ _ _, H, _, _, _, _, e => (halfOfBot _ _ H.1 e, halfOfBot _ _ ga e)
  | _, _, .sigma _ _ _, H, _, _, _, _, e => (halfOfBot _ _ H.1 e, halfOfBot _ _ ga e)
  | _, _, .prf _, H, _, _, _, _, e => (halfOfBot _ _ H e, halfOfBot _ _ ga e)
  | _, _, .w D' a' b' E', H, o', q, h, h', e =>
    (halfWW ow o' e
        (fun w _ x d x' d' e' => (cb w _ x d (b' w _ x' d') (H.2.2 w _ x' d') (o'.2.2.1 w _ x' d') w (K.refl w)
          (K.refl w) e').2)
        (ca a' H.2.1 o'.1 q h h' (eqW_dom e)).1,
      halfWW o' ow (eq_symm (.w D a₁ b₁ E) (.w D' a' b' E') e)
        (fun w _ x' d' x d e' => (cb w _ x d (b' w _ x' d') (H.2.2 w _ x' d') (o'.2.2.1 w _ x' d') w (K.refl w)
          (K.refl w) (eq_symm _ _ e')).1)
        (ca a' H.2.1 o'.1 q h h' (eqW_dom e)).2)
  | _, _, .quot _ _ _, H, _, _, _, _, e => (halfOfBot _ _ H.1 e, halfOfBot _ _ ga e)
  | _, _, .glue _ ψ, H, o, _, h, _, e =>
    (halfToGlue o (.w D a₁ b₁ E) e (fun s k m => (castWAux ga (ψ s _ m) (H.2 s _ m) (o.1 s _ m) s (K.trans k h)
        (K.refl s) (eq_symm _ _ (eq_glue_elim o (eq_symm _ _ e) s k m))).1),
      halfFromGlue o (.w D a₁ b₁ E) ga (eq_symm _ _ e) (fun s k m => (castWAux ga (ψ s _ m) (H.2 s _ m)
        (o.1 s _ m) s (K.trans k h) (K.refl s) (eq_symm _ _ (eq_glue_elim o (eq_symm _ _ e) s k m))).2))

end AuxW

section AuxQ

variable {p : K.P} {L : ∀ q, K.le q p → Type (max v u)} {D : ∀ q (h : K.le q p), Sec.{v, u} L q h → Prop}
  {R : ∀ q (h : K.le q p), Sec.{v, u} L q h → Sec.{v, u} L q h → Prop} {a₁ : Cd Bs p L}
  (oq : Ok (.quot D a₁ R))
  (ca : {p' : K.P} → {L' : ∀ q, K.le q p' → Type (max v u)} → (a' : Cd Bs p' L') → HG a' → Ok a' →
    (q : K.P) → (h : K.le q p) → (h' : K.le q p') → eq a₁ a' q h h' → CastSpec a₁ a' q h h')

/-- The cast from a quotient, by recursion on the second code. -/
def castQuotAux (ga : Gl (.quot D a₁ R)) :
    {p' : K.P} → {L' : ∀ q, K.le q p' → Type (max v u)} → (c : Cd Bs p' L') → HG c → Ok c →
    (q : K.P) → (h : K.le q p) → (h' : K.le q p') → eq (.quot D a₁ R) c q h h' →
    CastSpec (.quot D a₁ R) c q h h'
  | _, _, .base _, H, _, _, _, _, e => (halfOfBot _ _ H e, halfOfBot _ _ ga e)
  | _, _, .pi _ _ _, H, _, _, _, _, e => (halfOfBot _ _ H.1 e, halfOfBot _ _ ga e)
  | _, _, .sigma _ _ _, H, _, _, _, _, e => (halfOfBot _ _ H.1 e, halfOfBot _ _ ga e)
  | _, _, .prf _, H, _, _, _, _, e => (halfOfBot _ _ H e, halfOfBot _ _ ga e)
  | _, _, .w _ _ _ _, H, _, _, _, _, e => (halfOfBot _ _ H.1 e, halfOfBot _ _ ga e)
  | _, _, .quot D' a' R', H, o', q, h, h', e =>
    (halfQQ oq o' e (ca a' H.2 o'.1 q h h' (eqQ_dom e)).1,
      halfQQ o' oq (eq_symm (.quot D a₁ R) (.quot D' a' R') e) (ca a' H.2 o'.1 q h h' (eqQ_dom e)).2)
  | _, _, .glue _ ψ, H, o, _, h, _, e =>
    (halfToGlue o (.quot D a₁ R) e (fun s k m => (castQuotAux ga (ψ s _ m) (H.2 s _ m) (o.1 s _ m) s
        (K.trans k h) (K.refl s) (eq_symm _ _ (eq_glue_elim o (eq_symm _ _ e) s k m))).1),
      halfFromGlue o (.quot D a₁ R) ga (eq_symm _ _ e) (fun s k m => (castQuotAux ga (ψ s _ m) (H.2 s _ m)
        (o.1 s _ m) s (K.trans k h) (K.refl s) (eq_symm _ _ (eq_glue_elim o (eq_symm _ _ e) s k m))).2))

end AuxQ

/-- The cast between two equal codes of the universe at a stage, given amalgamations for the codes inside them: by
recursion on the first code and then on the second. -/
def castWith : {p : K.P} → {L : ∀ q, K.le q p → Type (max v u)} → (a : Cd Bs p L) → HG a → Ok a →
    {p' : K.P} → {L' : ∀ q, K.le q p' → Type (max v u)} → (b : Cd Bs p' L') → HG b → Ok b →
    (q : K.P) → (h : K.le q p) → (h' : K.le q p') → eq a b q h h' → CastSpec a b q h h'
  | _, _, .base t, Ha, _, _, _, b, Hb, ob, q, h, h', e => castBaseAux S t Ha b Hb ob q h h' e
  | _, _, .pi _ a₁ b₁, Ha, oa, _, _, c, Hc, oc, q, h, h', e =>
    castPiAux oa.2.1 oa.2.2.2 (fun a' H' o' q h h' e' => castWith a₁ Ha.2.1 oa.1 a' H' o' q h h' e')
      (fun w hw x d {_ _} c' H' o' q h h' e' =>
        castWith (b₁ w hw x d) (Ha.2.2 w hw x d) (oa.2.2.1 w hw x d) c' H' o' q h h' e') Ha.1 c Hc oc q h h' e
  | _, _, .sigma _ a₁ b₁, Ha, oa, _, _, c, Hc, oc, q, h, h', e =>
    castSigmaAux oa.2.1 oa.2.2.2 (fun a' H' o' q h h' e' => castWith a₁ Ha.2.1 oa.1 a' H' o' q h h' e')
      (fun w hw x d {_ _} c' H' o' q h h' e' =>
        castWith (b₁ w hw x d) (Ha.2.2 w hw x d) (oa.2.2.1 w hw x d) c' H' o' q h h' e') Ha.1 c Hc oc q h h' e
  | _, _, .prf G, Ha, oa, _, _, b, Hb, ob, q, h, h', e => castPrfAux G Ha oa b Hb ob q h h' e
  | _, _, .w _ a₁ b₁ _, Ha, oa, _, _, c, Hc, oc, q, h, h', e =>
    castWAux oa (fun a' H' o' q h h' e' => castWith a₁ Ha.2.1 oa.1 a' H' o' q h h' e')
      (fun w hw x d {_ _} c' H' o' q h h' e' =>
        castWith (b₁ w hw x d) (Ha.2.2 w hw x d) (oa.2.2.1 w hw x d) c' H' o' q h h' e') Ha.1 c Hc oc q h h' e
  | _, _, .quot _ a₁ _, Ha, oa, _, _, c, Hc, oc, q, h, h', e =>
    castQuotAux oa (fun a' H' o' q h h' e' => castWith a₁ Ha.2 oa.1 a' H' o' q h h' e') Ha.1 c Hc oc q h h' e
  | _, _, .glue _ φ, Ha, oa, _, _, c, Hc, oc, _, _, h', e =>
    (halfFromGlue oa c (HG.top c Hc) e (fun s k m => (castWith (φ s _ m) (Ha.2 s _ m) (oa.1 s _ m) c Hc oc s
        (K.refl s) (K.trans k h') (eq_glue_elim oa e s k m)).1),
      halfToGlue oa c (eq_symm _ _ e) (fun s k m => (castWith (φ s _ m) (Ha.2 s _ m) (oa.1 s _ m) c Hc oc s
        (K.refl s) (K.trans k h') (eq_glue_elim oa e s k m)).2))

/-! ## The amalgamations -/

/-- The amalgamation in a base code. -/
def glBase {p : K.P} (t : Bs.T p) (_ : Ok (Cd.base (Bs := Bs) t)) : Gl (Cd.base (Bs := Bs) t) :=
  fun q h V g he hc => ⟨S.gl t q h V g he hc, S.gl_el t q h V g he hc,
    fun s k m => S.gl_spec t q h V g he hc s k m⟩

/-- The amalgamation in a code of proofs: the unique raw element. It is an element because the propositions form a
closed sieve. -/
def glPrf {p : K.P} (G : ∀ q, K.le q p → Prop) (o : Ok (Cd.prf (Bs := Bs) G)) : Gl (Cd.prf (Bs := Bs) G) :=
  fun q h V _ he _ =>
    have H : ∀ s (k : K.le s q), G s (K.trans k h) := fun s k =>
      o.1 s _ (Loc.of_cover (Cover.res k V) fun t kt m => Loc.unit fun u ku => he t (K.trans kt k) m u ku)
    ⟨fun _ _ => PUnit.unit, H, fun s k m => Loc.unit fun t kt => ⟨he s k m t kt, H t (K.trans kt k)⟩⟩

section GlGlue

variable {p : K.P} {C : Cover K p} {L : ∀ q (h : K.le q p), C.C q h → ∀ s, K.le s q → Type (max v u)}
  {φ : ∀ q (h : K.le q p) (m : C.C q h), Cd Bs q (L q h m)}

/-- Two codes of the family of a glued code of the universe are equal at every stage below both. -/
theorem glue_coh2 (o : Ok (.glue C φ)) (s : K.P) (hs : K.le s p) (m : C.C s hs) (s' : K.P) (hs' : K.le s' p)
    (m' : C.C s' hs') (t : K.P) (k : K.le t s) (k' : K.le t s') : eq (φ s hs m) (φ s' hs' m') t k k' :=
  eq_trans _ (.glue C φ) _ (eq_mono _ _ _ _ _ (glue_amalg o s hs m) t k)
    (eq_symm _ _ (eq_mono _ _ _ _ _ (glue_amalg o s' hs' m') t k'))

/-- The components of two related coherent elements of a glued code are related. -/
theorem glue_top (o : Ok (.glue C φ)) {q₁ : K.P} {h₁ : K.le q₁ p}
    {e₁ : Sec.{v, u} (fun q h => (m : C.C q h) → Sec.{v, u} (L q h m) q (K.refl q)) q₁ h₁}
    (H₁ : el (.glue C φ) q₁ h₁ e₁) {q₂ : K.P} {h₂ : K.le q₂ p}
    {e₂ : Sec.{v, u} (fun q h => (m : C.C q h) → Sec.{v, u} (L q h m) q (K.refl q)) q₂ h₂}
    (H₂ : el (.glue C φ) q₂ h₂ e₂) {w : K.P} (k₁ : K.le w q₁) (k₂ : K.le w q₂)
    (R : rel (.glue C φ) (.glue C φ) w (K.trans k₁ h₁) (K.trans k₂ h₂) (rs e₁ k₁) (rs e₂ k₂))
    (s₁ : K.P) (j₁ : K.le s₁ q₁) (m₁ : C.C s₁ (K.trans j₁ h₁)) (s₂ : K.P) (j₂ : K.le s₂ q₂)
    (m₂ : C.C s₂ (K.trans j₂ h₂)) (t : K.P) (i₁ : K.le t s₁) (i₂ : K.le t s₂) (iw : K.le t w) :
    rel (φ s₁ _ m₁) (φ s₂ _ m₂) t i₁ i₂ (rs (e₁ s₁ j₁ m₁) i₁) (rs (e₂ s₂ j₂ m₂) i₂) :=
  rel_trans (φ s₁ _ m₁) (.glue C φ) (φ s₂ _ m₂) (eq_mono _ _ _ _ _ (glue_amalg o s₁ _ m₁) t i₁)
    (eq_symm _ _ (eq_mono _ _ _ _ _ (glue_amalg o s₂ _ m₂) t i₂))
    (rel_trans (φ s₁ _ m₁) (.glue C φ) (.glue C φ) (eq_mono _ _ _ _ _ (glue_amalg o s₁ _ m₁) t i₁)
      (ok_refl (.glue C φ) o t (K.trans iw (K.trans k₁ h₁)))
      (rel_mono (φ s₁ _ m₁) (.glue C φ) s₁ _ _ _ _ (rel_glue_member o H₁ s₁ j₁ m₁) t i₁)
      (rel_mono (.glue C φ) (.glue C φ) w _ _ _ _ R t iw))
    (rel_symm _ _ (rel_mono (φ s₂ _ m₂) (.glue C φ) s₂ _ _ _ _ (rel_glue_member o H₂ s₂ j₂ m₂) t i₂))

variable (o : Ok (.glue C φ)) (gφ : ∀ s hs m, Gl (φ s hs m))
  (cφ : ∀ s (hs : K.le s p) (m : C.C s hs) t (kt : K.le t s) (m' : C.C t (K.trans kt hs)),
    Half (φ t _ m') (φ s hs m) t (K.refl t) kt)
  {q : K.P} (h : K.le q p) (V : Cover K q)
  (g : ∀ s (k : K.le s q), V.C s k →
    Sec.{v, u} (fun q h => (m : C.C q h) → Sec.{v, u} (L q h m) q (K.refl q)) s (K.trans k h))
  (he : ∀ s k m, el (.glue C φ) s (K.trans k h) (g s k m)) (hc : Compat (.glue C φ) q h V g)

/-- A candidate for the component at a member of the cover of the code: the cast of the component of a member of
the family at a later stage. -/
def glueCand (t : K.P) (kt : K.le t q) (m' : C.C t (K.trans kt h)) (u : K.P) (ku : K.le u t)
    (n : V.C u (K.trans ku kt)) : Sec.{v, u} (L t _ m') u ku :=
  (cφ t _ m' u ku (C.mono t u _ ku m')).1 u (K.refl u)
    ((g u (K.trans ku kt) n) u (K.refl u) (C.mono t u _ ku m')) (((he u (K.trans ku kt) n) u (K.refl u)).1 _)

theorem glueCand_spec (t : K.P) (kt : K.le t q) (m' : C.C t (K.trans kt h)) (u : K.P) (ku : K.le u t)
    (n : V.C u (K.trans ku kt)) :
    el (φ t _ m') u ku (glueCand cφ h V g he t kt m' u ku n) ∧
      rel (φ u _ (C.mono t u _ ku m')) (φ t _ m') u (K.refl u) ku
        ((g u (K.trans ku kt) n) u (K.refl u) (C.mono t u _ ku m')) (glueCand cφ h V g he t kt m' u ku n) :=
  (cφ t _ m' u ku (C.mono t u _ ku m')).2 u (K.refl u) _ _

include o hc in
theorem glueCand_compat (t : K.P) (kt : K.le t q) (m' : C.C t (K.trans kt h)) :
    Compat (φ t _ m') t (K.refl t) (Cover.res kt V) (fun u ku n => glueCand cφ h V g he t kt m' u ku n) :=
  fun u ku n w kw n' =>
    rel_trans (φ t _ m') (φ u _ (C.mono t u _ ku m')) (φ t _ m') (glue_coh2 o _ _ _ _ _ _ w _ _)
      (glue_coh2 o _ _ _ _ _ _ w _ _)
      (rel_symm _ _ (rel_mono _ _ u _ _ _ _ (glueCand_spec cφ h V g he t kt m' u ku n).2 w kw))
      (rel_trans (φ u _ (C.mono t u _ ku m')) (φ w _ (C.mono t w _ (K.trans kw ku) m')) (φ t _ m')
        (glue_coh2 o _ _ _ _ _ _ w _ _) (glue_coh2 o _ _ _ _ _ _ w _ _)
        (glue_top o (he u (K.trans ku kt) n) (he w (K.trans (K.trans kw ku) kt) n') kw (K.refl w)
          (hc u (K.trans ku kt) n w kw n') u (K.refl u) (C.mono t u _ ku m') w (K.refl w)
          (C.mono t w _ (K.trans kw ku) m') w kw (K.refl w) (K.refl w))
        (glueCand_spec cφ h V g he t kt m' w (K.trans kw ku) n').2)

/-- The amalgamation in a glued code, with its properties at one member. -/
def glGlueAt (t : K.P) (kt : K.le t q) (m' : C.C t (K.trans kt h)) :
    {y : Sec.{v, u} (L t _ m') t (K.refl t) // el (φ t _ m') t (K.refl t) y ∧
      ∀ u (ku : K.le u t) (n : V.C u (K.trans ku kt)),
        rel (φ t _ m') (φ t _ m') u ku ku (glueCand cφ h V g he t kt m' u ku n) (rs y ku)} :=
  gφ t _ m' t (K.refl t) (Cover.res kt V) (fun u ku n => glueCand cφ h V g he t kt m' u ku n)
    (fun u ku n => (glueCand_spec cφ h V g he t kt m' u ku n).1) (glueCand_compat o cφ h V g he hc t kt m')

theorem glGlue_el : el (.glue C φ) q h (fun t kt m' => (glGlueAt o gφ cφ h V g he hc t kt m').1) := by
  refine fun t kt => ⟨fun m' => (glGlueAt o gφ cφ h V g he hc t kt m').2.1, fun t' kt' m' m'' => ?_⟩
  refine rel_loc _ _ _ _ _ _ _ (Loc.of_cover (Cover.res (K.trans kt' kt) V) fun u ku n => Loc.unit fun w kw =>
    rel_mono (φ t _ m') (φ t' _ m'') u (K.trans ku kt') ku
      (rs (glGlueAt o gφ cφ h V g he hc t kt m').1 (K.trans ku kt'))
      (rs (glGlueAt o gφ cφ h V g he hc t' (K.trans kt' kt) m'').1 ku) ?_ w kw)
  have S₁ := (glGlueAt o gφ cφ h V g he hc t kt m').2.2 u (K.trans ku kt') n
  have S₂ := (glGlueAt o gφ cφ h V g he hc t' (K.trans kt' kt) m'').2.2 u ku n
  have c₁ := (glueCand_spec cφ h V g he t kt m' u (K.trans ku kt') n).2
  have c₂ := (glueCand_spec cφ h V g he t' (K.trans kt' kt) m'' u ku n).2
  exact rel_trans (φ t _ m') (φ u _ (C.mono t u _ (K.trans ku kt') m')) (φ t' _ m'')
    (glue_coh2 o _ _ _ _ _ _ u _ _) (glue_coh2 o _ _ _ _ _ _ u _ _)
    (rel_symm _ _ (rel_trans _ (φ t _ m') _ (glue_coh2 o _ _ _ _ _ _ u _ _) (glue_coh2 o _ _ _ _ _ _ u _ _) c₁ S₁))
    (rel_trans _ (φ u _ (C.mono t' u _ ku m'')) _ (glue_coh2 o _ _ _ _ _ _ u _ _) (glue_coh2 o _ _ _ _ _ _ u _ _)
      (((he u (K.trans ku (K.trans kt' kt)) n) u (K.refl u)).2 u (K.refl u) _ _)
      (rel_trans _ (φ t' _ m'') _ (glue_coh2 o _ _ _ _ _ _ u _ _) (glue_coh2 o _ _ _ _ _ _ u _ _) c₂ S₂))

theorem glGlue_spec (s : K.P) (k : K.le s q) (n : V.C s k) :
    rel (.glue C φ) (.glue C φ) s (K.trans k h) (K.trans k h) (g s k n)
      (rs (h := h) (fun t kt m' => (glGlueAt o gφ cφ h V g he hc t kt m').1) k) := by
  refine rel_glue_intro o (ok_refl (.glue C φ) o s _) (he s k n) (Loc.unit fun u ku m => ?_)
  refine rel_trans (φ u _ m) (φ u _ m) (.glue C φ) (glue_coh2 o _ _ _ _ _ _ u _ _) (glue_amalg o u _ m) ?_
    (rel_glue_member o (glGlue_el o gφ cφ h V g he hc) u (K.trans ku k) m)
  refine rel_loc _ _ _ _ _ _ _ (Loc.of_cover (Cover.res (K.trans ku k) V) fun w kw n' => Loc.unit fun w' kw' =>
    rel_mono (φ u _ m) (φ u _ m) w kw kw (rs ((g s k n) u ku m) kw)
      (rs (glGlueAt o gφ cφ h V g he hc u (K.trans ku k) m).1 kw) ?_ w' kw')
  exact rel_trans (φ u _ m) (φ w _ (C.mono u w _ kw m)) (φ u _ m) (glue_coh2 o _ _ _ _ _ _ w _ _)
    (glue_coh2 o _ _ _ _ _ _ w _ _)
    (glue_top o (he s k n) (he w (K.trans kw (K.trans ku k)) n') (K.trans kw ku) (K.refl w)
      (hc s k n w (K.trans kw ku) n') u ku m w (K.refl w) (C.mono u w _ kw m) w kw (K.refl w) (K.refl w))
    (rel_trans _ (φ u _ m) _ (glue_coh2 o _ _ _ _ _ _ w _ _) (glue_coh2 o _ _ _ _ _ _ w _ _)
      (glueCand_spec cφ h V g he u (K.trans ku k) m w kw n').2
      ((glGlueAt o gφ cφ h V g he hc u (K.trans ku k) m).2.2 w kw n'))

end GlGlue

/-- The amalgamation in a glued code: at every member of its cover, the amalgamation of the casts. -/
def glGlue {p : K.P} {C : Cover K p} {L : ∀ q (h : K.le q p), C.C q h → ∀ s, K.le s q → Type (max v u)}
    {φ : ∀ q (h : K.le q p) (m : C.C q h), Cd Bs q (L q h m)} (o : Ok (.glue C φ))
    (gφ : ∀ s hs m, Gl (φ s hs m))
    (cφ : ∀ s (hs : K.le s p) (m : C.C s hs) t (kt : K.le t s) (m' : C.C t (K.trans kt hs)),
      Half (φ t _ m') (φ s hs m) t (K.refl t) kt) : Gl (.glue C φ) :=
  fun _ h V g he hc => ⟨fun t kt m' => (glGlueAt o gφ cφ h V g he hc t kt m').1, glGlue_el o gφ cφ h V g he hc,
    glGlue_spec o gφ cφ h V g he hc⟩

section GlPi

variable {p : K.P} {L : ∀ q, K.le q p → Type (max v u)} {D : ∀ q (h : K.le q p), Sec.{v, u} L q h → Prop}
  {M : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h), D q h x → ∀ s, K.le s q → Type (max v u)}
  {a : Cd Bs p L} {b : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h) (d : D q h x), Cd Bs q (M q h x d)}
  (hD : ∀ q h x, D q h x ↔ el a q h x) (hc : Coh a b)

include hD hc in
/-- Two related coherent elements of a product have related values at the stage itself. -/
theorem pi_top {q : K.P} {h : K.le q p}
    {f f' : Sec.{v, u} (fun q h => (x : Sec.{v, u} L q h) → (d : D q h x) → Sec.{v, u} (M q h x d) q (K.refl q)) q h}
    (Hf : el (.pi D a b) q h f) (Hf' : el (.pi D a b) q h f') (R : rel (.pi D a b) (.pi D a b) q h h f f')
    (x : Sec.{v, u} L q h) (d : D q h x) :
    rel (b q h x d) (b q h x d) q (K.refl q) (K.refl q) (f q (K.refl q) x d) (f' q (K.refl q) x d) := by
  refine rel_loc _ _ _ _ _ _ _ (Loc.mono (fun w kw H => ?_) R)
  have dw := dom_mono hD d kw
  have rw : rel a a w _ _ (rs x kw) (rs x kw) := dom_rel hD dw
  have e := hc q h x d w kw (rs x kw) dw rw
  have m := (H w (K.refl w)).1 (rs x kw) (rs x kw) dw dw rw
  have c₁ := (Hf q (K.refl q)).2 w kw x (rs x kw) d dw rw
  have c₂ := (Hf' q (K.refl q)).2 w kw x (rs x kw) d dw rw
  exact rel_trans _ (b w _ (rs x kw) dw) _ e (eq_symm _ _ e)
    (rel_trans _ (b w _ (rs x kw) dw) _ e (eq_right _ _ e) c₁ m) (rel_symm _ _ c₂)

include hc in
/-- Two coherent elements of a product with related values at every stage are related. -/
theorem rel_pi_of_el {q : K.P} {h : K.le q p}
    {f f' : Sec.{v, u} (fun q h => (x : Sec.{v, u} L q h) → (d : D q h x) → Sec.{v, u} (M q h x d) q (K.refl q)) q h}
    (Hf : el (.pi D a b) q h f) (Hf' : el (.pi D a b) q h f')
    (P : ∀ w (kw : K.le w q) x d, rel (b w (K.trans kw h) x d) (b w (K.trans kw h) x d) w (K.refl w) (K.refl w)
      (f w kw x d) (f' w kw x d)) : rel (.pi D a b) (.pi D a b) q h h f f' :=
  Loc.unit fun w kw t kt =>
    ⟨fun x x' d d' r => rel_trans _ (b t _ x' d') _ (hc w _ x d t kt x' d' r)
        (eq_right _ _ (hc w _ x d t kt x' d' r)) ((Hf w kw).2 t kt x x' d d' r) (P t _ x' d'),
      fun x x' d d' r => rel_trans _ (b t _ x d) _ (eq_right _ _ (hc w _ x' d' t kt x d (rel_symm _ _ r)))
        (eq_symm _ _ (hc w _ x' d' t kt x d (rel_symm _ _ r))) (P t _ x d)
        (rel_symm _ _ ((Hf' w kw).2 t kt x' x d' d (rel_symm _ _ r)))⟩

variable (gb : ∀ q h x d, Gl (b q h x d))
  (cbb : ∀ s (hs : K.le s p) x d t (kt : K.le t s) x' d',
    eq (b s hs x d) (b t (K.trans kt hs) x' d') t kt (K.refl t) →
    Half (b t (K.trans kt hs) x' d') (b s hs x d) t (K.refl t) kt)
  {q : K.P} (h : K.le q p) (V : Cover K q)
  (g : ∀ s (k : K.le s q), V.C s k →
    Sec.{v, u} (fun q h => (x : Sec.{v, u} L q h) → (d : D q h x) → Sec.{v, u} (M q h x d) q (K.refl q)) s
      (K.trans k h))
  (he : ∀ s k m, el (.pi D a b) s (K.trans k h) (g s k m)) (hk : Compat (.pi D a b) q h V g)

include hc in
/-- The codes of the family at an argument and at its restriction are equal. -/
theorem coh_res (t : K.P) (ht : K.le t p) (x : Sec.{v, u} L t ht) (d : D t ht x) (u : K.P) (ku : K.le u t) :
    eq (b t ht x d) (b u (K.trans ku ht) (rs x ku) (dom_mono hD d ku)) u ku (K.refl u) :=
  hc t ht x d u ku (rs x ku) (dom_mono hD d ku) (rel_mono a a t _ _ x x (dom_rel hD d) u ku)

/-- A candidate for the value at an argument: the cast of the value of a member of the family at a later stage. -/
def piCand (t : K.P) (kt : K.le t q) (x : Sec.{v, u} L t (K.trans kt h)) (d : D t _ x) (u : K.P) (ku : K.le u t)
    (n : V.C u (K.trans ku kt)) : Sec.{v, u} (M t _ x d) u ku :=
  (cbb t _ x d u ku (rs x ku) (dom_mono hD d ku) (coh_res hD hc t _ x d u ku)).1 u (K.refl u)
    ((g u (K.trans ku kt) n) u (K.refl u) (rs x ku) (dom_mono hD d ku))
    (((he u (K.trans ku kt) n) u (K.refl u)).1 _ _)

theorem piCand_spec (t : K.P) (kt : K.le t q) (x : Sec.{v, u} L t (K.trans kt h)) (d : D t _ x) (u : K.P)
    (ku : K.le u t) (n : V.C u (K.trans ku kt)) :
    el (b t _ x d) u ku (piCand hD hc cbb h V g he t kt x d u ku n) ∧
      rel (b u _ (rs x ku) (dom_mono hD d ku)) (b t _ x d) u (K.refl u) ku
        ((g u (K.trans ku kt) n) u (K.refl u) (rs x ku) (dom_mono hD d ku))
        (piCand hD hc cbb h V g he t kt x d u ku n) :=
  (cbb t _ x d u ku (rs x ku) (dom_mono hD d ku) (coh_res hD hc t _ x d u ku)).2 u (K.refl u) _ _

include hk in
theorem piCand_compat (t : K.P) (kt : K.le t q) (x : Sec.{v, u} L t (K.trans kt h)) (d : D t _ x) :
    Compat (b t _ x d) t (K.refl t) (Cover.res kt V) (fun u ku n => piCand hD hc cbb h V g he t kt x d u ku n) := by
  intro u ku n w kw n'
  have E₁ := eq_mono _ _ _ _ _ (coh_res hD hc t _ x d u ku) w kw
  have E₂ := coh_res hD hc t _ x d w (K.trans kw ku)
  have E₃ := coh_res hD hc u _ (rs x ku) (dom_mono hD d ku) w kw
  have T := rel_trans _ (b w _ (rs x (K.trans kw ku)) (dom_mono hD d (K.trans kw ku))) _ E₃ (eq_right _ _ E₃)
    (((he u (K.trans ku kt) n) u (K.refl u)).2 w kw (rs x ku) (rs x (K.trans kw ku)) (dom_mono hD d ku)
      (dom_mono hD d (K.trans kw ku)) (dom_rel hD (dom_mono hD d (K.trans kw ku))))
    (pi_top hD hc (el_mono _ (he u (K.trans ku kt) n) w kw) (he w (K.trans (K.trans kw ku) kt) n')
      (hk u (K.trans ku kt) n w kw n') (rs x (K.trans kw ku)) (dom_mono hD d (K.trans kw ku)))
  exact rel_trans _ (b u _ (rs x ku) (dom_mono hD d ku)) _ E₁ (eq_symm _ _ E₁)
    (rel_symm _ _ (rel_mono _ _ u _ _ _ _ (piCand_spec hD hc cbb h V g he t kt x d u ku n).2 w kw))
    (rel_trans _ (b w _ (rs x (K.trans kw ku)) (dom_mono hD d (K.trans kw ku))) _ E₃ (eq_symm _ _ E₂) T
      (piCand_spec hD hc cbb h V g he t kt x d w (K.trans kw ku) n').2)

/-- The amalgamation in a product at one argument, with its properties. -/
def glPiAt (t : K.P) (kt : K.le t q) (x : Sec.{v, u} L t (K.trans kt h)) (d : D t _ x) :
    {y : Sec.{v, u} (M t _ x d) t (K.refl t) // el (b t _ x d) t (K.refl t) y ∧
      ∀ u (ku : K.le u t) (n : V.C u (K.trans ku kt)),
        rel (b t _ x d) (b t _ x d) u ku ku (piCand hD hc cbb h V g he t kt x d u ku n) (rs y ku)} :=
  gb t _ x d t (K.refl t) (Cover.res kt V) (fun u ku n => piCand hD hc cbb h V g he t kt x d u ku n)
    (fun u ku n => (piCand_spec hD hc cbb h V g he t kt x d u ku n).1)
    (piCand_compat hD hc cbb h V g he hk t kt x d)

theorem glPi_el : el (.pi D a b) q h (fun t kt x d => (glPiAt hD hc gb cbb h V g he hk t kt x d).1) := by
  refine fun t kt => ⟨fun x d => (glPiAt hD hc gb cbb h V g he hk t kt x d).2.1, fun t' kt' x x' d d' r => ?_⟩
  refine rel_loc _ _ _ _ _ _ _ (Loc.of_cover (Cover.res (K.trans kt' kt) V) fun u ku n => Loc.unit fun w kw =>
    rel_mono (b t _ x d) (b t' _ x' d') u (K.trans ku kt') ku
      (rs (glPiAt hD hc gb cbb h V g he hk t kt x d).1 (K.trans ku kt'))
      (rs (glPiAt hD hc gb cbb h V g he hk t' (K.trans kt' kt) x' d').1 ku) ?_ w kw)
  have S₁ := (glPiAt hD hc gb cbb h V g he hk t kt x d).2.2 u (K.trans ku kt') n
  have S₂ := (glPiAt hD hc gb cbb h V g he hk t' (K.trans kt' kt) x' d').2.2 u ku n
  have c₁ := (piCand_spec hD hc cbb h V g he t kt x d u (K.trans ku kt') n).2
  have c₂ := (piCand_spec hD hc cbb h V g he t' (K.trans kt' kt) x' d' u ku n).2
  have E₁ := coh_res hD hc t _ x d u (K.trans ku kt')
  have E₂ := coh_res hD hc t' _ x' d' u ku
  have ru : rel a a u _ _ (rs x (K.trans ku kt')) (rs x' ku) := rel_mono a a t' _ _ _ _ r u ku
  have E₃ := hc u _ (rs x (K.trans ku kt')) (dom_mono hD d (K.trans ku kt')) u (K.refl u) (rs x' ku)
    (dom_mono hD d' ku) ru
  have m := ((he u (K.trans ku (K.trans kt' kt)) n) u (K.refl u)).2 u (K.refl u) (rs x (K.trans ku kt'))
    (rs x' ku) (dom_mono hD d (K.trans ku kt')) (dom_mono hD d' ku) ru
  exact rel_trans _ (b u _ (rs x (K.trans ku kt')) (dom_mono hD d (K.trans ku kt'))) _ E₁
    (eq_trans _ _ _ E₃ (eq_symm _ _ E₂))
    (rel_symm _ _ (rel_trans _ (b t _ x d) _ (eq_symm _ _ E₁) (eq_left _ _ E₁) c₁ S₁))
    (rel_trans _ (b u _ (rs x' ku) (dom_mono hD d' ku)) _ E₃ (eq_symm _ _ E₂) m
      (rel_trans _ (b t' _ x' d') _ (eq_symm _ _ E₂) (eq_left _ _ E₂) c₂ S₂))

theorem glPi_spec (s : K.P) (k : K.le s q) (n : V.C s k) :
    rel (.pi D a b) (.pi D a b) s (K.trans k h) (K.trans k h) (g s k n)
      (rs (h := h) (fun t kt x d => (glPiAt hD hc gb cbb h V g he hk t kt x d).1) k) := by
  refine rel_pi_of_el hc (he s k n) (el_mono _ (glPi_el hD hc gb cbb h V g he hk) s k) fun w kw x d => ?_
  refine rel_loc _ _ _ _ _ _ _ (Loc.of_cover (Cover.res (K.trans kw k) V) fun u ku n' => Loc.unit fun w' kw' =>
    rel_mono (b w _ x d) (b w _ x d) u ku ku (rs ((g s k n) w kw x d) ku)
      (rs (glPiAt hD hc gb cbb h V g he hk w (K.trans kw k) x d).1 ku) ?_ w' kw')
  have E := coh_res hD hc w _ x d u ku
  have A := ((he s k n) w kw).2 u ku x (rs x ku) d (dom_mono hD d ku)
    (rel_mono a a w _ _ x x (dom_rel hD d) u ku)
  have B := pi_top hD hc (el_mono _ (he s k n) u (K.trans ku kw)) (he u (K.trans ku (K.trans kw k)) n')
    (hk s k n u (K.trans ku kw) n') (rs x ku) (dom_mono hD d ku)
  exact rel_trans _ (b u _ (rs x ku) (dom_mono hD d ku)) _ E (eq_symm _ _ E)
    (rel_trans _ (b u _ (rs x ku) (dom_mono hD d ku)) _ E (eq_right _ _ E) A B)
    (rel_trans _ (b w _ x d) _ (eq_symm _ _ E) (eq_left _ _ E)
      (piCand_spec hD hc cbb h V g he w (K.trans kw k) x d u ku n').2
      ((glPiAt hD hc gb cbb h V g he hk w (K.trans kw k) x d).2.2 u ku n'))

end GlPi

/-- The amalgamation in a product: at every argument, the amalgamation of the casts of the values. -/
def glPi {p : K.P} {L : ∀ q, K.le q p → Type (max v u)} {D : ∀ q (h : K.le q p), Sec.{v, u} L q h → Prop}
    {M : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h), D q h x → ∀ s, K.le s q → Type (max v u)}
    {a : Cd Bs p L} {b : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h) (d : D q h x), Cd Bs q (M q h x d)}
    (hD : ∀ q h x, D q h x ↔ el a q h x) (hc : Coh a b) (gb : ∀ q h x d, Gl (b q h x d))
    (cbb : ∀ s (hs : K.le s p) x d t (kt : K.le t s) x' d',
      eq (b s hs x d) (b t (K.trans kt hs) x' d') t kt (K.refl t) →
      Half (b t (K.trans kt hs) x' d') (b s hs x d) t (K.refl t) kt) : Gl (.pi D a b) :=
  fun _ h V g he hk => ⟨fun t kt x d => (glPiAt hD hc gb cbb h V g he hk t kt x d).1,
    glPi_el hD hc gb cbb h V g he hk, glPi_spec hD hc gb cbb h V g he hk⟩

section GlSigma

variable {p : K.P} {L : ∀ q, K.le q p → Type (max v u)} {D : ∀ q (h : K.le q p), Sec.{v, u} L q h → Prop}
  {M : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h), D q h x → ∀ s, K.le s q → Type (max v u)}
  {a : Cd Bs p L} {b : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h) (d : D q h x), Cd Bs q (M q h x d)}
  (hD : ∀ q h x, D q h x ↔ el a q h x) (hc : Coh a b) (ea : ∀ q (h : K.le q p), eq a a q h h)

include hc ea in
/-- Two related coherent elements of a sum have related components at the stage itself. -/
theorem sig_top {q : K.P} {h : K.le q p}
    {z z' : Sec.{v, u} (fun q h => (x : Sec.{v, u} L q h) × (d : PLift (D q h x)) ×
      Sec.{v, u} (M q h x d.down) q (K.refl q)) q h}
    (Hz : el (.sigma D a b) q h z) (Hz' : el (.sigma D a b) q h z')
    (R : rel (.sigma D a b) (.sigma D a b) q h h z z') :
    rel a a q h h (z q (K.refl q)).1 (z' q (K.refl q)).1 ∧
      rel (b q h (z q (K.refl q)).1 (z q (K.refl q)).2.1.down) (b q h (z' q (K.refl q)).1 (z' q (K.refl q)).2.1.down)
        q (K.refl q) (K.refl q) (z q (K.refl q)).2.2 (z' q (K.refl q)).2.2 := by
  have r₀ : rel a a q h h (z q (K.refl q)).1 (z' q (K.refl q)).1 := by
    refine rel_loc _ _ _ _ _ _ _ (Loc.mono (fun w kw H => ?_) R)
    exact rel_trans a a a (ea w _) (ea w _)
      (rel_trans a a a (ea w _) (ea w _) ((Hz q (K.refl q)).2 w kw).1 (H w (K.refl w)).1.1)
      (rel_symm _ _ ((Hz' q (K.refl q)).2 w kw).1)
  refine ⟨r₀, rel_loc _ _ _ _ _ _ _ (Loc.mono (fun w kw H => ?_) R)⟩
  have c₁ := (Hz q (K.refl q)).2 w kw
  have c₂ := (Hz' q (K.refl q)).2 w kw
  have m := (H w (K.refl w)).1
  have F₁ := hc q h _ (z q (K.refl q)).2.1.down w kw _ (z w kw).2.1.down c₁.1
  have F₂ := hc q h _ (z' q (K.refl q)).2.1.down w kw _ (z' w kw).2.1.down c₂.1
  have Fm := hc w _ _ (z w kw).2.1.down w (K.refl w) _ (z' w kw).2.1.down m.1
  exact rel_trans _ (b w _ (z w kw).1 (z w kw).2.1.down) _ F₁ (eq_trans _ _ _ Fm (eq_symm _ _ F₂)) c₁.2
    (rel_trans _ (b w _ (z' w kw).1 (z' w kw).2.1.down) _ Fm (eq_symm _ _ F₂) m.2 (rel_symm _ _ c₂.2))

include hc ea in
/-- Two coherent elements of a sum with related components at every stage are related. -/
theorem rel_sig_of_el {q : K.P} {h : K.le q p}
    {z z' : Sec.{v, u} (fun q h => (x : Sec.{v, u} L q h) × (d : PLift (D q h x)) ×
      Sec.{v, u} (M q h x d.down) q (K.refl q)) q h}
    (Hz : el (.sigma D a b) q h z) (Hz' : el (.sigma D a b) q h z')
    (P : ∀ w (kw : K.le w q), rel a a w (K.trans kw h) (K.trans kw h) (z w kw).1 (z' w kw).1 ∧
      rel (b w _ (z w kw).1 (z w kw).2.1.down) (b w _ (z' w kw).1 (z' w kw).2.1.down) w (K.refl w) (K.refl w)
        (z w kw).2.2 (z' w kw).2.2) : rel (.sigma D a b) (.sigma D a b) q h h z z' := by
  refine Loc.unit fun w kw t kt => ?_
  have V := (Hz w kw).2 t kt
  have V' := (Hz' w kw).2 t kt
  have Pt := P t (K.trans kt kw)
  have e₁ := hc w _ _ (z w kw).2.1.down t kt _ (z t (K.trans kt kw)).2.1.down V.1
  have e₂ := hc t _ _ (z t (K.trans kt kw)).2.1.down t (K.refl t) _ (z' t (K.trans kt kw)).2.1.down Pt.1
  have e₃ := hc w _ _ (z' w kw).2.1.down t kt _ (z' t (K.trans kt kw)).2.1.down V'.1
  exact ⟨⟨rel_trans a a a (ea t _) (ea t _) V.1 Pt.1,
      rel_trans _ (b t _ (z t (K.trans kt kw)).1 (z t (K.trans kt kw)).2.1.down) _ e₁ e₂ V.2 Pt.2⟩,
    ⟨rel_trans a a a (ea t _) (ea t _) Pt.1 (rel_symm _ _ V'.1),
      rel_trans _ (b t _ (z' t (K.trans kt kw)).1 (z' t (K.trans kt kw)).2.1.down) _ e₂ (eq_symm _ _ e₃) Pt.2
        (rel_symm _ _ V'.2)⟩⟩

variable (ga : Gl a) (gb : ∀ q h x d, Gl (b q h x d))
  (cbb : ∀ s (hs : K.le s p) x d t (kt : K.le t s) x' d',
    eq (b s hs x d) (b t (K.trans kt hs) x' d') t kt (K.refl t) →
    Half (b t (K.trans kt hs) x' d') (b s hs x d) t (K.refl t) kt)
  {q : K.P} (h : K.le q p) (V : Cover K q)
  (g : ∀ s (k : K.le s q), V.C s k →
    Sec.{v, u} (fun q h => (x : Sec.{v, u} L q h) × (d : PLift (D q h x)) ×
      Sec.{v, u} (M q h x d.down) q (K.refl q)) s (K.trans k h))
  (he : ∀ s k m, el (.sigma D a b) s (K.trans k h) (g s k m)) (hk : Compat (.sigma D a b) q h V g)

/-- The amalgamation of the first components, at a stage. -/
def sigFst (t : K.P) (kt : K.le t q) :
    {x : Sec.{v, u} L t (K.trans kt h) // el a t (K.trans kt h) x ∧
      ∀ u (ku : K.le u t) (n : V.C u (K.trans ku kt)),
        rel a a u _ _ ((g u (K.trans ku kt) n) u (K.refl u)).1 (rs x ku)} :=
  ga t (K.trans kt h) (Cover.res kt V) (fun u ku n => ((g u (K.trans ku kt) n) u (K.refl u)).1)
    (fun u ku n => (hD _ _ _).1 ((g u (K.trans ku kt) n) u (K.refl u)).2.1.down)
    (fun u ku n w kw n' => rel_trans a a a (ea w _) (ea w _)
      (((he u (K.trans ku kt) n) u (K.refl u)).2 w kw).1
      (sig_top hc ea (el_mono _ (he u (K.trans ku kt) n) w kw) (he w (K.trans (K.trans kw ku) kt) n')
        (hk u (K.trans ku kt) n w kw n')).1)

/-- The code of the family at the amalgamation and at the first component of a member are equal. -/
theorem sigFst_eq (t : K.P) (kt : K.le t q) (u : K.P) (ku : K.le u t) (n : V.C u (K.trans ku kt)) :
    eq (b t _ (sigFst hD hc ea ga h V g he hk t kt).1 ((hD _ _ _).2 (sigFst hD hc ea ga h V g he hk t kt).2.1))
      (b u _ ((g u (K.trans ku kt) n) u (K.refl u)).1 ((g u (K.trans ku kt) n) u (K.refl u)).2.1.down) u ku
      (K.refl u) :=
  hc t _ _ _ u ku _ _ (rel_symm _ _ ((sigFst hD hc ea ga h V g he hk t kt).2.2 u ku n))

/-- A candidate for the second component: the cast of the second component of a member. -/
def sigCand (t : K.P) (kt : K.le t q) (u : K.P) (ku : K.le u t) (n : V.C u (K.trans ku kt)) :
    Sec.{v, u} (M t _ (sigFst hD hc ea ga h V g he hk t kt).1
      ((hD _ _ _).2 (sigFst hD hc ea ga h V g he hk t kt).2.1)) u ku :=
  (cbb t _ _ _ u ku _ _ (sigFst_eq hD hc ea ga h V g he hk t kt u ku n)).1 u (K.refl u)
    ((g u (K.trans ku kt) n) u (K.refl u)).2.2 ((he u (K.trans ku kt) n) u (K.refl u)).1

theorem sigCand_spec (t : K.P) (kt : K.le t q) (u : K.P) (ku : K.le u t) (n : V.C u (K.trans ku kt)) :
    el (b t _ (sigFst hD hc ea ga h V g he hk t kt).1 ((hD _ _ _).2 (sigFst hD hc ea ga h V g he hk t kt).2.1)) u
        ku (sigCand hD hc ea ga cbb h V g he hk t kt u ku n) ∧
      rel (b u _ ((g u (K.trans ku kt) n) u (K.refl u)).1 ((g u (K.trans ku kt) n) u (K.refl u)).2.1.down)
        (b t _ (sigFst hD hc ea ga h V g he hk t kt).1 ((hD _ _ _).2 (sigFst hD hc ea ga h V g he hk t kt).2.1))
        u (K.refl u) ku ((g u (K.trans ku kt) n) u (K.refl u)).2.2
        (sigCand hD hc ea ga cbb h V g he hk t kt u ku n) :=
  (cbb t _ _ _ u ku _ _ (sigFst_eq hD hc ea ga h V g he hk t kt u ku n)).2 u (K.refl u) _ _

theorem sigCand_compat (t : K.P) (kt : K.le t q) :
    Compat (b t _ (sigFst hD hc ea ga h V g he hk t kt).1 ((hD _ _ _).2 (sigFst hD hc ea ga h V g he hk t kt).2.1))
      t (K.refl t) (Cover.res kt V) (fun u ku n => sigCand hD hc ea ga cbb h V g he hk t kt u ku n) := by
  intro u ku n w kw n'
  have Eu := eq_mono _ _ _ _ _ (sigFst_eq hD hc ea ga h V g he hk t kt u ku n) w kw
  have Ew := sigFst_eq hD hc ea ga h V g he hk t kt w (K.trans kw ku) n'
  have W := ((he u (K.trans ku kt) n) u (K.refl u)).2 w kw
  have st := sig_top hc ea (el_mono _ (he u (K.trans ku kt) n) w kw) (he w (K.trans (K.trans kw ku) kt) n')
    (hk u (K.trans ku kt) n w kw n')
  have e₁ := hc u _ _ ((g u (K.trans ku kt) n) u (K.refl u)).2.1.down w kw _
    ((g u (K.trans ku kt) n) w kw).2.1.down W.1
  have e₂ := hc w _ _ ((g u (K.trans ku kt) n) w kw).2.1.down w (K.refl w) _
    ((g w (K.trans (K.trans kw ku) kt) n') w (K.refl w)).2.1.down st.1
  have T := rel_trans _ (b w _ ((g u (K.trans ku kt) n) w kw).1 ((g u (K.trans ku kt) n) w kw).2.1.down) _ e₁ e₂
    W.2 st.2
  exact rel_trans _ (b u _ ((g u (K.trans ku kt) n) u (K.refl u)).1
      ((g u (K.trans ku kt) n) u (K.refl u)).2.1.down) _ Eu (eq_symm _ _ Eu)
    (rel_symm _ _ (rel_mono _ _ u _ _ _ _ (sigCand_spec hD hc ea ga cbb h V g he hk t kt u ku n).2 w kw))
    (rel_trans _ (b w _ ((g w (K.trans (K.trans kw ku) kt) n') w (K.refl w)).1
        ((g w (K.trans (K.trans kw ku) kt) n') w (K.refl w)).2.1.down) _ (eq_trans _ _ _ e₁ e₂) (eq_symm _ _ Ew) T
      (sigCand_spec hD hc ea ga cbb h V g he hk t kt w (K.trans kw ku) n').2)

/-- The amalgamation in a sum at a stage, with its properties: the first components are amalgamated, and the second
components are cast to the code at the amalgamation and amalgamated there. -/
def sigGlAt (t : K.P) (kt : K.le t q) :
    {z : (x : Sec.{v, u} L t (K.trans kt h)) × (d : PLift (D t _ x)) × Sec.{v, u} (M t _ x d.down) t (K.refl t) //
      el (b t _ z.1 z.2.1.down) t (K.refl t) z.2.2 ∧
      ∀ u (ku : K.le u t) (n : V.C u (K.trans ku kt)),
        rel a a u _ _ ((g u (K.trans ku kt) n) u (K.refl u)).1 (rs z.1 ku) ∧
        rel (b u _ ((g u (K.trans ku kt) n) u (K.refl u)).1 ((g u (K.trans ku kt) n) u (K.refl u)).2.1.down)
          (b t _ z.1 z.2.1.down) u (K.refl u) ku ((g u (K.trans ku kt) n) u (K.refl u)).2.2 (rs z.2.2 ku)} :=
  let Y := gb t _ (sigFst hD hc ea ga h V g he hk t kt).1 ((hD _ _ _).2 (sigFst hD hc ea ga h V g he hk t kt).2.1)
    t (K.refl t) (Cover.res kt V) (fun u ku n => sigCand hD hc ea ga cbb h V g he hk t kt u ku n)
    (fun u ku n => (sigCand_spec hD hc ea ga cbb h V g he hk t kt u ku n).1)
    (sigCand_compat hD hc ea ga cbb h V g he hk t kt)
  ⟨⟨(sigFst hD hc ea ga h V g he hk t kt).1, ⟨(hD _ _ _).2 (sigFst hD hc ea ga h V g he hk t kt).2.1⟩, Y.1⟩,
    Y.2.1, fun u ku n => ⟨(sigFst hD hc ea ga h V g he hk t kt).2.2 u ku n,
      rel_trans _ (b t _ (sigFst hD hc ea ga h V g he hk t kt).1
          ((hD _ _ _).2 (sigFst hD hc ea ga h V g he hk t kt).2.1)) _
        (eq_symm _ _ (sigFst_eq hD hc ea ga h V g he hk t kt u ku n))
        (eq_left _ _ (sigFst_eq hD hc ea ga h V g he hk t kt u ku n))
        (sigCand_spec hD hc ea ga cbb h V g he hk t kt u ku n).2 (Y.2.2 u ku n)⟩⟩

theorem glSigma_el :
    el (.sigma D a b) q h (fun t kt => (sigGlAt hD hc ea ga gb cbb h V g he hk t kt).1) := by
  refine fun t kt => ⟨(sigGlAt hD hc ea ga gb cbb h V g he hk t kt).2.1, fun t' kt' => ?_⟩
  have key : ∀ u (ku : K.le u t') (n : V.C u (K.trans ku (K.trans kt' kt))),
      rel a a u _ _ (rs (sigGlAt hD hc ea ga gb cbb h V g he hk t kt).1.1 (K.trans ku kt'))
          (rs (sigGlAt hD hc ea ga gb cbb h V g he hk t' (K.trans kt' kt)).1.1 ku) ∧
        rel (b t _ (sigGlAt hD hc ea ga gb cbb h V g he hk t kt).1.1
            (sigGlAt hD hc ea ga gb cbb h V g he hk t kt).1.2.1.down)
          (b t' _ (sigGlAt hD hc ea ga gb cbb h V g he hk t' (K.trans kt' kt)).1.1
            (sigGlAt hD hc ea ga gb cbb h V g he hk t' (K.trans kt' kt)).1.2.1.down) u (K.trans ku kt') ku
          (rs (sigGlAt hD hc ea ga gb cbb h V g he hk t kt).1.2.2 (K.trans ku kt'))
          (rs (sigGlAt hD hc ea ga gb cbb h V g he hk t' (K.trans kt' kt)).1.2.2 ku) := by
    intro u ku n
    have F := (sigGlAt hD hc ea ga gb cbb h V g he hk t kt).2.2 u (K.trans ku kt') n
    have F' := (sigGlAt hD hc ea ga gb cbb h V g he hk t' (K.trans kt' kt)).2.2 u ku n
    have E := hc t _ _ (sigGlAt hD hc ea ga gb cbb h V g he hk t kt).1.2.1.down u (K.trans ku kt') _
      ((g u (K.trans ku (K.trans kt' kt)) n) u (K.refl u)).2.1.down (rel_symm _ _ F.1)
    have E' := hc t' _ _ (sigGlAt hD hc ea ga gb cbb h V g he hk t' (K.trans kt' kt)).1.2.1.down u ku _
      ((g u (K.trans ku (K.trans kt' kt)) n) u (K.refl u)).2.1.down (rel_symm _ _ F'.1)
    exact ⟨rel_trans a a a (ea u _) (ea u _) (rel_symm _ _ F.1) F'.1,
      rel_trans _ (b u _ ((g u (K.trans ku (K.trans kt' kt)) n) u (K.refl u)).1
        ((g u (K.trans ku (K.trans kt' kt)) n) u (K.refl u)).2.1.down) _ E (eq_symm _ _ E') (rel_symm _ _ F.2) F'.2⟩
  exact ⟨rel_loc _ _ _ _ _ _ _ (Loc.of_cover (Cover.res (K.trans kt' kt) V) fun u ku n => Loc.unit fun w kw =>
      rel_mono a a u _ _ _ _ (key u ku n).1 w kw),
    rel_loc _ _ _ _ _ _ _ (Loc.of_cover (Cover.res (K.trans kt' kt) V) fun u ku n => Loc.unit fun w kw =>
      rel_mono _ _ u _ _ _ _ (key u ku n).2 w kw)⟩

theorem glSigma_spec (s : K.P) (k : K.le s q) (n : V.C s k) :
    rel (.sigma D a b) (.sigma D a b) s (K.trans k h) (K.trans k h) (g s k n)
      (rs (h := h) (fun t kt => (sigGlAt hD hc ea ga gb cbb h V g he hk t kt).1) k) := by
  refine rel_sig_of_el hc ea (he s k n) (el_mono _ (glSigma_el hD hc ea ga gb cbb h V g he hk) s k) fun w kw => ?_
  have key : ∀ u (ku : K.le u w) (n' : V.C u (K.trans ku (K.trans kw k))),
      rel a a u _ _ (rs ((g s k n) w kw).1 ku)
          (rs (sigGlAt hD hc ea ga gb cbb h V g he hk w (K.trans kw k)).1.1 ku) ∧
        rel (b w _ ((g s k n) w kw).1 ((g s k n) w kw).2.1.down)
          (b w _ (sigGlAt hD hc ea ga gb cbb h V g he hk w (K.trans kw k)).1.1
            (sigGlAt hD hc ea ga gb cbb h V g he hk w (K.trans kw k)).1.2.1.down) u ku ku
          (rs ((g s k n) w kw).2.2 ku) (rs (sigGlAt hD hc ea ga gb cbb h V g he hk w (K.trans kw k)).1.2.2 ku) := by
    intro u ku n'
    have W := ((he s k n) w kw).2 u ku
    have st := sig_top hc ea (el_mono _ (he s k n) u (K.trans ku kw)) (he u (K.trans ku (K.trans kw k)) n')
      (hk s k n u (K.trans ku kw) n')
    have F := (sigGlAt hD hc ea ga gb cbb h V g he hk w (K.trans kw k)).2.2 u ku n'
    have e₁ := hc w _ _ ((g s k n) w kw).2.1.down u ku _ ((g s k n) u (K.trans ku kw)).2.1.down W.1
    have e₂ := hc u _ _ ((g s k n) u (K.trans ku kw)).2.1.down u (K.refl u) _
      ((g u (K.trans ku (K.trans kw k)) n') u (K.refl u)).2.1.down st.1
    have e₃ := hc w _ _ (sigGlAt hD hc ea ga gb cbb h V g he hk w (K.trans kw k)).1.2.1.down u ku _
      ((g u (K.trans ku (K.trans kw k)) n') u (K.refl u)).2.1.down (rel_symm _ _ F.1)
    exact ⟨rel_trans a a a (ea u _) (ea u _) (rel_trans a a a (ea u _) (ea u _) W.1 st.1) F.1,
      rel_trans _ (b u _ ((g s k n) u (K.trans ku kw)).1 ((g s k n) u (K.trans ku kw)).2.1.down) _ e₁
        (eq_trans _ _ _ e₂ (eq_symm _ _ e₃)) W.2
        (rel_trans _ (b u _ ((g u (K.trans ku (K.trans kw k)) n') u (K.refl u)).1
          ((g u (K.trans ku (K.trans kw k)) n') u (K.refl u)).2.1.down) _ e₂ (eq_symm _ _ e₃) st.2 F.2)⟩
  exact ⟨rel_loc _ _ _ _ _ _ _ (Loc.of_cover (Cover.res (K.trans kw k) V) fun u ku n' => Loc.unit fun w' kw' =>
      rel_mono a a u _ _ _ _ (key u ku n').1 w' kw'),
    rel_loc _ _ _ _ _ _ _ (Loc.of_cover (Cover.res (K.trans kw k) V) fun u ku n' => Loc.unit fun w' kw' =>
      rel_mono _ _ u _ _ _ _ (key u ku n').2 w' kw')⟩

end GlSigma

/-- The amalgamation in a sum. -/
def glSigma {p : K.P} {L : ∀ q, K.le q p → Type (max v u)} {D : ∀ q (h : K.le q p), Sec.{v, u} L q h → Prop}
    {M : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h), D q h x → ∀ s, K.le s q → Type (max v u)}
    {a : Cd Bs p L} {b : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h) (d : D q h x), Cd Bs q (M q h x d)}
    (hD : ∀ q h x, D q h x ↔ el a q h x) (hc : Coh a b) (ea : ∀ q (h : K.le q p), eq a a q h h) (ga : Gl a)
    (gb : ∀ q h x d, Gl (b q h x d))
    (cbb : ∀ s (hs : K.le s p) x d t (kt : K.le t s) x' d',
      eq (b s hs x d) (b t (K.trans kt hs) x' d') t kt (K.refl t) →
      Half (b t (K.trans kt hs) x' d') (b s hs x d) t (K.refl t) kt) : Gl (.sigma D a b) :=
  fun _ h V g he hk => ⟨fun t kt => (sigGlAt hD hc ea ga gb cbb h V g he hk t kt).1,
    glSigma_el hD hc ea ga gb cbb h V g he hk, glSigma_spec hD hc ea ga gb cbb h V g he hk⟩

/-- Every code of the universe has amalgamations, hereditarily: by recursion on the code, with the cast on the
codes inside it. -/
def hg : {p : K.P} → {L : ∀ q, K.le q p → Type (max v u)} → (c : Cd Bs p L) → Ok c → HG c
  | _, _, .base t, o => glBase S t o
  | _, _, .pi _ a b, o =>
    let Hb := fun q h x d => hg (b q h x d) (o.2.2.1 q h x d)
    ⟨glPi o.2.1 o.2.2.2 (fun q h x d => HG.top _ (Hb q h x d))
      (fun s hs x d t kt x' d' e => (castWith S (b s hs x d) (Hb s hs x d) (o.2.2.1 s hs x d) (b t _ x' d')
        (Hb t _ x' d') (o.2.2.1 t _ x' d') t kt (K.refl t) e).2), hg a o.1, Hb⟩
  | _, _, .sigma _ a b, o =>
    let Ha := hg a o.1
    let Hb := fun q h x d => hg (b q h x d) (o.2.2.1 q h x d)
    ⟨glSigma o.2.1 o.2.2.2 (fun q h => ok_refl a o.1 q h) (HG.top _ Ha) (fun q h x d => HG.top _ (Hb q h x d))
      (fun s hs x d t kt x' d' e => (castWith S (b s hs x d) (Hb s hs x d) (o.2.2.1 s hs x d) (b t _ x' d')
        (Hb t _ x' d') (o.2.2.1 t _ x' d') t kt (K.refl t) e).2), Ha, Hb⟩
  | _, _, .prf G, o => glPrf G o
  | _, _, .w _ a b _, o => ⟨glW o, hg a o.1, fun q h x d => hg (b q h x d) (o.2.2.1 q h x d)⟩
  | _, _, .quot _ a _, o => ⟨glQuot o, hg a o.1⟩
  | _, _, .glue _ φ, o =>
    let H := fun q h m => hg (φ q h m) (o.1 q h m)
    ⟨glGlue o (fun s hs m => HG.top _ (H s hs m))
      (fun s hs m t kt m' => (castWith S (φ s hs m) (H s hs m) (o.1 s hs m) (φ t _ m') (H t _ m') (o.1 t _ m')
        t kt (K.refl t) (o.2 s hs m t kt m')).2), H⟩

/-! ## The cast and the deciding lemmas -/

section Cast

variable {p p' p'' : K.P} {L : ∀ q, K.le q p → Type (max v u)} {L' : ∀ q, K.le q p' → Type (max v u)}
  {L'' : ∀ q, K.le q p'' → Type (max v u)} {a : Cd Bs p L} {b : Cd Bs p' L'} {c : Cd Bs p'' L''} {q : K.P}
  {h : K.le q p} {h' : K.le q p'} {h'' : K.le q p''}

/-- The coherent elements of a code of the universe form a sheaf: compatible families have amalgamations. -/
def elGl (oa : Ok a) : Gl a :=
  HG.top a (hg S a oa)

/-- The cast between two equal codes of the universe, in both directions, at every stage below. -/
def castSpec (oa : Ok a) (ob : Ok b) (e : eq a b q h h') : CastSpec a b q h h' :=
  castWith S a (hg S a oa) oa b (hg S b ob) ob q h h' e

/-- The cast along an equality of codes. -/
def coe (oa : Ok a) (ob : Ok b) (e : eq a b q h h') (x : Sec.{v, u} L q h) (hx : el a q h x) :
    Sec.{v, u} L' q h' :=
  (castSpec S oa ob e).1.1 q (K.refl q) x hx

/-- The cast of a coherent element is a coherent element. -/
theorem coe_el (oa : Ok a) (ob : Ok b) (e : eq a b q h h') {x : Sec.{v, u} L q h} (hx : el a q h x) :
    el b q h' (coe S oa ob e x hx) :=
  ((castSpec S oa ob e).1.2 q (K.refl q) x hx).1

/-- An element is related to its cast. -/
theorem coe_rel (oa : Ok a) (ob : Ok b) (e : eq a b q h h') {x : Sec.{v, u} L q h} (hx : el a q h x) :
    rel a b q h h' x (coe S oa ob e x hx) :=
  ((castSpec S oa ob e).1.2 q (K.refl q) x hx).2

/-- The cast along the equality of a code with itself is the identity, up to the relation. -/
theorem coe_refl (oa : Ok a) (e : eq a a q h h) {x : Sec.{v, u} L q h} (hx : el a q h x) :
    rel a a q h h (coe S oa oa e x hx) x :=
  rel_symm _ _ (coe_rel S oa oa e hx)

/-- The cast is functorial, up to the relation. -/
theorem coe_trans (oa : Ok a) (ob : Ok b) (oc : Ok c) (h₁ : eq a b q h h') (h₂ : eq b c q h' h'')
    (h₃ : eq a c q h h'') {x : Sec.{v, u} L q h} (hx : el a q h x) :
    rel c c q h'' h'' (coe S ob oc h₂ (coe S oa ob h₁ x hx) (coe_el S oa ob h₁ hx)) (coe S oa oc h₃ x hx) :=
  rel_trans c a c (eq_symm _ _ h₃) h₃
    (rel_symm _ _ (rel_trans a b c h₁ h₂ (coe_rel S oa ob h₁ hx) (coe_rel S ob oc h₂ (coe_el S oa ob h₁ hx))))
    (coe_rel S oa oc h₃ hx)

/-- The cast respects the relation. -/
theorem coe_congr (oa : Ok a) (ob : Ok b) (e : eq a b q h h') {x x' : Sec.{v, u} L q h} (hx : el a q h x)
    (hx' : el a q h x') (r : rel a a q h h x x') :
    rel b b q h' h' (coe S oa ob e x hx) (coe S oa ob e x' hx') :=
  rel_trans b a b (eq_symm _ _ e) e (rel_symm _ _ (coe_rel S oa ob e hx))
    (rel_trans a a b (eq_left _ _ e) e r (coe_rel S oa ob e hx'))

/-- The cast commutes with restriction, up to the relation. -/
theorem coe_res (oa : Ok a) (ob : Ok b) (e : eq a b q h h') {x : Sec.{v, u} L q h} (hx : el a q h x) (s : K.P)
    (k : K.le s q) :
    rel b b s (K.trans k h') (K.trans k h') (rs (coe S oa ob e x hx) k)
      (coe S oa ob (eq_mono a b q h h' e s k) (rs x k) (el_mono a hx s k)) :=
  rel_trans b a b (eq_symm _ _ (eq_mono a b q h h' e s k)) (eq_mono a b q h h' e s k)
    (rel_symm _ _ (rel_mono a b q h h' _ _ (coe_rel S oa ob e hx) s k))
    (coe_rel S oa ob (eq_mono a b q h h' e s k) (el_mono a hx s k))

end Cast

section Congr

variable {p p' : K.P} {L : ∀ q, K.le q p → Type (max v u)} {L' : ∀ q, K.le q p' → Type (max v u)}
  {D : ∀ q (h : K.le q p), Sec.{v, u} L q h → Prop}
  {M : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h), D q h x → ∀ s, K.le s q → Type (max v u)}
  {D' : ∀ q (h : K.le q p'), Sec.{v, u} L' q h → Prop}
  {M' : ∀ q (h : K.le q p') (x : Sec.{v, u} L' q h), D' q h x → ∀ s, K.le s q → Type (max v u)}
  {a : Cd Bs p L} {b : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h) (d : D q h x), Cd Bs q (M q h x d)}
  {a' : Cd Bs p' L'} {b' : ∀ q (h : K.le q p') (x : Sec.{v, u} L' q h) (d : D' q h x), Cd Bs q (M' q h x d)}
  {q : K.P} {h : K.le q p} {h' : K.le q p'}

include S in
/-- The body of the equality of two products or sums of the universe, from equal domains and equal codes of the
families at related arguments at every stage. The clause that every element is related to one of the other domain
is proved by the cast. -/
theorem eqB_intro (oa : Ok a) (oa' : Ok a') (hD : ∀ q h x, D q h x ↔ el a q h x) (hc : Coh a b)
    (hD' : ∀ q h x, D' q h x ↔ el a' q h x) (hc' : Coh a' b') (E : eq a a' q h h')
    (eb : ∀ s (k : K.le s q) x x' d d', rel a a' s (K.trans k h) (K.trans k h') x x' →
      eq (b s _ x d) (b' s _ x' d') s (K.refl s) (K.refl s)) : EqB a b a' b' q h h' :=
  Loc.unit fun s k => ⟨eq_mono a a' q h h' E s k,
    fun t kt => ⟨fun x x' d d' r => eq_trans _ _ _ (coh_res hD hc s _ x d t kt)
        (eb t (K.trans kt k) (rs x kt) x' (dom_mono hD d kt) d' r),
      fun x x' d d' r => eq_trans _ _ _ (eb t (K.trans kt k) x (rs x' kt) d (dom_mono hD' d' kt) r)
        (eq_symm _ _ (coh_res hD' hc' s _ x' d' t kt))⟩,
    fun x d => Loc.unit fun t kt =>
      ⟨(castSpec S oa oa' E).1.1 t (K.trans kt k) (rs x kt) (el_mono a ((hD _ _ _).1 d) t kt),
        (hD' _ _ _).2 ((castSpec S oa oa' E).1.2 t (K.trans kt k) (rs x kt) (el_mono a ((hD _ _ _).1 d) t kt)).1,
        ((castSpec S oa oa' E).1.2 t (K.trans kt k) (rs x kt) (el_mono a ((hD _ _ _).1 d) t kt)).2⟩,
    fun x' d' => Loc.unit fun t kt =>
      ⟨(castSpec S oa oa' E).2.1 t (K.trans kt k) (rs x' kt) (el_mono a' ((hD' _ _ _).1 d') t kt),
        (hD _ _ _).2 ((castSpec S oa oa' E).2.2 t (K.trans kt k) (rs x' kt)
          (el_mono a' ((hD' _ _ _).1 d') t kt)).1,
        rel_symm _ _ ((castSpec S oa oa' E).2.2 t (K.trans kt k) (rs x' kt)
          (el_mono a' ((hD' _ _ _).1 d') t kt)).2⟩⟩

include S in
/-- The product former respects the equality of codes. The codes `a`, `a'` and the codes of the families may be
glued codes, each with its own cover. -/
theorem pi_congr (o : Ok (.pi D a b)) (o' : Ok (.pi D' a' b')) (E : eq a a' q h h')
    (eb : ∀ s (k : K.le s q) x x' d d', rel a a' s (K.trans k h) (K.trans k h') x x' →
      eq (b s _ x d) (b' s _ x' d') s (K.refl s) (K.refl s)) : eq (.pi D a b) (.pi D' a' b') q h h' :=
  eqB_intro S o.1 o'.1 o.2.1 o.2.2.2 o'.2.1 o'.2.2.2 E eb

include S in
/-- The sum former respects the equality of codes. -/
theorem sigma_congr (o : Ok (.sigma D a b)) (o' : Ok (.sigma D' a' b')) (E : eq a a' q h h')
    (eb : ∀ s (k : K.le s q) x x' d d', rel a a' s (K.trans k h) (K.trans k h') x x' →
      eq (b s _ x d) (b' s _ x' d') s (K.refl s) (K.refl s)) : eq (.sigma D a b) (.sigma D' a' b') q h h' :=
  eqB_intro S o.1 o'.1 o.2.1 o.2.2.2 o'.2.1 o'.2.2.2 E eb

end Congr

section CongrW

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
  {q : K.P} {h : K.le q p} {h' : K.le q p'}

include S in
/-- A W-type is a code of the universe when its code of shapes and its codes of positions are, the family of the
codes of positions is coherent and the predicates `D` and `E` are the elements. The totality of the positions at
related shapes is proved by the cast. -/
theorem w_ok (oa : Ok a) (hD : ∀ q h x, D q h x ↔ el a q h x) (ob : ∀ q h x d, Ok (b q h x d)) (hc : Coh a b)
    (hE : ∀ q h x d s k y, E q h x d s k y ↔ el (b q h x d) s k y) : Ok (.w D a b E) :=
  ⟨oa, hD, ob, hc, hE, fun s hs x d s' hs' x' d' t kt kt' r y hy => Loc.unit fun w kw =>
    have e := coh2 hD hc s hs x d s' hs' x' d' t kt kt' r
    ⟨rs (coe S (ob s hs x d) (ob s' hs' x' d') e y hy) kw,
      el_mono _ (coe_el S (ob s hs x d) (ob s' hs' x' d') e hy) w kw,
      rel_mono _ _ t _ _ _ _ (coe_rel S (ob s hs x d) (ob s' hs' x' d') e hy) w kw⟩⟩

include S in
/-- The W-type former respects the equality of codes. The clauses that every shape and every position is related to
one of the other code are proved by the cast. -/
theorem w_congr (o : Ok (.w D a b E)) (o' : Ok (.w D' a' b' E')) (E₀ : eq a a' q h h')
    (eb : ∀ s (k : K.le s q) x x' d d', rel a a' s (K.trans k h) (K.trans k h') x x' →
      eq (b s _ x d) (b' s _ x' d') s (K.refl s) (K.refl s)) : eq (.w D a b E) (.w D' a' b' E') q h h' := by
  have ebb : ∀ t (_ : K.le t q) s (hs : K.le s p) (x : Sec.{v, u} L s hs) (d : D s hs x) s' (hs' : K.le s' p')
      (x' : Sec.{v, u} L' s' hs') (d' : D' s' hs' x') (kt : K.le t s) (kt' : K.le t s'),
      rel a a' t (K.trans kt hs) (K.trans kt' hs') (rs x kt) (rs x' kt') →
      eq (b s hs x d) (b' s' hs' x' d') t kt kt' := fun t k s hs x d s' hs' x' d' kt kt' r =>
    eq_trans _ (b t _ (rs x kt) (dom_mono o.2.1 d kt)) _ (coh_res o.2.1 o.2.2.2.1 s hs x d t kt)
      (eq_trans _ (b' t _ (rs x' kt') (dom_mono o'.2.1 d' kt')) _
        (eb t k (rs x kt) (rs x' kt') (dom_mono o.2.1 d kt) (dom_mono o'.2.1 d' kt') r)
        (eq_symm _ _ (coh_res o'.2.1 o'.2.2.2.1 s' hs' x' d' t kt')))
  exact Loc.unit fun t k => ⟨eq_mono a a' q h h' E₀ t k,
    fun s hs x d s' hs' x' d' kt kt' r =>
      have e₁ := ebb t k s hs x d s' hs' x' d' kt kt' r
      ⟨e₁,
        fun u ku ktu y ey => Loc.unit fun w kw =>
          have hy := el_mono _ ((o.2.2.2.2.1 _ _ _ _ _ _ _).1 ey) t ktu
          ⟨rs (coe S (o.2.2.1 s hs x d) (o'.2.2.1 s' hs' x' d') e₁ (rs y ktu) hy) kw,
            (o'.2.2.2.2.1 _ _ _ _ _ _ _).2 (el_mono _ (coe_el S _ _ e₁ hy) w kw),
            rel_mono _ _ t _ _ _ _ (coe_rel S _ _ e₁ hy) w kw⟩,
        fun u ku ktu y' ey' => Loc.unit fun w kw =>
          have hy := el_mono _ ((o'.2.2.2.2.1 _ _ _ _ _ _ _).1 ey') t ktu
          ⟨rs (coe S (o'.2.2.1 s' hs' x' d') (o.2.2.1 s hs x d) (eq_symm _ _ e₁) (rs y' ktu) hy) kw,
            (o.2.2.2.2.1 _ _ _ _ _ _ _).2 (el_mono _ (coe_el S _ _ (eq_symm _ _ e₁) hy) w kw),
            rel_symm _ _ (rel_mono _ _ t _ _ _ _ (coe_rel S _ _ (eq_symm _ _ e₁) hy) w kw)⟩⟩,
    fun s hs x d kt => Loc.unit fun w kw =>
      have hx := el_mono a ((o.2.1 _ _ _).1 d) w (K.trans kw kt)
      ⟨(castSpec S o.1 o'.1 E₀).1.1 w (K.trans kw k) (rs x (K.trans kw kt)) hx,
        (o'.2.1 _ _ _).2 ((castSpec S o.1 o'.1 E₀).1.2 w (K.trans kw k) (rs x (K.trans kw kt)) hx).1,
        ((castSpec S o.1 o'.1 E₀).1.2 w (K.trans kw k) (rs x (K.trans kw kt)) hx).2⟩,
    fun s' hs' x' d' kt' => Loc.unit fun w kw =>
      have hx := el_mono a' ((o'.2.1 _ _ _).1 d') w (K.trans kw kt')
      ⟨(castSpec S o.1 o'.1 E₀).2.1 w (K.trans kw k) (rs x' (K.trans kw kt')) hx,
        (o.2.1 _ _ _).2 ((castSpec S o.1 o'.1 E₀).2.2 w (K.trans kw k) (rs x' (K.trans kw kt')) hx).1,
        rel_symm _ _ ((castSpec S o.1 o'.1 E₀).2.2 w (K.trans kw k) (rs x' (K.trans kw kt')) hx).2⟩⟩

end CongrW

section Congr

variable {p : K.P}

/-- The codes of the universe are stable under gluing: a family of codes of the universe over a cover that is
coherent at every stage glues to a code of the universe. -/
theorem glue_ok {C : Cover K p} {Lφ : ∀ q (h : K.le q p), C.C q h → ∀ s, K.le s q → Type (max v u)}
    {φ : ∀ q (h : K.le q p) (m : C.C q h), Cd Bs q (Lφ q h m)} (o : ∀ q h m, Ok (φ q h m))
    (k : ∀ s (hs : K.le s p) (m : C.C s hs) t (kt : K.le t s) (m' : C.C t (K.trans kt hs)),
      eq (φ s hs m) (φ t (K.trans kt hs) m') t kt (K.refl t)) : Ok (.glue C φ) :=
  ⟨o, k⟩

end Congr

/-! ## The identity type, the unit type and the empty type

These are codes of proofs. The identity type of two elements of a code is the family of the propositions that the two
elements are related at a stage. -/

section Identity

variable {p p' : K.P} {L : ∀ q, K.le q p → Type (max v u)} {L' : ∀ q, K.le q p' → Type (max v u)}

/-- The identity type of two raw elements of a code at its stage: the proofs that they are related. -/
def idc (a : Cd Bs p L) (x y : Sec.{v, u} L p (K.refl p)) : Cd Bs p (fun _ _ => PUnit.{max v u + 1}) :=
  .prf (fun q h => rel a a q h h (rs x h) (rs y h))

/-- The identity type is a code of the universe, for every code and all raw elements. -/
theorem idc_ok (a : Cd Bs p L) (x y : Sec.{v, u} L p (K.refl p)) : Ok (idc a x y) :=
  ⟨fun q h H => rel_loc a a q h h (rs x h) (rs y h) H,
    fun q h H s k => rel_mono a a q h h (rs x h) (rs y h) H s k⟩

omit [Base.Strict Bs] in
/-- The identity type respects the equality of codes and the relation of elements. -/
theorem idc_congr {a : Cd Bs p L} {a' : Cd Bs p' L'} {x y : Sec.{v, u} L p (K.refl p)}
    {x' y' : Sec.{v, u} L' p' (K.refl p')} {q : K.P} {h : K.le q p} {h' : K.le q p'} (E : eq a a' q h h')
    (rx : rel a a' q h h' (rs x h) (rs x' h')) (ry : rel a a' q h h' (rs y h) (rs y' h')) :
    eq (idc a x y) (idc a' x' y') q h h' :=
  Loc.unit fun s k =>
    have Es := eq_mono a a' q h h' E s k
    have rxs := rel_mono a a' q h h' _ _ rx s k
    have rys := rel_mono a a' q h h' _ _ ry s k
    ⟨fun r => rel_trans a' a a' (eq_symm a a' Es) Es (rel_symm a a' rxs)
        (rel_trans a a a' (eq_left a a' Es) Es r rys),
      fun r' => rel_trans a a' a Es (eq_symm a a' Es) rxs
        (rel_trans a' a' a (eq_right a a' Es) (eq_symm a a' Es) r' (rel_symm a a' rys))⟩

/-- The elements of the identity type at a stage: the two elements are related at every stage below. -/
theorem el_idc (a : Cd Bs p L) (x y : Sec.{v, u} L p (K.refl p)) (q : K.P) (h : K.le q p)
    (u : Sec.{v, u} (fun _ _ => PUnit.{max v u + 1}) q h) :
    el (idc a x y) q h u ↔ ∀ s (k : K.le s q),
      rel a a s (K.trans k h) (K.trans k h) (rs x (K.trans k h)) (rs y (K.trans k h)) :=
  Iff.rfl

/-- Reflexivity: an element is identical to itself, at every stage. -/
theorem idc_refl (a : Cd Bs p L) {x : Sec.{v, u} L p (K.refl p)} (hx : el a p (K.refl p) x) (q : K.P)
    (h : K.le q p) : el (idc a x x) q h (fun _ _ => PUnit.unit) :=
  fun s k => el_rel a (el_mono a hx s (K.trans k h))

variable (Bs) in
/-- The unit type. -/
def unitc (p : K.P) : Cd Bs p (fun _ _ => PUnit.{max v u + 1}) :=
  .prf (fun _ _ => True)

variable (Bs) in
/-- The empty type: it has proofs where the empty sieve covers. -/
def emptyc (p : K.P) : Cd Bs p (fun _ _ => PUnit.{max v u + 1}) :=
  .prf (fun q _ => Bot q)

/-- The unit type is a code of the universe. -/
theorem unitc_ok (p : K.P) : Ok (unitc Bs p) :=
  ⟨fun _ _ _ => True.intro, fun _ _ _ _ _ => True.intro⟩

/-- The empty type is a code of the universe. -/
theorem emptyc_ok (p : K.P) : Ok (emptyc Bs p) :=
  ⟨fun _ _ H => Loc.join H, fun _ _ H s k => Loc.res H s k⟩

/-- Every raw element of the unit type is an element. -/
theorem el_unitc (p q : K.P) (h : K.le q p) (u : Sec.{v, u} (fun _ _ => PUnit.{max v u + 1}) q h) :
    el (unitc Bs p) q h u :=
  fun _ _ => True.intro

/-- The empty type has an element at a stage exactly when the empty sieve covers the stage. -/
theorem el_emptyc (p q : K.P) (h : K.le q p) (u : Sec.{v, u} (fun _ _ => PUnit.{max v u + 1}) q h) :
    el (emptyc Bs p) q h u ↔ Bot q :=
  ⟨fun H => H q (K.refl q), fun H s k => Loc.res H s k⟩

section Transport

variable {D : ∀ q (h : K.le q p), Sec.{v, u} L q h → Prop}
  {M : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h), D q h x → ∀ s, K.le s q → Type (max v u)}
  {a : Cd Bs p L} {B : ∀ q (h : K.le q p) (z : Sec.{v, u} L q h) (d : D q h z), Cd Bs q (M q h z d)}
  {x y : Sec.{v, u} L p (K.refl p)}

/-- The eliminator of the identity type: in a coherent family of codes, the codes at two identical elements are
equal. -/
theorem idc_transport_eq (hB : Coh a B) (dx : D p (K.refl p) x) (dy : D p (K.refl p) y)
    {u : Sec.{v, u} (fun _ _ => PUnit.{max v u + 1}) p (K.refl p)} (hu : el (idc a x y) p (K.refl p) u) :
    eq (B p (K.refl p) x dx) (B p (K.refl p) y dy) p (K.refl p) (K.refl p) :=
  hB p (K.refl p) x dx p (K.refl p) y dy (hu p (K.refl p))

variable (S : Base.Amalg Bs) (oB : ∀ q h z d, Ok (B q h z d)) (hB : Coh a B) (dx : D p (K.refl p) x)
  (dy : D p (K.refl p) y) {u : Sec.{v, u} (fun _ _ => PUnit.{max v u + 1}) p (K.refl p)}
  (hu : el (idc a x y) p (K.refl p) u)

/-- The transport along an element of the identity type, in a coherent family of codes of the universe. -/
def idcTransport (e : Sec.{v, u} (M p (K.refl p) x dx) p (K.refl p)) (he : el (B p (K.refl p) x dx) p (K.refl p) e) :
    Sec.{v, u} (M p (K.refl p) y dy) p (K.refl p) :=
  coe S (oB p (K.refl p) x dx) (oB p (K.refl p) y dy) (idc_transport_eq hB dx dy hu) e he

/-- The transport of an element is an element. -/
theorem idcTransport_el (e : Sec.{v, u} (M p (K.refl p) x dx) p (K.refl p))
    (he : el (B p (K.refl p) x dx) p (K.refl p) e) :
    el (B p (K.refl p) y dy) p (K.refl p) (idcTransport S oB hB dx dy hu e he) :=
  coe_el S (oB p (K.refl p) x dx) (oB p (K.refl p) y dy) (idc_transport_eq hB dx dy hu) he

/-- An element is related to its transport. -/
theorem idcTransport_rel (e : Sec.{v, u} (M p (K.refl p) x dx) p (K.refl p))
    (he : el (B p (K.refl p) x dx) p (K.refl p) e) :
    rel (B p (K.refl p) x dx) (B p (K.refl p) y dy) p (K.refl p) (K.refl p) e
      (idcTransport S oB hB dx dy hu e he) :=
  coe_rel S (oB p (K.refl p) x dx) (oB p (K.refl p) y dy) (idc_transport_eq hB dx dy hu) he

end Transport

end Identity

end Cd

end Sheaf.Glue
