/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Sheaf.Glue.Local

/-!
# The constant sheaves

Let `K` be a preorder with a topology and `X` a family of types. The constant presheaf of `X i` is not a sheaf: a
family of constants over a cover that takes different values on different members has no amalgamation among the
constants. The constant sheaf is the family of the local elements (`Sheaf/Glue/Local.lean`) of the constant family.

* `ConstL X i p`: the constant family of local values; `ConstE`: the raw elements that are constant; `ConstQ`: two
  raw elements, of the codes `i` and `j`, are related at a stage when `i = j` and their values at that stage agree.
* `Base.const X`: the base family with one code for every index at every stage. Two codes are equal where the
  indices are equal on a cover; related elements have equal codes (`Base.const_r_e`).
* `Base.constStrict`, `Base.Amalg.const`: the elements are the hereditarily compatible local elements with constant
  leaves; the amalgamation is the gluing of trees, the cast is the transport of the trees, glued over the cover
  where the indices are equal.
* `Base.constEl a`: the constant element. Two constant elements are related where their values are equal on a cover
  (`Base.const_r_constEl`), and every element is a constant element on a cover (`Base.const_locally_const`).
* `ConstCases`, `constCase`: case analysis into a sheaf, an instance of the elimination of local elements
  (`constCase_el`, `constCase_resp`, `constCase_constEl`, `constCase_res`, `constCase_gl`).
* `Base.bool`: the sheaf of booleans; `true` and `false` are related exactly where the empty sieve covers, and a
  family of booleans over a cover that agrees on the overlaps has an amalgamation.

The leaves of the elements have to be constant raw elements. A raw element of the constant family is a family of
values over the later stages, and the relation sees its value at the comparison stage only; so the unit of an
arbitrary raw element is hereditarily compatible (`const_pure_el_true`) and it is related to a constant element only
where the raw element takes that value on a cover (`const_r_pure_constEl`). With all raw elements as leaves the
family would be the sheaf of the functions on the later stages.
-/

set_option autoImplicit false

universe v u

namespace Sheaf.Glue

open Sheaf Sheaf.Glue.LE

variable {K : BasePreorder.{v}} [Topology K]

/-! ## A tree that is an element is related to a gluing of another family -/

section GnRight

variable {p p' : K.P} {L : ∀ q, K.le q p → Type (max v u)} {L' : ∀ q, K.le q p' → Type (max v u)}
  {E : ∀ t (k : K.le t p), Sec.{v, u} L t k → Prop}
  {Q₁ : ∀ t (k k' : K.le t p), Sec.{v, u} L t k → Sec.{v, u} L t k' → Prop}
  {Q : ∀ t (k : K.le t p) (k' : K.le t p'), Sec.{v, u} L t k → Sec.{v, u} L' t k' → Prop}

/-- A tree that is an element and is related to every component of a family over a cover is related to the gluing
of the family. The family may be of other local values: the relation `Q` between the two families absorbs the
relation `Q₁` of the first on the left. -/
theorem NR_gn_right_het (H : ∀ t k k' k'' x y z, Q₁ t k k' x y → Q t k' k'' y z → Q t k k'' x z) {s : K.P}
    {hs : K.le s p} (τ : LE.{v, u} L s hs) :
    elN E Q₁ τ → ∀ {s' : K.P} {hs' : K.le s' p'} (C' : Cover K s')
      (c' : ∀ u (k : K.le u s'), C'.C u k → LE.{v, u} L' u (K.trans k hs')) (t : K.P) (kt : K.le t s)
      (kt' : K.le t s'),
      (∀ u (ku : K.le u t) (m' : C'.C u (K.trans ku kt')), NR Q τ (c' u _ m') u (K.trans ku kt) (K.refl u)) →
      NR Q τ (.gn C' c' : LE.{v, u} L' s' hs') t kt kt' := by
  induction τ with
  | ret x => exact fun _ s' hs' C' c' t kt kt' P => Loc.unit fun u ku m' => P u ku m'
  | @gn s₀ h₀ C c ih =>
    intro e s' hs' C' c' t kt kt' P
    have elim : ∀ {s'' : K.P} {hs'' : K.le s'' p'} (τ' : LE.{v, u} L' s'' hs'') (w : K.P) (k1 : K.le w s₀)
        (k2 : K.le w s''), NR Q (.gn C c : LE.{v, u} L s₀ h₀) τ' w k1 k2 →
        Loc w (fun a ka => ∀ m : C.C a (K.trans ka k1), NR Q (c a _ m) τ' a (K.refl a) (K.trans ka k2)) := by
      intro s'' hs'' τ'
      cases τ' with
      | ret x' => exact fun w k1 k2 A => A
      | gn C'' c'' =>
        exact fun w k1 k2 A => Loc.mono (fun a ka G m =>
          ih a _ m (e.1 a _ m) C'' c'' a _ _ (fun b kb m'' => ((G b kb).1 m m''))) A
    refine Loc.unit fun u ku w kw => ⟨fun m m' => ?_, fun m m' => ?_⟩
    · exact NR_loc _ _ (Loc.mono (fun a ka G =>
        NR_trans H (e.2 u _ m a (K.trans ka kw) (C.mono u a _ (K.trans ka kw) m))
          (G (C.mono u a _ (K.trans ka kw) m))) (elim _ w _ _ (P w (K.trans kw ku) m')))
    · exact NR_loc _ _ (Loc.mono (fun a ka G =>
        NR_trans H (e.2 w _ m a ka (C.mono w a _ ka m)) (G (C.mono w a _ ka m)))
        (Loc.res (elim _ u _ _ (P u ku m')) w kw))

end GnRight

/-! ## The constant family: transport, raw elements, their relation -/

section Transport

universe w w'

variable {ι : Type w} {X : ι → Type w'}

/-- The transport of a value along an equality of indices. -/
def constTp {i j : ι} (e : i = j) (a : X i) : X j :=
  e ▸ a

theorem constTp_symm {i j : ι} (e : i = j) {a : X i} {b : X j} (H : constTp e a = b) : constTp e.symm b = a := by
  cases e
  exact H.symm

theorem constTp_trans {i j k : ι} (e : i = j) (e' : j = k) {a : X i} {b : X j} {c : X k} (H : constTp e a = b)
    (H' : constTp e' b = c) : constTp (e.trans e') a = c := by
  cases e
  cases e'
  exact H.trans H'

/-- The transport along an equality of an index with itself is the identity. -/
theorem constTp_self {i : ι} (e : i = i) {a b : X i} : constTp e a = b ↔ a = b :=
  ⟨fun H => H, fun H => H⟩

end Transport

section Raw

variable {ι : Type (max v u)} (X : ι → Type (max v u))

/-- The constant family of local values over a stage. -/
abbrev ConstL (i : ι) (p : K.P) : ∀ q, K.le q p → Type (max v u) :=
  fun _ _ => X i

/-- The raw elements of the constant family that are constant. -/
def ConstE (i : ι) {p : K.P} : ∀ t (k : K.le t p), Sec.{v, u} (ConstL.{v, u} X i p) t k → Prop :=
  fun t _ x => ∀ u (ku : K.le u t), x u ku = x t (K.refl t)

/-- The relation of the raw elements of two constant families at a stage: the indices are equal and the values at
that stage agree. -/
def ConstQ (i j : ι) {p p' : K.P} : ∀ t (k : K.le t p) (k' : K.le t p'),
    Sec.{v, u} (ConstL.{v, u} X i p) t k → Sec.{v, u} (ConstL.{v, u} X j p') t k' → Prop :=
  fun t _ _ x y => ∃ e : i = j, constTp e (x t (K.refl t)) = y t (K.refl t)

variable {X}

omit [Topology K] in
theorem ConstQ.symm {i j : ι} {p p' : K.P} {t : K.P} {k : K.le t p} {k' : K.le t p'}
    {x : Sec.{v, u} (ConstL.{v, u} X i p) t k} {y : Sec.{v, u} (ConstL.{v, u} X j p') t k'}
    (H : ConstQ.{v, u} X i j t k k' x y) : ConstQ.{v, u} X j i t k' k y x :=
  H.elim fun e A => ⟨e.symm, constTp_symm e A⟩

omit [Topology K] in
theorem ConstQ.trans {i j l : ι} {p p' p'' : K.P} {t : K.P} {k : K.le t p} {k' : K.le t p'} {k'' : K.le t p''}
    {x : Sec.{v, u} (ConstL.{v, u} X i p) t k} {y : Sec.{v, u} (ConstL.{v, u} X j p') t k'}
    {z : Sec.{v, u} (ConstL.{v, u} X l p'') t k''} (H : ConstQ.{v, u} X i j t k k' x y)
    (H' : ConstQ.{v, u} X j l t k' k'' y z) : ConstQ.{v, u} X i l t k k'' x z :=
  H.elim fun e A => H'.elim fun e' A' => ⟨e.trans e', constTp_trans e e' A A'⟩

omit [Topology K] in
/-- At one index the relation of raw elements is symmetric and transitive. -/
theorem ConstQ.per (i : ι) (p : K.P) : QPer (ConstQ.{v, u} X i i (p := p) (p' := p)) :=
  ⟨fun _ _ _ _ _ H => H.symm, fun _ _ _ _ _ _ _ H H' => H.trans H'⟩

omit [Topology K] in
/-- The constant raw elements are stable under restriction. -/
theorem ConstE.mono {i : ι} {p : K.P} {t : K.P} {k : K.le t p} {x : Sec.{v, u} (ConstL.{v, u} X i p) t k}
    (H : ConstE.{v, u} X i t k x) (u : K.P) (ku : K.le u t) : ConstE.{v, u} X i u (K.trans ku k) (rs x ku) :=
  fun w kw => (H w (K.trans kw ku)).trans (H u ku).symm

/-! ## The relation of the trees of two constant families -/

/-- The relation of trees is symmetric. -/
theorem ConstQ.nr_symm {i j : ι} {p p' : K.P} {s : K.P} {hs : K.le s p}
    {τ : LE.{v, u} (ConstL.{v, u} X i p) s hs} {s' : K.P} {hs' : K.le s' p'}
    {τ' : LE.{v, u} (ConstL.{v, u} X j p') s' hs'} {t : K.P} {kt : K.le t s} {kt' : K.le t s'}
    (A : NR (ConstQ.{v, u} X i j) τ τ' t kt kt') : NR (ConstQ.{v, u} X j i) τ' τ t kt' kt :=
  NR_mono_rel (fun _ _ _ _ _ a => ConstQ.symm a) τ' τ t kt' kt (NR_symm_mp τ τ' t kt kt' A)

/-- The relation of sections of trees is symmetric. -/
theorem ConstQ.sr_symm {i j : ι} {p p' : K.P} {q : K.P} {h : K.le q p} {h' : K.le q p'}
    {z : Sec.{v, u} (LE.{v, u} (ConstL.{v, u} X i p)) q h} {z' : Sec.{v, u} (LE.{v, u} (ConstL.{v, u} X j p')) q h'}
    (A : SR (ConstQ.{v, u} X i j) z z') : SR (ConstQ.{v, u} X j i) z' z :=
  Loc.mono (fun _ _ G t kt => ⟨ConstQ.nr_symm (G t kt).2, ConstQ.nr_symm (G t kt).1⟩) A

/-- Related trees have equal indices on a cover: every cover of a gluing has a member on a cover. -/
theorem ConstQ.nr_eq {i j : ι} {p p' : K.P} {s : K.P} {hs : K.le s p} (τ : LE.{v, u} (ConstL.{v, u} X i p) s hs) :
    ∀ {s' : K.P} {hs' : K.le s' p'} (τ' : LE.{v, u} (ConstL.{v, u} X j p') s' hs') (t : K.P) (kt : K.le t s)
      (kt' : K.le t s'), NR (ConstQ.{v, u} X i j) τ τ' t kt kt' → Loc t (fun _ _ => i = j) := by
  induction τ with
  | ret x =>
    intro s' hs' τ'
    induction τ' with
    | ret x' => exact fun t kt kt' H => Loc.mono (fun _ _ G => G.elim fun e _ => e) H
    | gn C' c' ih =>
      exact fun t kt kt' H => Loc.join (G := fun _ _ => i = j) (Loc.of_cover_all (Cover.res kt' C')
        (Loc.mono (fun u ku G m' => ih u _ m' u _ _ (G m')) H))
  | gn C c ih =>
    intro s' hs' τ'
    cases τ' with
    | ret x' =>
      exact fun t kt kt' H => Loc.join (G := fun _ _ => i = j) (Loc.of_cover_all (Cover.res kt C)
        (Loc.mono (fun u ku G m => ih u _ m (.ret x') u _ _ (G m)) H))
    | gn C' c' =>
      exact fun t kt kt' H => Loc.join (G := fun _ _ => i = j) (Loc.of_cover_all (Cover.res kt C)
        (Loc.of_cover_all (Cover.res kt' C')
          (Loc.mono (fun u ku G m' m => ih u _ m (c' u _ m') u _ _ ((G u (K.refl u)).1 m m')) H)))

/-- Two raw elements of constant values that are equal are related as trees, at any stages. -/
theorem ConstQ.nr_ret_const {i : ι} {p : K.P} {s : K.P} {hs : K.le s p}
    {τ : LE.{v, u} (ConstL.{v, u} X i p) s hs} {a : X i} {s₁ : K.P} {hs₁ : K.le s₁ p} {s₂ : K.P}
    {hs₂ : K.le s₂ p} {t : K.P} {kt : K.le t s} {k₁ : K.le t s₁} (k₂ : K.le t s₂)
    (A : NR (ConstQ.{v, u} X i i) τ (.ret (fun _ _ => a) : LE.{v, u} (ConstL.{v, u} X i p) s₁ hs₁) t kt k₁) :
    NR (ConstQ.{v, u} X i i) τ (.ret (fun _ _ => a) : LE.{v, u} (ConstL.{v, u} X i p) s₂ hs₂) t kt k₂ :=
  (ConstQ.per i p).nr_trans A
    (show NR (ConstQ.{v, u} X i i) (.ret (fun _ _ => a) : LE.{v, u} (ConstL.{v, u} X i p) s₁ hs₁)
        (.ret (fun _ _ => a) : LE.{v, u} (ConstL.{v, u} X i p) s₂ hs₂) t k₁ k₂ from
      Loc.unit fun _ _ => ⟨rfl, rfl⟩)

/-! ## The transport of trees -/

/-- The transport of a tree of the constant family along an equality of indices, to another stage of the code. -/
def LE.constTr {i j : ι} (e : i = j) {p p' : K.P} :
    {s : K.P} → {hs : K.le s p} → LE.{v, u} (ConstL.{v, u} X i p) s hs → (hs' : K.le s p') →
      LE.{v, u} (ConstL.{v, u} X j p') s hs'
  | _, _, .ret x, _ => .ret (fun t k => constTp e (x t k))
  | _, _, .gn C c, hs' => .gn C (fun u k m => LE.constTr e (c u k m) (K.trans k hs'))

/-- A tree is related to the transport of every tree it is related to. -/
theorem ConstQ.nr_constTr_right {i j l : ι} (e : j = l) {p p' p'' : K.P} {s : K.P} {hs : K.le s p}
    (τ : LE.{v, u} (ConstL.{v, u} X i p) s hs) :
    ∀ {s' : K.P} {hs' : K.le s' p'} (τ' : LE.{v, u} (ConstL.{v, u} X j p') s' hs') (hs'' : K.le s' p'') (t : K.P)
      (kt : K.le t s) (kt' : K.le t s'),
      NR (ConstQ.{v, u} X i j) τ τ' t kt kt' → NR (ConstQ.{v, u} X i l) τ (LE.constTr e τ' hs'') t kt kt' := by
  induction τ with
  | ret x =>
    intro s' hs' τ'
    induction τ' with
    | ret x' =>
      exact fun hs'' t kt kt' H =>
        Loc.mono (fun u ku G => G.elim fun e₀ a => ⟨e₀.trans e, constTp_trans e₀ e a rfl⟩) H
    | gn C' c' ih => exact fun hs'' t kt kt' H => Loc.mono (fun u ku G m' => ih u _ m' _ u _ _ (G m')) H
  | gn C c ih =>
    intro s' hs' τ'
    cases τ' with
    | ret x' => exact fun hs'' t kt kt' H => Loc.mono (fun u ku G m => ih u _ m (.ret x') hs'' u _ _ (G m)) H
    | gn C' c' =>
      exact fun hs'' t kt kt' H => Loc.mono (fun u ku G w kw =>
        ⟨fun m m' => ih _ _ m _ _ _ _ _ ((G w kw).1 m m'), fun m m' => ih _ _ m _ _ _ _ _ ((G w kw).2 m m')⟩) H

/-- The transports of related trees are related. -/
theorem ConstQ.nr_constTr {i i' j j' : ι} (e : i = i') (e' : j = j') {p p' p₁ p₁' : K.P} {s : K.P} {hs : K.le s p}
    {τ : LE.{v, u} (ConstL.{v, u} X i p) s hs} {s' : K.P} {hs' : K.le s' p'}
    {τ' : LE.{v, u} (ConstL.{v, u} X j p') s' hs'} (hs₁ : K.le s p₁) (hs₁' : K.le s' p₁') {t : K.P}
    {kt : K.le t s} {kt' : K.le t s'} (A : NR (ConstQ.{v, u} X i j) τ τ' t kt kt') :
    NR (ConstQ.{v, u} X i' j') (LE.constTr e τ hs₁) (LE.constTr e' τ' hs₁') t kt kt' :=
  ConstQ.nr_symm (ConstQ.nr_constTr_right e _ _ hs₁ t kt' kt
    (ConstQ.nr_symm (ConstQ.nr_constTr_right e' τ τ' hs₁' t kt kt' A)))

/-- The transport of a tree that is an element is an element. -/
theorem elN_constTr {i j : ι} (e : i = j) {p p' : K.P} {s : K.P} {hs : K.le s p}
    (τ : LE.{v, u} (ConstL.{v, u} X i p) s hs) :
    elN (ConstE.{v, u} X i) (ConstQ.{v, u} X i i) τ → ∀ hs' : K.le s p',
      elN (ConstE.{v, u} X j) (ConstQ.{v, u} X j j) (LE.constTr e τ hs') := by
  induction τ with
  | ret x => exact fun a hs' u ku => congrArg (constTp e) (a u ku)
  | gn C c ih =>
    exact fun a hs' => ⟨fun u k m => ih u k m (a.1 u k m) _,
      fun u k m w kw m' => ConstQ.nr_constTr e e _ _ (a.2 u k m w kw m')⟩

end Raw

/-! ## The base family -/

section Const

variable {ι : Type (max v u)} (X : ι → Type (max v u))

/-- The constant sheaves of a family of types as a base family: one code for every index at every stage; a local
value of the code `i` is a local element of the constant family of `X i`. Two codes are equal where their indices are
equal on a cover. -/
def Base.const : Base.{v, u} K where
  T := fun _ => ι
  L := fun {p} i => LE.{v, u} (ConstL.{v, u} X i p)
  r := fun i j _ _ _ z z' => SR (ConstQ.{v, u} X i j) z z'
  e := fun i j q _ _ => Loc q (fun _ _ => i = j)
  r_mono := fun H s k => SR_mono H s k
  r_loc := fun H => SR_loc H
  e_mono := fun {_ _ i j _ _ _} H s k => Loc.res (G := fun _ _ => i = j) H s k
  e_loc := fun {_ _ i j _ _ _} H => Loc.join (G := fun _ _ => i = j) H
  r_symm := fun H => ConstQ.sr_symm H
  e_symm := fun H => Loc.mono (fun _ _ e => e.symm) H
  eE := fun A B => Loc.mono (fun _ _ G => G.1.symm.trans G.2) (Loc.and A B)
  eT := fun A B => Loc.mono (fun _ _ G => G.1.trans G.2) (Loc.and A B)
  rE := fun {_ _ _ i j l _ _ _ _ _ _ _} _ _ A B => SR_trans (Q₁₂ := ConstQ.{v, u} X j i)
    (Q₂₃ := ConstQ.{v, u} X i l) (Q₁₃ := ConstQ.{v, u} X j l) (fun _ _ _ _ _ _ _ a b => ConstQ.trans a b)
    (ConstQ.sr_symm A) B
  rT := fun {_ _ _ i j l _ _ _ _ _ _ _} _ _ A B => SR_trans (Q₁₂ := ConstQ.{v, u} X i j)
    (Q₂₃ := ConstQ.{v, u} X j l) (Q₁₃ := ConstQ.{v, u} X i l) (fun _ _ _ _ _ _ _ a b => ConstQ.trans a b) A B

/-- Related raw elements of two codes: the codes are equal. For different indices the relation holds exactly where
the empty sieve covers. -/
theorem Base.const_r_e {p p' : K.P} (i j : ι) (q : K.P) (h : K.le q p) (h' : K.le q p')
    (z : Sec.{v, u} ((Base.const.{v, u} X (K := K)).L i) q h)
    (z' : Sec.{v, u} ((Base.const.{v, u} X (K := K)).L j) q h')
    (H : (Base.const.{v, u} X (K := K)).r i j q h h' z z') : (Base.const.{v, u} X (K := K)).e i j q h h' :=
  Loc.join (G := fun _ _ => i = j)
    (Loc.mono (fun s _ G => ConstQ.nr_eq _ _ s _ _ (G s (K.refl s)).1) H)

/-- The elements of the constant sheaves: the hereditarily compatible local elements whose leaves are constant raw
elements. -/
instance Base.constStrict : Base.Strict (Base.const.{v, u} X (K := K)) where
  el := fun i _ _ z => elS (ConstE.{v, u} X i) (ConstQ.{v, u} X i i) z
  el_mono := fun H _ k => elS_mono H k
  el_rel := fun {_ i _ _ _} H => elS_SR (E := ConstE.{v, u} X i) (Q := ConstQ.{v, u} X i i)
    (fun _ _ _ _ _ a => ConstQ.symm a) H

/-- The cast of a section of trees along an equality of indices that holds on a cover: at every stage, the gluing
over the cover where the equality holds of the transports of the trees. -/
def Base.constCast {p p' : K.P} (i j : ι) (q : K.P) (h : K.le q p) (h' : K.le q p')
    (E : Loc q (fun _ _ => i = j)) (z : Sec.{v, u} (LE.{v, u} (ConstL.{v, u} X i p)) q h) :
    Sec.{v, u} (LE.{v, u} (ConstL.{v, u} X j p')) q h' :=
  fun _ k => .gn (Cover.res k (Loc.toCover E))
    (fun u ku m => LE.constTr (m.2 u (K.refl u)) (z u (K.trans ku k)) (K.trans (K.trans ku k) h'))

variable {X}

/-- The cast of an element is an element. -/
theorem Base.constCast_el {p p' : K.P} {i j : ι} {q : K.P} {h : K.le q p} (h' : K.le q p')
    (E : Loc q (fun _ _ => i = j)) {z : Sec.{v, u} (LE.{v, u} (ConstL.{v, u} X i p)) q h}
    (hz : elS (ConstE.{v, u} X i) (ConstQ.{v, u} X i i) z) :
    elS (ConstE.{v, u} X j) (ConstQ.{v, u} X j j) (Base.constCast.{v, u} X i j q h h' E z) :=
  fun _ _ => ⟨(⟨fun u _ _ => elN_constTr _ _ (hz u _).1 _,
      fun u _ _ w kw _ => ConstQ.nr_constTr _ _ _ _ ((hz u _).2 w kw)⟩ : _ ∧ _),
    fun _ _ => Loc.unit fun u _ w kw =>
      ⟨fun _ _ => ConstQ.nr_constTr _ _ _ _ ((hz u _).2 w kw),
        fun _ _ => ConstQ.nr_constTr _ _ _ _ ((ConstQ.per i p).nr_symm ((hz u _).2 w kw))⟩⟩

/-- An element is related to its cast. -/
theorem Base.constCast_spec {p p' : K.P} {i j : ι} {q : K.P} {h : K.le q p} (h' : K.le q p')
    (E : Loc q (fun _ _ => i = j)) {z : Sec.{v, u} (LE.{v, u} (ConstL.{v, u} X i p)) q h}
    (hz : elS (ConstE.{v, u} X i) (ConstQ.{v, u} X i i) z) :
    SR (ConstQ.{v, u} X i j) z (Base.constCast.{v, u} X i j q h h' E z) :=
  Loc.unit fun a ka b kb =>
    ⟨NR_gn_right_het (Q₁ := ConstQ.{v, u} X i i) (Q := ConstQ.{v, u} X i j)
        (fun _ _ _ _ _ _ _ x y => ConstQ.trans x y) _ (hz a ka).1 _ _ b kb (K.refl b)
        (fun u ku _ => ConstQ.nr_constTr_right _ _ _ _ u _ _ ((hz a ka).2 u (K.trans ku kb))),
      NR_gn_right_het (Q₁ := ConstQ.{v, u} X i i) (Q := ConstQ.{v, u} X i j)
        (fun _ _ _ _ _ _ _ x y => ConstQ.trans x y) _ (hz b (K.trans kb ka)).1 _ _ b (K.refl b) kb
        (fun u ku _ => ConstQ.nr_constTr_right _ _ _ _ u _ _ ((hz b (K.trans kb ka)).2 u ku))⟩

variable (X)

/-- The amalgamation and the cast of the constant sheaves: the amalgamation is the gluing of the trees, the cast is
the transport glued over the cover where the indices are equal. -/
def Base.Amalg.const : Base.Amalg (Base.const.{v, u} X (K := K)) where
  gl := fun _ _ h V g _ _ => glS (h := h) V g
  gl_el := fun {p} i _ _ _ _ he hc => glS_el (ConstQ.per i p) he hc
  gl_spec := fun {p} i _ _ _ _ he hc s k m => glS_spec (ConstQ.per i p) he hc s k m
  cast := fun i j q h h' E z _ => Base.constCast.{v, u} X i j q h h' E z
  cast_el := fun _ _ _ _ h' E _ hz => Base.constCast_el h' E hz
  cast_spec := fun _ _ _ _ h' E _ hz => Base.constCast_spec h' E hz

/-! ## The constant elements -/

variable {X}

/-- The constant element of a value. -/
def Base.constEl {p : K.P} {i : ι} (a : X i) (q : K.P) (h : K.le q p) :
    Sec.{v, u} ((Base.const.{v, u} X (K := K)).L i) q h :=
  LE.pure (L := ConstL.{v, u} X i p) (fun _ _ => a)

/-- The constant element is an element. -/
theorem Base.constEl_el {p : K.P} {i : ι} (a : X i) (q : K.P) (h : K.le q p) :
    Base.Strict.el (Bs := Base.const.{v, u} X (K := K)) i q h (Base.constEl.{v, u} a q h) :=
  elS_pure (L := ConstL.{v, u} X i p) (E := ConstE.{v, u} X i) (Q := ConstQ.{v, u} X i i)
    (x := fun _ _ => a) (fun _ _ _ e u ku => ConstE.mono e u ku) (fun _ _ _ _ => ⟨rfl, rfl⟩) (fun _ _ => rfl)

/-- The restriction of a constant element is the constant element. -/
theorem Base.constEl_res {p : K.P} {i : ι} (a : X i) (q : K.P) (h : K.le q p) (s : K.P) (k : K.le s q) :
    rs (Base.constEl.{v, u} a q h) k = Base.constEl.{v, u} a s (K.trans k h) :=
  rfl

/-- Two constant elements, of two codes, are related where on a cover the indices are equal and the values
agree. -/
theorem Base.const_r_constEl_iff {p p' : K.P} {i j : ι} (a : X i) (b : X j) (q : K.P) (h : K.le q p)
    (h' : K.le q p') :
    (Base.const.{v, u} X (K := K)).r i j q h h' (Base.constEl.{v, u} a q h) (Base.constEl.{v, u} b q h') ↔
      Loc q (fun _ _ => ∃ e : i = j, constTp e a = b) :=
  SR_pure (L := ConstL.{v, u} X i p) (L' := ConstL.{v, u} X j p') (Q := ConstQ.{v, u} X i j) (fun _ _ => a)
    (fun _ _ => b)

/-- Two constant elements of one code are related exactly where their values are equal on a cover. -/
theorem Base.const_r_constEl {p p' : K.P} {i : ι} (a b : X i) (q : K.P) (h : K.le q p) (h' : K.le q p') :
    (Base.const.{v, u} X (K := K)).r i i q h h' (Base.constEl.{v, u} a q h) (Base.constEl.{v, u} b q h') ↔
      Loc q (fun _ _ => a = b) :=
  ⟨fun H => Loc.mono (fun _ _ G => G.elim fun e A => (constTp_self e).1 A)
      ((Base.const_r_constEl_iff a b q h h').1 H),
    fun H => (Base.const_r_constEl_iff a b q h h').2 (Loc.mono (fun _ _ A => ⟨rfl, A⟩) H)⟩

/-- Two constant elements of different values are related exactly where the empty sieve covers. -/
theorem Base.const_r_constEl_ne {p p' : K.P} {i : ι} {a b : X i} (ne : a = b → False) (q : K.P) (h : K.le q p)
    (h' : K.le q p') :
    (Base.const.{v, u} X (K := K)).r i i q h h' (Base.constEl.{v, u} a q h) (Base.constEl.{v, u} b q h') ↔ Bot q :=
  ⟨fun H => Loc.mono (fun _ _ A => ne A) ((Base.const_r_constEl a b q h h').1 H),
    fun H => (Base.const_r_constEl a b q h h').2 (Loc.mono (fun _ _ F => F.elim) H)⟩

/-- A tree that is an element is related to a constant raw element on a cover. -/
theorem elN_const {p : K.P} {i : ι} {s : K.P} {hs : K.le s p} (τ : LE.{v, u} (ConstL.{v, u} X i p) s hs) :
    elN (ConstE.{v, u} X i) (ConstQ.{v, u} X i i) τ → Loc s (fun u ku => ∃ a : X i, NR (ConstQ.{v, u} X i i) τ
      (.ret (fun _ _ => a) : LE.{v, u} (ConstL.{v, u} X i p) u (K.trans ku hs)) u ku (K.refl u)) := by
  induction τ with
  | @ret s₀ h₀ x =>
    exact fun e => Loc.unit fun u ku => ⟨x s₀ (K.refl s₀), Loc.unit fun w kw => ⟨rfl, e w _⟩⟩
  | gn C c ih =>
    exact fun e => Loc.of_cover C fun u k m => Loc.mono (fun w kw G => G.elim fun a A =>
      ⟨a, Loc.unit fun b kb m'' => (ConstQ.per i p).nr_trans
        ((ConstQ.per i p).nr_symm (e.2 u k m b (K.trans kb kw) m'')) (NR_mono _ _ A b kb)⟩) (ih u k m (e.1 u k m))

/-- Every element of a constant sheaf is a constant element on a cover. -/
theorem Base.const_locally_const {p : K.P} {i : ι} (q : K.P) (h : K.le q p)
    (z : Sec.{v, u} ((Base.const.{v, u} X (K := K)).L i) q h)
    (hz : Base.Strict.el (Bs := Base.const.{v, u} X (K := K)) i q h z) :
    Loc q (fun s k => ∃ a : X i, (Base.const.{v, u} X (K := K)).r i i s (K.trans k h) (K.trans k h) (rs z k)
      (Base.constEl.{v, u} a s (K.trans k h))) :=
  Loc.mono (fun _ k G => G.elim fun a A => ⟨a, Loc.unit fun t kt t' kt' =>
    ⟨ConstQ.nr_ret_const _ ((ConstQ.per i p).nr_trans
        ((ConstQ.per i p).nr_symm (NR_mono _ _ ((hz q (K.refl q)).2 t (K.trans kt k)) t' kt'))
        (NR_mono _ _ A t' (K.trans kt' kt))),
      ConstQ.nr_ret_const _ ((ConstQ.per i p).nr_trans
        ((ConstQ.per i p).nr_symm ((hz q (K.refl q)).2 t' (K.trans (K.trans kt' kt) k)))
        (NR_mono _ _ A t' (K.trans kt' kt)))⟩⟩) (elN_const _ (hz q (K.refl q)).1)

/-! ### Why the leaves are constant raw elements -/

/-- The unit of an arbitrary raw element of the constant family is hereditarily compatible: the relation of raw
elements sees the value at the comparison stage only. -/
theorem const_pure_el_true {p : K.P} {i : ι} {q : K.P} {h : K.le q p} (x : Sec.{v, u} (ConstL.{v, u} X i p) q h) :
    elS (fun _ _ _ => True) (ConstQ.{v, u} X i i) (LE.pure x) :=
  elS_pure (E := fun _ _ _ => True) (Q := ConstQ.{v, u} X i i (p := p) (p' := p))
    (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ => ⟨rfl, rfl⟩) trivial

/-- The unit of a raw element is related to a constant element exactly where the raw element takes that value on a
cover. So the unit of a raw element that is not constant on a cover is not a constant element on a cover. -/
theorem const_r_pure_constEl {p : K.P} {i : ι} {q : K.P} {h : K.le q p} (x : Sec.{v, u} (ConstL.{v, u} X i p) q h)
    (a : X i) :
    SR (ConstQ.{v, u} X i i) (LE.pure x) (Base.constEl.{v, u} a q h) ↔ Loc q (fun s k => x s k = a) :=
  ⟨fun H => Loc.mono (fun _ _ G => G.elim fun e A => (constTp_self e).1 A)
      ((SR_pure (Q := ConstQ.{v, u} X i i) x (fun _ _ => a)).1 H),
    fun H => (SR_pure (Q := ConstQ.{v, u} X i i) x (fun _ _ => a)).2 (Loc.mono (fun _ _ A => ⟨rfl, A⟩) H)⟩

/-- A family of constant elements over a cover whose values agree on a cover of the overlaps has an amalgamation:
an element whose restriction to every member is related to the constant element of that member. -/
theorem Base.const_glue_constants {p : K.P} {i : ι} (q : K.P) (h : K.le q p) (V : Cover K q)
    (b : ∀ s (k : K.le s q), V.C s k → X i)
    (hb : ∀ s (k : K.le s q) (m : V.C s k) t (kt : K.le t s) (m' : V.C t (K.trans kt k)),
      Loc t (fun _ _ => b s k m = b t (K.trans kt k) m')) :
    ∃ z : Sec.{v, u} ((Base.const.{v, u} X (K := K)).L i) q h,
      Base.Strict.el (Bs := Base.const.{v, u} X (K := K)) i q h z ∧
      ∀ s (k : K.le s q) (m : V.C s k), (Base.const.{v, u} X (K := K)).r i i s (K.trans k h) (K.trans k h)
        (Base.constEl.{v, u} (b s k m) s (K.trans k h)) (rs z k) :=
  ⟨(Base.Amalg.const.{v, u} X).gl i q h V (fun s k m => Base.constEl.{v, u} (b s k m) s (K.trans k h))
      (fun s k m => Base.constEl_el (b s k m) s (K.trans k h))
      (fun s k m t kt m' => (Base.const_r_constEl _ _ t _ _).2 (hb s k m t kt m')),
    (Base.Amalg.const.{v, u} X).gl_el i q h V _ _ _, (Base.Amalg.const.{v, u} X).gl_spec i q h V _ _ _⟩

end Const

/-! ## Case analysis into a sheaf -/

section Case

variable {ι : Type (max v u)} {X : ι → Type (max v u)} {p : K.P} {M : ∀ q, K.le q p → Type (max v u)}

/-- The data of a case analysis on the constant sheaf of `X i` into a target: for every value an element of the
target at every stage, stable under restriction up to the relation of the target. -/
structure ConstCases (T : Target.{v, u} M) (X : ι → Type (max v u)) (i : ι) where
  /-- The branch of a value, at every stage. -/
  f : X i → ∀ t (k : K.le t p), Sec.{v, u} M t k
  f_el : ∀ a t k, T.el t k (f a t k)
  f_res : ∀ a t k u (ku : K.le u t), T.r u (K.trans ku k) (f a u (K.trans ku k)) (rs (f a t k) ku)

variable {T : Target.{v, u} M} {i : ι}

/-- A branch is related to itself. -/
theorem ConstCases.f_refl (c : ConstCases.{v, u} T X i) (a : X i) (t : K.P) (k : K.le t p) :
    T.r t k (c.f a t k) (c.f a t k) :=
  T.r_trans (c.f_res a t k t (K.refl t)) (T.r_symm (c.f_res a t k t (K.refl t)))

/-- The map of the constant raw elements into the target given by the branches: a constant raw element goes to the
branch of its value. -/
def ConstCases.elim (c : ConstCases.{v, u} T X i) :
    ElimMap T (ConstE.{v, u} X i (p := p)) (ConstQ.{v, u} X i i) where
  f := fun t k x _ => c.f (x t (K.refl t)) t k
  el_mono := fun _ _ _ e u ku => ConstE.mono e u ku
  f_el := fun t k _ _ => c.f_el _ t k
  f_rel := fun t k k' x _ _ _ H => H.elim fun e A =>
    Eq.rec (motive := fun b _ => T.r t k (c.f (x t (K.refl t)) t k) (c.f b t k')) (c.f_refl _ t k)
      ((constTp_self e).1 A)
  f_res := fun t k x e u ku _ =>
    Eq.rec (motive := fun b _ => T.r u (K.trans ku k) (c.f b u (K.trans ku k)) (rs (c.f (x t (K.refl t)) t k) ku))
      (c.f_res _ t k u ku) (e u ku).symm

variable {q : K.P} {h : K.le q p}

/-- Case analysis: the map from the elements of the constant sheaf of `X i` into the target given by the
branches. -/
def constCase (c : ConstCases.{v, u} T X i) (z : Sec.{v, u} ((Base.const.{v, u} X (K := K)).L i) q h)
    (hz : Base.Strict.el (Bs := Base.const.{v, u} X (K := K)) i q h z) : Sec.{v, u} M q h :=
  foldS c.elim z hz

variable (c : ConstCases.{v, u} T X i)

/-- Case analysis gives an element of the target. -/
theorem constCase_el {z : Sec.{v, u} ((Base.const.{v, u} X (K := K)).L i) q h}
    (hz : Base.Strict.el (Bs := Base.const.{v, u} X (K := K)) i q h z) : T.el q h (constCase c z hz) :=
  foldS_el c.elim hz

/-- Case analysis respects the relation of elements. -/
theorem constCase_resp {z z' : Sec.{v, u} ((Base.const.{v, u} X (K := K)).L i) q h}
    (hz : Base.Strict.el (Bs := Base.const.{v, u} X (K := K)) i q h z)
    (hz' : Base.Strict.el (Bs := Base.const.{v, u} X (K := K)) i q h z')
    (H : (Base.const.{v, u} X (K := K)).r i i q h h z z') : T.r q h (constCase c z hz) (constCase c z' hz') :=
  foldS_resp c.elim hz hz' H

/-- Case analysis on a constant element is related to the branch of its value. -/
theorem constCase_constEl (a : X i) :
    T.r q h (constCase c (Base.constEl.{v, u} a q h) (Base.constEl_el a q h)) (c.f a q h) :=
  foldS_pure c.elim (x := fun _ _ => a) (fun _ _ => rfl) (Base.constEl_el a q h)

/-- Case analysis commutes with restriction, up to the relation of the target. -/
theorem constCase_res {z : Sec.{v, u} ((Base.const.{v, u} X (K := K)).L i) q h}
    (hz : Base.Strict.el (Bs := Base.const.{v, u} X (K := K)) i q h z) (s : K.P) (k : K.le s q) :
    T.r s (K.trans k h) (rs (constCase c z hz) k)
      (constCase c (rs z k) (Base.Strict.el_mono (Bs := Base.const.{v, u} X (K := K)) hz s k)) :=
  foldS_res c.elim hz s k

/-- Case analysis is a morphism for the gluing: on the amalgamation of a compatible family of elements, its
restriction to a member is related to the case analysis on that member. -/
theorem constCase_gl (V : Cover K q)
    (g : ∀ s (k : K.le s q), V.C s k → Sec.{v, u} ((Base.const.{v, u} X (K := K)).L i) s (K.trans k h))
    (he : ∀ s k m, Base.Strict.el (Bs := Base.const.{v, u} X (K := K)) i s (K.trans k h) (g s k m))
    (hc : ∀ s (k : K.le s q) (m : V.C s k) t' (kt : K.le t' s) (m' : V.C t' (K.trans kt k)),
      (Base.const.{v, u} X (K := K)).r i i t' (K.trans kt (K.trans k h)) (K.trans kt (K.trans k h))
        (rs (g s k m) kt) (g t' (K.trans kt k) m'))
    (s : K.P) (k : K.le s q) (m : V.C s k) :
    T.r s (K.trans k h) (constCase c (g s k m) (he s k m))
      (rs (constCase c ((Base.Amalg.const.{v, u} X).gl i q h V g he hc)
        ((Base.Amalg.const.{v, u} X).gl_el i q h V g he hc)) k) :=
  foldS_glS c.elim (ConstQ.per i p) he hc s k m

end Case

/-! ## The sheaf of booleans -/

section Bool

/-- The sheaf of booleans as a base family: the constant sheaf of the booleans, with one index. -/
abbrev Base.bool : Base.{v, u} K :=
  Base.const.{v, u} (fun _ : PUnit.{max v u + 1} => ULift.{max v u} Bool)

/-- A boolean as an element of the sheaf of booleans. -/
abbrev Base.boolEl {p : K.P} (b : Bool) (q : K.P) (h : K.le q p) :
    Sec.{v, u} ((Base.bool.{v, u} (K := K)).L PUnit.unit) q h :=
  Base.constEl.{v, u} (X := fun _ : PUnit.{max v u + 1} => ULift.{max v u} Bool) (i := PUnit.unit) ⟨b⟩ q h

/-- The elements `true` and `false` of the sheaf of booleans are related exactly where the empty sieve covers. -/
theorem Base.bool_true_false {p p' : K.P} (q : K.P) (h : K.le q p) (h' : K.le q p') :
    (Base.bool.{v, u} (K := K)).r PUnit.unit PUnit.unit q h h' (Base.boolEl.{v, u} true q h)
      (Base.boolEl.{v, u} false q h') ↔ Bot q :=
  Base.const_r_constEl_ne (X := fun _ : PUnit.{max v u + 1} => ULift.{max v u} Bool) (i := PUnit.unit)
    (a := ULift.up true) (b := ULift.up false) (fun A => Bool.noConfusion (congrArg ULift.down A)) q h h'

/-- A family of booleans over a cover that agrees on a cover of the overlaps has an amalgamation in the sheaf of
booleans; the family need not be constant. -/
theorem Base.bool_glue {p : K.P} (q : K.P) (h : K.le q p) (V : Cover K q) (b : ∀ s (k : K.le s q), V.C s k → Bool)
    (hb : ∀ s (k : K.le s q) (m : V.C s k) t (kt : K.le t s) (m' : V.C t (K.trans kt k)),
      Loc t (fun _ _ => b s k m = b t (K.trans kt k) m')) :
    ∃ z : Sec.{v, u} ((Base.bool.{v, u} (K := K)).L PUnit.unit) q h,
      Base.Strict.el (Bs := Base.bool.{v, u} (K := K)) PUnit.unit q h z ∧
      ∀ s (k : K.le s q) (m : V.C s k), (Base.bool.{v, u} (K := K)).r PUnit.unit PUnit.unit s (K.trans k h)
        (K.trans k h) (Base.boolEl.{v, u} (b s k m) s (K.trans k h)) (rs z k) :=
  Base.const_glue_constants (X := fun _ : PUnit.{max v u + 1} => ULift.{max v u} Bool) (i := PUnit.unit) q h V
    (fun s k m => ULift.up (b s k m))
    (fun s k m t kt m' => Loc.mono (fun _ _ A => congrArg ULift.up A) (hb s k m t kt m'))

end Bool

end Sheaf.Glue
