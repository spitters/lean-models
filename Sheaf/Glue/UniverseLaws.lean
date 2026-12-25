/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Sheaf.Glue.Universe

/-!
# The universe of sheaves with gluing: uniqueness of amalgamations and the equations of the cast

`Sheaf/Glue/Cast.lean` gives the amalgamation of a compatible family of elements of a code of the universe and the
cast along an equality of two codes; `Sheaf/Glue/Universe.lean` gives the amalgamation of a compatible family of codes.
This file has the laws that an interpretation of type theory uses. All equations hold up to the relation of elements
`Cd.rel` and up to the equality of the universe `UR`.

## Uniqueness of amalgamations

* `Cd.amalg_unique`: two sections of a code of the universe to whose restrictions every member of a family over a
  cover is related are related. `Cd.elGl_unique`: the amalgamation `Cd.elGl` is unique.
* `UR.res`, `UR.loc`: the equality of the universe is stable under restriction and has local character.
* `amalg_unique`: the amalgamation of a compatible family of codes is unique up to the equality of the universe.
* `Base.Amalg.gl_unique`: the amalgamation of a base family is unique at a base code that is equal to itself;
  `Base.Amalg.next_gl_unique`, `Base.Amalg.next_univ_unique`: the amalgamation of the base family of the next level
  is unique, in particular at the universe.

## The equations of the cast

* `Cd.coe_unique`: the cast of `x` is the only element related to `x`. `Cd.coe_symm`: the cast back is the inverse.
  `Cd.coe_congr'`, `Cd.coe_irrel`: the cast does not depend on the proofs.
* `Cd.pi_rel_app`: two related elements of two equal products have related values at related arguments, at the stage
  itself. `Cd.coe_pi_app`, `Cd.coe_pi_app_fwd`: the cast of a function is the function conjugated by the casts.
* `Cd.sigma_rel_fst`, `Cd.sigma_rel_snd`, `Cd.coe_sigma_fst`, `Cd.coe_sigma_snd`: the components of the cast of a pair
  are related to the components of the pair.
* `Cd.coe_glue_member`: the component at a member of the cast of an element of the code of that member into the
  glued code is the element. `Cd.coe_glue_proj`: the cast of an element of the glued code to the code of a member is
  its component.
* `Cd.idcTransport_refl`, `Cd.idcTransport_congr`, `Cd.idcTransport_symm`: the transport along an element of the
  identity type of an element with itself is the identity, the transport respects the relation and does not depend
  on the element of the identity type, and the transport back is the inverse.
-/

set_option autoImplicit false

universe v u

namespace Sheaf.Glue

open Sheaf

variable {K : BasePreorder.{v}} [Topology K]

/-! ## Uniqueness of amalgamations -/

namespace Cd

section AmalgUnique

variable {Bs : Base.{v, u} K} [Base.Strict Bs] {p : K.P} {L : ∀ q, K.le q p → Type (max v u)} {a : Cd Bs p L}
  {q : K.P} {h : K.le q p}

/-- Amalgamations are unique: two sections of a code of the universe, to whose restrictions every member of a family
over a cover is related, are related. The sections and the members need not be coherent elements. -/
theorem amalg_unique (oa : Ok a) (V : Cover K q) (g : ∀ s (k : K.le s q), V.C s k → Sec.{v, u} L s (K.trans k h))
    {y y' : Sec.{v, u} L q h}
    (H : ∀ s k m, rel a a s (K.trans k h) (K.trans k h) (g s k m) (rs y k))
    (H' : ∀ s k m, rel a a s (K.trans k h) (K.trans k h) (g s k m) (rs y' k)) : rel a a q h h y y' :=
  rel_loc a a q h h y y' (Loc.of_cover V fun s k m => Loc.unit fun t kt =>
    rel_mono a a s (K.trans k h) (K.trans k h) (rs y k) (rs y' k)
      ((laws a a a).relE s (K.trans k h) (K.trans k h) (K.trans k h) (g s k m) (rs y k) (rs y' k)
        (ok_refl a oa s (K.trans k h)) (ok_refl a oa s (K.trans k h)) (H s k m) (H' s k m)) t kt)

/-- The amalgamation of a compatible family of coherent elements of a code of the universe is unique. -/
theorem elGl_unique (S : Base.Amalg Bs) (oa : Ok a) (V : Cover K q)
    (g : ∀ s (k : K.le s q), V.C s k → Sec.{v, u} L s (K.trans k h))
    (he : ∀ s k m, el a s (K.trans k h) (g s k m)) (hc : Compat a q h V g) {y : Sec.{v, u} L q h}
    (H : ∀ s k m, rel a a s (K.trans k h) (K.trans k h) (g s k m) (rs y k)) :
    rel a a q h h (elGl S oa q h V g he hc).1 y :=
  amalg_unique oa V g (elGl S oa q h V g he hc).2.2 H

end AmalgUnique

end Cd

section Universe

variable {Bs : Base.{v, u} K} [Base.Strict Bs]

/-- The equality of the universe is stable under restriction. -/
theorem UR.res {q : K.P} {x y : USec Bs q} (R : UR q x y) (s : K.P) (k : K.le s q) :
    UR s (fun w kw => x w (K.trans kw k)) (fun w kw => y w (K.trans kw k)) :=
  Loc.res R s k

/-- The equality of the universe has local character. -/
theorem UR.loc {q : K.P} {x y : USec Bs q}
    (H : Loc q (fun s k => UR s (fun w kw => x w (K.trans kw k)) (fun w kw => y w (K.trans kw k)))) : UR q x y :=
  Loc.join H

/-- Sections of codes to whose restrictions every member of a family over a cover is equal are equal: the
uniqueness of amalgamations in the universe, for an arbitrary family. -/
theorem UR.of_cover {q : K.P} (C : Cover K q) (g : ∀ s (k : K.le s q), C.C s k → USec Bs s) {y y' : USec Bs q}
    (H : ∀ s k m, UR s (g s k m) (fun w kw => y w (K.trans kw k)))
    (H' : ∀ s k m, UR s (g s k m) (fun w kw => y' w (K.trans kw k))) : UR q y y' :=
  UR.loc (Loc.of_cover C fun s k m => Loc.unit fun t kt => UR.res (UR.euclid (H s k m) (H' s k m)) t kt)

/-- The amalgamation of a compatible family of codes is unique up to the equality of the universe. -/
theorem amalg_unique {q : K.P} {C : Cover K q} {g : ∀ s (k : K.le s q), C.C s k → USec Bs s} (cp : Compat C g)
    (y : USec Bs q) (H : ∀ s k m, UR s (g s k m) (fun w kw => y w (K.trans kw k))) :
    UR q (fun w kw => amalg cp w kw) y :=
  UR.of_cover C g (amalg_spec cp) H

end Universe

/-- The amalgamation of a base family is unique at a base code that is equal to itself. -/
theorem Base.Amalg.gl_unique {Bs : Base.{v, u} K} [Base.Strict Bs] (S : Base.Amalg Bs) {p : K.P} (t : Bs.T p)
    (q : K.P) (h : K.le q p) (ht : ∀ s (k : K.le s q), Bs.e t t s (K.trans k h) (K.trans k h)) (V : Cover K q)
    (g : ∀ s (k : K.le s q), V.C s k → Sec.{v, u} (Bs.L t) s (K.trans k h))
    (he : ∀ s k m, Base.Strict.el t s (K.trans k h) (g s k m))
    (hc : ∀ s (k : K.le s q) (m : V.C s k) t' (kt : K.le t' s) (m' : V.C t' (K.trans kt k)),
      Bs.r t t t' (K.trans kt (K.trans k h)) (K.trans kt (K.trans k h)) (rs (g s k m) kt) (g t' (K.trans kt k) m'))
    (y : Sec.{v, u} (Bs.L t) q h)
    (H : ∀ s k m, Bs.r t t s (K.trans k h) (K.trans k h) (g s k m) (rs y k)) :
    Bs.r t t q h h (S.gl t q h V g he hc) y :=
  Bs.r_loc (Loc.of_cover V fun s k m => Loc.unit fun u ku =>
    Bs.r_mono (Bs.rE (ht s k) (ht s k) (S.gl_spec t q h V g he hc s k m) (H s k m)) u ku)

section Next

variable {Bs : Base.{v, u} K} [Base.Strict Bs] (S : Base.Amalg Bs)

/-- Every base code of the next level is equal to itself at a stage where it is defined, when it is the universe;
the code of a code of the universe is, because the code is a code of the universe. -/
theorem NT.e_refl {p : K.P} (t : NT Bs p) (q : K.P) (h : K.le q p) : (Base.next Bs).e t t q h h := by
  cases t with
  | univ => exact True.intro
  | el c => exact Cd.ok_refl c.code c.ok q h

/-- The amalgamation of the base family of the next level is unique, at the universe and at the code of every
code of the universe, up to the relation of the base family of the next level. -/
theorem Base.Amalg.next_gl_unique {p : K.P} (t : NT Bs p) (q : K.P) (h : K.le q p) (V : Cover K q)
    (g : ∀ s (k : K.le s q), V.C s k → Sec.{v, max v u + 1} ((Base.next Bs).L t) s (K.trans k h))
    (he : ∀ s k m, Base.Strict.el (Bs := Base.next Bs) t s (K.trans k h) (g s k m))
    (hc : ∀ s (k : K.le s q) (m : V.C s k) t' (kt : K.le t' s) (m' : V.C t' (K.trans kt k)),
      (Base.next Bs).r t t t' (K.trans kt (K.trans k h)) (K.trans kt (K.trans k h)) (rs (g s k m) kt)
        (g t' (K.trans kt k) m'))
    (y : Sec.{v, max v u + 1} ((Base.next Bs).L t) q h)
    (H : ∀ s k m, (Base.next Bs).r t t s (K.trans k h) (K.trans k h) (g s k m) (rs y k)) :
    (Base.next Bs).r t t q h h ((Base.Amalg.next S).gl t q h V g he hc) y :=
  Base.Amalg.gl_unique (Base.Amalg.next S) t q h (fun s k => NT.e_refl t s (K.trans k h)) V g he hc y H

/-- The amalgamation of the base family of the next level at the universe is unique up to the equality of the
universe: a section of codes to whose restrictions every member of the family is equal is equal to it. -/
theorem Base.Amalg.next_univ_unique {p : K.P} (q : K.P) (h : K.le q p) (V : Cover K q)
    (g : ∀ s (k : K.le s q), V.C s k → USec Bs s)
    (he : ∀ s k m, Base.Strict.el (Bs := Base.next Bs) (NT.univ : NT Bs p) s (K.trans k h) (g s k m))
    (hc : ∀ s (k : K.le s q) (m : V.C s k) t' (kt : K.le t' s) (m' : V.C t' (K.trans kt k)),
      (Base.next Bs).r (NT.univ : NT Bs p) (NT.univ : NT Bs p) t' (K.trans kt (K.trans k h))
        (K.trans kt (K.trans k h)) (rs (g s k m) kt) (g t' (K.trans kt k) m'))
    (y : USec Bs q) (H : ∀ s k m, UR s (g s k m) (fun w kw => y w (K.trans kw k))) :
    UR q ((Base.Amalg.next S).gl (NT.univ : NT Bs p) q h V g he hc) y :=
  amalg_unique (C := V) (g := g) hc y H

end Next

/-! ## The equations of the cast -/

namespace Cd

variable {Bs : Base.{v, u} K} [Base.Strict Bs] (S : Base.Amalg Bs)

section Cast

variable {p p' : K.P} {L : ∀ q, K.le q p → Type (max v u)} {L' : ∀ q, K.le q p' → Type (max v u)}
  {a : Cd Bs p L} {b : Cd Bs p' L'} {q : K.P} {h : K.le q p} {h' : K.le q p'}

/-- The cast is unique: every section that is related to `x` is related to the cast of `x`. The section need not
be a coherent element. -/
theorem coe_unique (oa : Ok a) (ob : Ok b) (e : eq a b q h h') {x : Sec.{v, u} L q h} (hx : el a q h x)
    {y : Sec.{v, u} L' q h'} (r : rel a b q h h' x y) : rel b b q h' h' (coe S oa ob e x hx) y :=
  rel_trans b a b (eq_symm a b e) e (rel_symm a b (coe_rel S oa ob e hx)) r

/-- The cast back along the symmetric equality is the inverse of the cast. -/
theorem coe_symm (oa : Ok a) (ob : Ok b) (e : eq a b q h h') (e' : eq b a q h' h) {x : Sec.{v, u} L q h}
    (hx : el a q h x) :
    rel a a q h h (coe S ob oa e' (coe S oa ob e x hx) (coe_el S oa ob e hx)) x :=
  coe_unique S ob oa e' (coe_el S oa ob e hx) (rel_symm a b (coe_rel S oa ob e hx))

/-- The cast back along `eq_symm` of the cast of `x` is related to `x`. -/
theorem coe_symm' (oa : Ok a) (ob : Ok b) (e : eq a b q h h') {x : Sec.{v, u} L q h} (hx : el a q h x) :
    rel a a q h h (coe S ob oa (eq_symm a b e) (coe S oa ob e x hx) (coe_el S oa ob e hx)) x :=
  coe_symm S oa ob e (eq_symm a b e) hx

/-- The cast of the cast back is the identity. -/
theorem coe_symm_right (oa : Ok a) (ob : Ok b) (e : eq a b q h h') (e' : eq b a q h' h) {y : Sec.{v, u} L' q h'}
    (hy : el b q h' y) :
    rel b b q h' h' (coe S oa ob e (coe S ob oa e' y hy) (coe_el S ob oa e' hy)) y :=
  coe_symm S ob oa e' e hy

/-- The cast respects the relation and does not depend on the proofs. -/
theorem coe_congr' (oa oa' : Ok a) (ob ob' : Ok b) (e e' : eq a b q h h') {x x' : Sec.{v, u} L q h}
    (hx : el a q h x) (hx' : el a q h x') (r : rel a a q h h x x') :
    rel b b q h' h' (coe S oa ob e x hx) (coe S oa' ob' e' x' hx') :=
  coe_unique S oa ob e hx (rel_trans a a b (eq_left a b e) e r (coe_rel S oa' ob' e' hx'))

/-- The cast does not depend on the proofs that the codes are codes of the universe, that they are equal and that
the section is a coherent element. -/
theorem coe_irrel (oa oa' : Ok a) (ob ob' : Ok b) (e e' : eq a b q h h') {x : Sec.{v, u} L q h}
    (hx hx' : el a q h x) : rel b b q h' h' (coe S oa ob e x hx) (coe S oa' ob' e' x hx') :=
  coe_congr' S oa oa' ob ob' e e' hx hx' (el_rel a hx)

end Cast

/-! ### Products and sums -/

section Formers

variable {p p' : K.P} {L : ∀ q, K.le q p → Type (max v u)} {L' : ∀ q, K.le q p' → Type (max v u)}
  {D : ∀ q (h : K.le q p), Sec.{v, u} L q h → Prop}
  {M : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h), D q h x → ∀ s, K.le s q → Type (max v u)}
  {D' : ∀ q (h : K.le q p'), Sec.{v, u} L' q h → Prop}
  {M' : ∀ q (h : K.le q p') (x : Sec.{v, u} L' q h), D' q h x → ∀ s, K.le s q → Type (max v u)}
  {a : Cd Bs p L} {b : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h) (d : D q h x), Cd Bs q (M q h x d)}
  {a' : Cd Bs p' L'} {b' : ∀ q (h : K.le q p') (x : Sec.{v, u} L' q h) (d : D' q h x), Cd Bs q (M' q h x d)}
  {q : K.P} {h : K.le q p} {h' : K.le q p'}

/-- Two related coherent elements of two equal products of the universe have related values at related arguments,
at the stage itself. -/
theorem pi_rel_app (o : Ok (.pi D a b)) (o' : Ok (.pi D' a' b')) (E : eq (.pi D a b) (.pi D' a' b') q h h')
    {f : Sec.{v, u} (fun q h => (x : Sec.{v, u} L q h) → (d : D q h x) → Sec.{v, u} (M q h x d) q (K.refl q)) q h}
    {g : Sec.{v, u} (fun q h => (x : Sec.{v, u} L' q h) → (d : D' q h x) → Sec.{v, u} (M' q h x d) q (K.refl q))
      q h'}
    (hf : el (.pi D a b) q h f) (hg : el (.pi D' a' b') q h' g)
    (R : rel (.pi D a b) (.pi D' a' b') q h h' f g) (x : Sec.{v, u} L q h) (d : D q h x)
    (x' : Sec.{v, u} L' q h') (d' : D' q h' x') (r : rel a a' q h h' x x') :
    rel (b q h x d) (b' q h' x' d') q (K.refl q) (K.refl q) (f q (K.refl q) x d) (g q (K.refl q) x' d') := by
  refine rel_loc _ _ _ _ _ _ _ (Loc.mono (fun w kw H => ?_) R)
  have dw := dom_mono o.2.1 d kw
  have dw' := dom_mono o'.2.1 d' kw
  have rw : rel a a w _ _ (rs x kw) (rs x kw) := dom_rel o.2.1 dw
  have rw' : rel a' a' w _ _ (rs x' kw) (rs x' kw) := dom_rel o'.2.1 dw'
  have rr : rel a a' w _ _ (rs x kw) (rs x' kw) := rel_mono a a' q h h' x x' r w kw
  have e := o.2.2.2 q h x d w kw (rs x kw) dw rw
  have e' := o'.2.2.2 q h' x' d' w kw (rs x' kw) dw' rw'
  have em := eqB_strict (h := h) (h' := h') o.2.1 o.2.2.2 o'.2.1 o'.2.2.2 E kw (rs x kw) (rs x' kw) dw dw' rr
  have m := (H w (K.refl w)).1 (rs x kw) (rs x' kw) dw dw' rr
  have c₁ := (hf q (K.refl q)).2 w kw x (rs x kw) d dw rw
  have c₂ := (hg q (K.refl q)).2 w kw x' (rs x' kw) d' dw' rw'
  exact rel_trans _ (b w _ (rs x kw) dw) _ e (eq_trans _ _ _ em (eq_symm _ _ e')) c₁
    (rel_trans _ (b' w _ (rs x' kw) dw') _ em (eq_symm _ _ e') m (rel_symm _ _ c₂))

/-- The cast of an argument of the second of two equal products to the domain of the first. -/
def piBack (o : Ok (.pi D a b)) (o' : Ok (.pi D' a' b')) (E : eq (.pi D a b) (.pi D' a' b') q h h')
    (x' : Sec.{v, u} L' q h') (d' : D' q h' x') : Sec.{v, u} L q h :=
  coe S o'.1 o.1 (eq_symm a a' (eqB_dom E)) x' ((o'.2.1 q h' x').1 d')

/-- The cast of an argument is in the domain. -/
theorem piBack_dom (o : Ok (.pi D a b)) (o' : Ok (.pi D' a' b')) (E : eq (.pi D a b) (.pi D' a' b') q h h')
    (x' : Sec.{v, u} L' q h') (d' : D' q h' x') : D q h (piBack S o o' E x' d') :=
  (o.2.1 q h _).2 (coe_el S o'.1 o.1 (eq_symm a a' (eqB_dom E)) ((o'.2.1 q h' x').1 d'))

/-- The cast of an argument is related to the argument. -/
theorem piBack_rel (o : Ok (.pi D a b)) (o' : Ok (.pi D' a' b')) (E : eq (.pi D a b) (.pi D' a' b') q h h')
    (x' : Sec.{v, u} L' q h') (d' : D' q h' x') : rel a a' q h h' (piBack S o o' E x' d') x' :=
  rel_symm a' a (coe_rel S o'.1 o.1 (eq_symm a a' (eqB_dom E)) ((o'.2.1 q h' x').1 d'))

/-- The cast of a function is the function conjugated by the casts: the value of the cast of `f` at an argument
`x'` of the second domain is related to the value of `f` at the cast of `x'` to the first domain, at the stage
itself. -/
theorem coe_pi_app (o : Ok (.pi D a b)) (o' : Ok (.pi D' a' b')) (E : eq (.pi D a b) (.pi D' a' b') q h h')
    {f : Sec.{v, u} (fun q h => (x : Sec.{v, u} L q h) → (d : D q h x) → Sec.{v, u} (M q h x d) q (K.refl q)) q h}
    (hf : el (.pi D a b) q h f) (x' : Sec.{v, u} L' q h') (d' : D' q h' x') :
    rel (b q h (piBack S o o' E x' d') (piBack_dom S o o' E x' d')) (b' q h' x' d') q (K.refl q) (K.refl q)
      (f q (K.refl q) (piBack S o o' E x' d') (piBack_dom S o o' E x' d'))
      (coe S o o' E f hf q (K.refl q) x' d') :=
  pi_rel_app o o' E hf (coe_el S o o' E hf) (coe_rel S o o' E hf) _ _ x' d' (piBack_rel S o o' E x' d')

/-- The value of the cast of a function at an argument that is related to an argument `x` of the first domain is
related to the value of the function at `x`. With the cast of `x` for `x'` this is the forward form of
`coe_pi_app`. -/
theorem coe_pi_app_rel (o : Ok (.pi D a b)) (o' : Ok (.pi D' a' b')) (E : eq (.pi D a b) (.pi D' a' b') q h h')
    {f : Sec.{v, u} (fun q h => (x : Sec.{v, u} L q h) → (d : D q h x) → Sec.{v, u} (M q h x d) q (K.refl q)) q h}
    (hf : el (.pi D a b) q h f) (x : Sec.{v, u} L q h) (d : D q h x) (x' : Sec.{v, u} L' q h') (d' : D' q h' x')
    (r : rel a a' q h h' x x') :
    rel (b q h x d) (b' q h' x' d') q (K.refl q) (K.refl q) (f q (K.refl q) x d)
      (coe S o o' E f hf q (K.refl q) x' d') :=
  pi_rel_app o o' E hf (coe_el S o o' E hf) (coe_rel S o o' E hf) x d x' d' r

/-- The forward form: the value of the cast of `f` at the cast of an argument `x` of the first domain is related
to the value of `f` at `x`. -/
theorem coe_pi_app_fwd (o : Ok (.pi D a b)) (o' : Ok (.pi D' a' b')) (E : eq (.pi D a b) (.pi D' a' b') q h h')
    {f : Sec.{v, u} (fun q h => (x : Sec.{v, u} L q h) → (d : D q h x) → Sec.{v, u} (M q h x d) q (K.refl q)) q h}
    (hf : el (.pi D a b) q h f) (x : Sec.{v, u} L q h) (d : D q h x) :
    rel (b q h x d)
      (b' q h' (coe S o.1 o'.1 (eqB_dom E) x ((o.2.1 q h x).1 d))
        ((o'.2.1 q h' _).2 (coe_el S o.1 o'.1 (eqB_dom E) ((o.2.1 q h x).1 d))))
      q (K.refl q) (K.refl q) (f q (K.refl q) x d)
      (coe S o o' E f hf q (K.refl q) (coe S o.1 o'.1 (eqB_dom E) x ((o.2.1 q h x).1 d))
        ((o'.2.1 q h' _).2 (coe_el S o.1 o'.1 (eqB_dom E) ((o.2.1 q h x).1 d)))) :=
  coe_pi_app_rel S o o' E hf x d _ _ (coe_rel S o.1 o'.1 (eqB_dom E) ((o.2.1 q h x).1 d))

/-- Two related coherent elements of two equal sums have related first components, at the stage itself. The sums
need not be codes of the universe. -/
theorem sigma_rel_fst (E : eq (.sigma D a b) (.sigma D' a' b') q h h')
    {z : Sec.{v, u} (fun q h => (x : Sec.{v, u} L q h) × (d : PLift (D q h x)) ×
      Sec.{v, u} (M q h x d.down) q (K.refl q)) q h}
    {z' : Sec.{v, u} (fun q h => (x : Sec.{v, u} L' q h) × (d : PLift (D' q h x)) ×
      Sec.{v, u} (M' q h x d.down) q (K.refl q)) q h'}
    (hz : el (.sigma D a b) q h z) (hz' : el (.sigma D' a' b') q h' z')
    (R : rel (.sigma D a b) (.sigma D' a' b') q h h' z z') :
    rel a a' q h h' (z q (K.refl q)).1 (z' q (K.refl q)).1 := by
  refine rel_loc _ _ _ _ _ _ _ (Loc.mono (fun w kw H => ?_) R)
  have Ea : eq a a' w _ _ := eq_mono a a' q h h' (eqB_dom E) w kw
  exact rel_trans a a' a' Ea (eq_right a a' Ea)
    (rel_trans a a a' (eq_left a a' Ea) Ea ((hz q (K.refl q)).2 w kw).1 (H w (K.refl w)).1.1)
    (rel_symm _ _ ((hz' q (K.refl q)).2 w kw).1)

/-- Two related coherent elements of two equal sums of the universe have related second components, at the stage
itself. -/
theorem sigma_rel_snd (o : Ok (.sigma D a b)) (o' : Ok (.sigma D' a' b'))
    (E : eq (.sigma D a b) (.sigma D' a' b') q h h')
    {z : Sec.{v, u} (fun q h => (x : Sec.{v, u} L q h) × (d : PLift (D q h x)) ×
      Sec.{v, u} (M q h x d.down) q (K.refl q)) q h}
    {z' : Sec.{v, u} (fun q h => (x : Sec.{v, u} L' q h) × (d : PLift (D' q h x)) ×
      Sec.{v, u} (M' q h x d.down) q (K.refl q)) q h'}
    (hz : el (.sigma D a b) q h z) (hz' : el (.sigma D' a' b') q h' z')
    (R : rel (.sigma D a b) (.sigma D' a' b') q h h' z z') :
    rel (b q h (z q (K.refl q)).1 (z q (K.refl q)).2.1.down) (b' q h' (z' q (K.refl q)).1 (z' q (K.refl q)).2.1.down)
      q (K.refl q) (K.refl q) (z q (K.refl q)).2.2 (z' q (K.refl q)).2.2 := by
  refine rel_loc _ _ _ _ _ _ _ (Loc.mono (fun w kw H => ?_) R)
  have c₁ := (hz q (K.refl q)).2 w kw
  have c₂ := (hz' q (K.refl q)).2 w kw
  have m := (H w (K.refl w)).1
  have F₁ := o.2.2.2 q h _ (z q (K.refl q)).2.1.down w kw _ (z w kw).2.1.down c₁.1
  have F₂ := o'.2.2.2 q h' _ (z' q (K.refl q)).2.1.down w kw _ (z' w kw).2.1.down c₂.1
  have Fm := eqB_strict (h := h) (h' := h') o.2.1 o.2.2.2 o'.2.1 o'.2.2.2 E kw (z w kw).1 (z' w kw).1 (z w kw).2.1.down
    (z' w kw).2.1.down m.1
  exact rel_trans _ (b w _ (z w kw).1 (z w kw).2.1.down) _ F₁ (eq_trans _ _ _ Fm (eq_symm _ _ F₂)) c₁.2
    (rel_trans _ (b' w _ (z' w kw).1 (z' w kw).2.1.down) _ Fm (eq_symm _ _ F₂) m.2 (rel_symm _ _ c₂.2))

/-- The first component of the cast of a pair is related to the first component of the pair. -/
theorem coe_sigma_fst (o : Ok (.sigma D a b)) (o' : Ok (.sigma D' a' b'))
    (E : eq (.sigma D a b) (.sigma D' a' b') q h h')
    {z : Sec.{v, u} (fun q h => (x : Sec.{v, u} L q h) × (d : PLift (D q h x)) ×
      Sec.{v, u} (M q h x d.down) q (K.refl q)) q h}
    (hz : el (.sigma D a b) q h z) :
    rel a a' q h h' (z q (K.refl q)).1 (coe S o o' E z hz q (K.refl q)).1 :=
  sigma_rel_fst E hz (coe_el S o o' E hz) (coe_rel S o o' E hz)

/-- The second component of the cast of a pair is related to the second component of the pair, in the codes of the
families at the first components. -/
theorem coe_sigma_snd (o : Ok (.sigma D a b)) (o' : Ok (.sigma D' a' b'))
    (E : eq (.sigma D a b) (.sigma D' a' b') q h h')
    {z : Sec.{v, u} (fun q h => (x : Sec.{v, u} L q h) × (d : PLift (D q h x)) ×
      Sec.{v, u} (M q h x d.down) q (K.refl q)) q h}
    (hz : el (.sigma D a b) q h z) :
    rel (b q h (z q (K.refl q)).1 (z q (K.refl q)).2.1.down)
      (b' q h' (coe S o o' E z hz q (K.refl q)).1 (coe S o o' E z hz q (K.refl q)).2.1.down)
      q (K.refl q) (K.refl q) (z q (K.refl q)).2.2 (coe S o o' E z hz q (K.refl q)).2.2 :=
  sigma_rel_snd o o' E hz (coe_el S o o' E hz) (coe_rel S o o' E hz)

/-- The first component of the cast of a pair is the cast of the first component, up to the relation. -/
theorem coe_sigma_fst_coe (o : Ok (.sigma D a b)) (o' : Ok (.sigma D' a' b'))
    (E : eq (.sigma D a b) (.sigma D' a' b') q h h')
    {z : Sec.{v, u} (fun q h => (x : Sec.{v, u} L q h) × (d : PLift (D q h x)) ×
      Sec.{v, u} (M q h x d.down) q (K.refl q)) q h}
    (hz : el (.sigma D a b) q h z) :
    rel a' a' q h' h'
      (coe S o.1 o'.1 (eqB_dom E) (z q (K.refl q)).1 ((o.2.1 q h _).1 (z q (K.refl q)).2.1.down))
      (coe S o o' E z hz q (K.refl q)).1 :=
  coe_unique S o.1 o'.1 (eqB_dom E) _ (coe_sigma_fst S o o' E hz)

end Formers

/-! ### Glued codes -/

section Glue

variable {p : K.P} {C : Cover K p} {L : ∀ q (h : K.le q p), C.C q h → ∀ s, K.le s q → Type (max v u)}
  {φ : ∀ q (h : K.le q p) (m : C.C q h), Cd Bs q (L q h m)}

/-- The cast of an element of the code of a member into the glued code is an element of the glued code. -/
theorem coe_glue_el (o : Ok (.glue C φ)) (s : K.P) (hs : K.le s p) (m : C.C s hs)
    {x : Sec.{v, u} (L s hs m) s (K.refl s)} (hx : el (φ s hs m) s (K.refl s) x) :
    el (.glue C φ) s hs (coe S (o.1 s hs m) o (glue_amalg o s hs m) x hx) :=
  coe_el S (o.1 s hs m) o (glue_amalg o s hs m) hx

/-- The component at a member of the cast of an element `x` of the code of that member into the glued code is
related to `x`. -/
theorem coe_glue_member (o : Ok (.glue C φ)) (s : K.P) (hs : K.le s p) (m : C.C s hs)
    {x : Sec.{v, u} (L s hs m) s (K.refl s)} (hx : el (φ s hs m) s (K.refl s) x) :
    rel (φ s hs m) (φ s hs m) s (K.refl s) (K.refl s) x
      (coe S (o.1 s hs m) o (glue_amalg o s hs m) x hx s (K.refl s) m) :=
  rel_trans (φ s hs m) (.glue C φ) (φ s hs m) (glue_amalg o s hs m) (eq_symm _ _ (glue_amalg o s hs m))
    (coe_rel S (o.1 s hs m) o (glue_amalg o s hs m) hx)
    (rel_symm _ _ (rel_glue_member o (coe_glue_el S o s hs m hx) s (K.refl s) m))

/-- The cast of an element of the glued code to the code of a member is the component of the element at the
member, up to the relation. -/
theorem coe_glue_proj (o : Ok (.glue C φ)) (s : K.P) (hs : K.le s p) (m : C.C s hs)
    {e : Sec.{v, u} (fun q h => (m : C.C q h) → Sec.{v, u} (L q h m) q (K.refl q)) s hs}
    (he : el (.glue C φ) s hs e) :
    rel (φ s hs m) (φ s hs m) s (K.refl s) (K.refl s)
      (coe S o (o.1 s hs m) (eq_symm _ _ (glue_amalg o s hs m)) e he) (e s (K.refl s) m) :=
  coe_unique S o (o.1 s hs m) (eq_symm _ _ (glue_amalg o s hs m)) he
    (rel_symm _ _ (rel_glue_member o he s (K.refl s) m))

end Glue

/-! ### The identity type -/

section Transport

variable {p : K.P} {L : ∀ q, K.le q p → Type (max v u)} {D : ∀ q (h : K.le q p), Sec.{v, u} L q h → Prop}
  {M : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h), D q h x → ∀ s, K.le s q → Type (max v u)}
  {a : Cd Bs p L} {B : ∀ q (h : K.le q p) (z : Sec.{v, u} L q h) (d : D q h z), Cd Bs q (M q h z d)}
  {x y : Sec.{v, u} L p (K.refl p)}
  (oB : ∀ q h z d, Ok (B q h z d)) (hB : Coh a B) (dx : D p (K.refl p) x) (dy : D p (K.refl p) y)

/-- The transport along an element of the identity type of an element with itself is the identity, up to the
relation. In particular this holds for the reflexivity element `idc_refl`. -/
theorem idcTransport_refl {u : Sec.{v, u} (fun _ _ => PUnit.{max v u + 1}) p (K.refl p)}
    (hu : el (idc a x x) p (K.refl p) u) (e : Sec.{v, u} (M p (K.refl p) x dx) p (K.refl p))
    (he : el (B p (K.refl p) x dx) p (K.refl p) e) :
    rel (B p (K.refl p) x dx) (B p (K.refl p) x dx) p (K.refl p) (K.refl p) (idcTransport S oB hB dx dx hu e he) e :=
  coe_refl S (oB p (K.refl p) x dx) (idc_transport_eq hB dx dx hu) he

/-- The transport respects the relation in the transported element, and does not depend on the element of the
identity type. -/
theorem idcTransport_congr {u u' : Sec.{v, u} (fun _ _ => PUnit.{max v u + 1}) p (K.refl p)}
    (hu : el (idc a x y) p (K.refl p) u) (hu' : el (idc a x y) p (K.refl p) u')
    {e e' : Sec.{v, u} (M p (K.refl p) x dx) p (K.refl p)} (he : el (B p (K.refl p) x dx) p (K.refl p) e)
    (he' : el (B p (K.refl p) x dx) p (K.refl p) e')
    (r : rel (B p (K.refl p) x dx) (B p (K.refl p) x dx) p (K.refl p) (K.refl p) e e') :
    rel (B p (K.refl p) y dy) (B p (K.refl p) y dy) p (K.refl p) (K.refl p) (idcTransport S oB hB dx dy hu e he)
      (idcTransport S oB hB dx dy hu' e' he') :=
  coe_congr' S (oB p (K.refl p) x dx) (oB p (K.refl p) x dx) (oB p (K.refl p) y dy) (oB p (K.refl p) y dy)
    (idc_transport_eq hB dx dy hu) (idc_transport_eq hB dx dy hu') he he' r

/-- The transport back along an element of the identity type in the other direction is the inverse of the
transport. -/
theorem idcTransport_symm {u u' : Sec.{v, u} (fun _ _ => PUnit.{max v u + 1}) p (K.refl p)}
    (hu : el (idc a x y) p (K.refl p) u) (hu' : el (idc a y x) p (K.refl p) u')
    (e : Sec.{v, u} (M p (K.refl p) x dx) p (K.refl p)) (he : el (B p (K.refl p) x dx) p (K.refl p) e) :
    rel (B p (K.refl p) x dx) (B p (K.refl p) x dx) p (K.refl p) (K.refl p)
      (idcTransport S oB hB dy dx hu' (idcTransport S oB hB dx dy hu e he) (idcTransport_el S oB hB dx dy hu e he))
      e :=
  coe_symm S (oB p (K.refl p) x dx) (oB p (K.refl p) y dy) (idc_transport_eq hB dx dy hu)
    (idc_transport_eq hB dy dx hu') he

end Transport

end Cd

end Sheaf.Glue
