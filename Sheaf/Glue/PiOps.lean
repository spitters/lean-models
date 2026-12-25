/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Sheaf.Glue.UniverseLaws

/-!
# The universe of sheaves with gluing: the operations of the product on elements

Let `pi D a b` be a product of the universe (`Sheaf/Glue/Cast.lean`). A raw element at a stage `q` has, at every
stage `s` below `q`, a function of the raw elements of the domain at `s` that are in the domain. So the abstraction
of a family of values is the family itself and the application is the value at the stage itself. This file has the
laws of these two operations up to the relation of elements `Cd.rel`.

* `Cd.pi_el_intro`: abstraction. A family of values, at the arguments of every later stage, that are elements of
  the codes of the family and commute with restriction at related arguments is an element of the product.
* `Cd.pi_app_el`: the value of an element of a product at an argument of a later stage is an element.
* `Cd.pi_rel_intro`: extensionality. Two elements of two equal products of the universe whose values at related
  arguments of every later stage are related are related. The converse, at the stage itself, is `Cd.pi_rel_app`.
* `Cd.pi_app_res`: the restriction of the value of an element at an argument is related to its value at the
  restriction of the argument.
-/

set_option autoImplicit false

universe v u

namespace Sheaf.Glue

open Sheaf

variable {K : BasePreorder.{v}} [Topology K] {Bs : Base.{v, u} K} [Base.Strict Bs]

namespace Cd

variable {p p' : K.P} {L : ∀ q, K.le q p → Type (max v u)} {L' : ∀ q, K.le q p' → Type (max v u)}
  {D : ∀ q (h : K.le q p), Sec.{v, u} L q h → Prop}
  {M : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h), D q h x → ∀ s, K.le s q → Type (max v u)}
  {D' : ∀ q (h : K.le q p'), Sec.{v, u} L' q h → Prop}
  {M' : ∀ q (h : K.le q p') (x : Sec.{v, u} L' q h), D' q h x → ∀ s, K.le s q → Type (max v u)}
  {a : Cd Bs p L} {b : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h) (d : D q h x), Cd Bs q (M q h x d)}
  {a' : Cd Bs p' L'} {b' : ∀ q (h : K.le q p') (x : Sec.{v, u} L' q h) (d : D' q h x), Cd Bs q (M' q h x d)}
  {q : K.P} {h : K.le q p} {h' : K.le q p'}

/-- Abstraction: a family of values that are elements of the codes of the family and that commute with
restriction, at related arguments, is an element of the product. -/
theorem pi_el_intro
    {f : Sec.{v, u} (fun q h => (x : Sec.{v, u} L q h) → (d : D q h x) → Sec.{v, u} (M q h x d) q (K.refl q)) q h}
    (he : ∀ s (k : K.le s q) x d, el (b s (K.trans k h) x d) s (K.refl s) (f s k x d))
    (hr : ∀ s (k : K.le s q) t (kt : K.le t s) x x' d d',
      rel a a t (K.trans kt (K.trans k h)) (K.trans kt (K.trans k h)) (rs x kt) x' →
      rel (b s (K.trans k h) x d) (b t (K.trans kt (K.trans k h)) x' d') t kt (K.refl t) (rs (f s k x d) kt)
        (f t (K.trans kt k) x' d')) : el (.pi D a b) q h f :=
  fun s k => ⟨he s k, hr s k⟩

/-- The value of an element of a product at an argument of a later stage is an element of the code of the family
at the argument. -/
theorem pi_app_el
    {f : Sec.{v, u} (fun q h => (x : Sec.{v, u} L q h) → (d : D q h x) → Sec.{v, u} (M q h x d) q (K.refl q)) q h}
    (hf : el (.pi D a b) q h f) (s : K.P) (k : K.le s q) (x : Sec.{v, u} L s (K.trans k h))
    (d : D s (K.trans k h) x) : el (b s (K.trans k h) x d) s (K.refl s) (f s k x d) :=
  (hf s k).1 x d

/-- The restriction of the value of an element of a product at an argument is related to its value at a related
argument of the later stage. -/
theorem pi_app_res
    {f : Sec.{v, u} (fun q h => (x : Sec.{v, u} L q h) → (d : D q h x) → Sec.{v, u} (M q h x d) q (K.refl q)) q h}
    (hf : el (.pi D a b) q h f) (s : K.P) (k : K.le s q) (t : K.P) (kt : K.le t s)
    (x : Sec.{v, u} L s (K.trans k h)) (x' : Sec.{v, u} L t (K.trans kt (K.trans k h)))
    (d : D s (K.trans k h) x) (d' : D t (K.trans kt (K.trans k h)) x')
    (r : rel a a t (K.trans kt (K.trans k h)) (K.trans kt (K.trans k h)) (rs x kt) x') :
    rel (b s (K.trans k h) x d) (b t (K.trans kt (K.trans k h)) x' d') t kt (K.refl t) (rs (f s k x d) kt)
      (f t (K.trans kt k) x' d') :=
  (hf s k).2 t kt x x' d d' r

/-- Extensionality of the product: two elements of two equal products of the universe whose values at related
arguments of every later stage are related, between the codes of the families at the arguments, are related. -/
theorem pi_rel_intro (o : Ok (.pi D a b)) (o' : Ok (.pi D' a' b')) (E : eq (.pi D a b) (.pi D' a' b') q h h')
    {f : Sec.{v, u} (fun q h => (x : Sec.{v, u} L q h) → (d : D q h x) → Sec.{v, u} (M q h x d) q (K.refl q)) q h}
    {g : Sec.{v, u} (fun q h => (x : Sec.{v, u} L' q h) → (d : D' q h x) → Sec.{v, u} (M' q h x d) q (K.refl q))
      q h'}
    (hf : el (.pi D a b) q h f) (hg : el (.pi D' a' b') q h' g)
    (H : ∀ s (k : K.le s q) x x' d d', rel a a' s (K.trans k h) (K.trans k h') x x' →
      rel (b s (K.trans k h) x d) (b' s (K.trans k h') x' d') s (K.refl s) (K.refl s) (f s k x d) (g s k x' d')) :
    rel (.pi D a b) (.pi D' a' b') q h h' f g :=
  Loc.unit fun s k t kt =>
    ⟨fun x x' d d' r =>
        rel_trans _ (b t _ (rs x kt) (dom_mono o.2.1 d kt)) _
          (o.2.2.2 s _ x d t kt (rs x kt) (dom_mono o.2.1 d kt) (rel_mono a a s _ _ x x (dom_rel o.2.1 d) t kt))
          (eqB_strict (h := h) (h' := h') o.2.1 o.2.2.2 o'.2.1 o'.2.2.2 E (K.trans kt k) (rs x kt) x'
            (dom_mono o.2.1 d kt) d' r)
          ((hf s k).2 t kt x (rs x kt) d (dom_mono o.2.1 d kt) (rel_mono a a s _ _ x x (dom_rel o.2.1 d) t kt))
          (H t (K.trans kt k) (rs x kt) x' (dom_mono o.2.1 d kt) d' r),
      fun x x' d d' r =>
        rel_trans _ (b' t _ (rs x' kt) (dom_mono o'.2.1 d' kt)) _
          (eqB_strict (h := h) (h' := h') o.2.1 o.2.2.2 o'.2.1 o'.2.2.2 E (K.trans kt k) x (rs x' kt) d
            (dom_mono o'.2.1 d' kt) r)
          (eq_symm _ _ (o'.2.2.2 s _ x' d' t kt (rs x' kt) (dom_mono o'.2.1 d' kt)
            (rel_mono a' a' s _ _ x' x' (dom_rel o'.2.1 d') t kt)))
          (H t (K.trans kt k) x (rs x' kt) d (dom_mono o'.2.1 d' kt) r)
          (rel_symm _ _ ((hg s k).2 t kt x' (rs x' kt) d' (dom_mono o'.2.1 d' kt)
            (rel_mono a' a' s _ _ x' x' (dom_rel o'.2.1 d') t kt)))⟩

end Cd

end Sheaf.Glue
