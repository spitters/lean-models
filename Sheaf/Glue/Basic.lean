/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Sheaf.Basic

/-!
# The universe of sheaves with gluing: truth on a cover, raw elements, base families

Let `K` be a preorder with a topology. The universe of sheaves of this directory is a family of codes indexed by a
stage `p` and by the types of the local values at the stages below `p` (`Sheaf/Glue/Code.lean`). This file has what
the codes are built from.

* `Loc q G`: the property `G` of the stages below `q` holds on a cover of `q`.
* `Sec L q h`: a raw element at the stage `q`, a local value at every stage below `q`; restriction (`rs`) is
  reindexing.
* `Base`: a family of base types, with a relation of elements `r` and an equality of base codes `e` at every stage
  below the stages of the two codes. Both are closed sieves and partial equivalence relations.
* `Base.Strict`: the elements of the base codes, a predicate on the raw elements. A relation that holds on a cover
  constrains a raw element only there; the elements are constrained at every stage.
* `Base.Amalg`: the amalgamation of a compatible family of elements over a cover, and the cast between two base
  codes that are equal at a stage. With these the base family is a family of sheaves.
-/

set_option autoImplicit false

universe v u

namespace Sheaf.Glue

open Sheaf

variable {K : BasePreorder.{v}} [Topology K]

/-! ## Truth on a cover -/

/-- The sieve of the stages below which `G` holds everywhere. -/
def allSieve {q : K.P} (G : ∀ s, K.le s q → Prop) : Sieve K q :=
  ⟨fun s k => ∀ t (kt : K.le t s), G t (K.trans kt k), fun _ _ _ h' H t kt => H t (K.trans kt h')⟩

/-- `G` holds on a cover of `q`: the forcing of `j G`. -/
def Loc (q : K.P) (G : ∀ s, K.le s q → Prop) : Prop := (allSieve G).Dense

namespace Loc

variable {q : K.P} {G G' : ∀ s, K.le s q → Prop}

/-- The property holds below the stages of the cover. -/
theorem her (x : Loc q G) : Loc q (fun s k => ∀ t (kt : K.le t s), G t (K.trans kt k)) :=
  Sieve.Dense.mono x fun _ _ Hs _ kt u ku => Hs u (K.trans ku kt)

/-- A cover of an earlier stage covers. -/
theorem cover {p : K.P} (C : Cover K p) (h : K.le q p) : Loc q (fun s k => Nonempty (C.C s (K.trans k h))) :=
  Sieve.Dense.mono (Cover.sieve_dense (Cover.res h C)) fun s k m t kt =>
    m.elim fun m => ⟨(Cover.res h C).mono s t k kt m⟩

theorem unit (H : ∀ s k, G s k) : Loc q G :=
  Sieve.Dense.mono (Sieve.top_dense q) fun _ _ _ t _ => H t _

theorem mono (H : ∀ s k, G s k → G' s k) (x : Loc q G) : Loc q G' :=
  Sieve.Dense.mono x fun _ _ Hs t kt => H _ _ (Hs t kt)

theorem res (x : Loc q G) (s : K.P) (k : K.le s q) : Loc s (fun t kt => G t (K.trans kt k)) :=
  Sieve.Dense.res x k

/-- Local character. -/
theorem of_dense {S : Sieve K q} (hS : S.Dense)
    (H : ∀ s (k : K.le s q), S.1 s k → Loc s (fun t kt => G t (K.trans kt k))) : Loc q G :=
  Sieve.Dense.local hS fun s k m => H s k m

theorem bind (x : Loc q G)
    (H : ∀ s (k : K.le s q), (∀ t (kt : K.le t s), G t (K.trans kt k)) → Loc s (fun t kt => G' t (K.trans kt k))) :
    Loc q G' :=
  of_dense x H

theorem join (x : Loc q (fun s k => Loc s (fun t kt => G t (K.trans kt k)))) : Loc q G :=
  bind x fun s _ H => H s (K.refl s)

theorem and (x : Loc q G) (y : Loc q G') : Loc q (fun s k => G s k ∧ G' s k) :=
  Sieve.Dense.mono (Sieve.Dense.and x y) fun _ _ H t kt => ⟨H.1 t kt, H.2 t kt⟩

/-- Truth on a cover with witnesses. -/
theorem of_cover (C : Cover K q)
    (H : ∀ s (k : K.le s q), C.C s k → Loc s (fun t kt => G t (K.trans kt k))) : Loc q G :=
  of_dense C.sieve_dense fun s k m => m.elim fun m => H s k m

end Loc

/-- The empty sieve covers `q`. -/
abbrev Bot (q : K.P) : Prop := Loc q (fun _ _ => False)

/-! ## Raw elements -/

/-- The raw elements at the stage `q` for the local values `L`: a local value at every stage below `q`. -/
abbrev Sec {p : K.P} (L : ∀ q, K.le q p → Type (max v u)) (q : K.P) (h : K.le q p) : Type (max v u) :=
  ∀ s (k : K.le s q), L s (K.trans k h)

/-- The restriction of a raw element. -/
@[reducible] def rs {p : K.P} {L : ∀ q, K.le q p → Type (max v u)} {q : K.P} {h : K.le q p} (x : Sec L q h)
    {s : K.P} (k : K.le s q) : Sec L s (K.trans k h) :=
  fun t kt => x t (K.trans kt k)

/-! ## The base family and the codes -/

/-- A family of base types with a relation of elements and an equality, at every stage: closed sieves that are
partial equivalence relations. -/
structure Base (K : BasePreorder.{v}) [Topology K] : Type (max v u + 1) where
  /-- The base codes at a stage. -/
  T : K.P → Type (max v u)
  /-- The local values. -/
  L : {p : K.P} → T p → ∀ q, K.le q p → Type (max v u)
  /-- The relation of elements at a stage below both codes. -/
  r : {p p' : K.P} → (t : T p) → (t' : T p') → (q : K.P) → (h : K.le q p) → (h' : K.le q p') →
    Sec.{v, u} (L t) q h → Sec.{v, u} (L t') q h' → Prop
  /-- The equality of base codes at a stage below both. -/
  e : {p p' : K.P} → T p → T p' → (q : K.P) → K.le q p → K.le q p' → Prop
  r_mono : ∀ {p p' : K.P} {t : T p} {t' : T p'} {q : K.P} {h : K.le q p} {h' : K.le q p'} {x y},
    r t t' q h h' x y → ∀ s (k : K.le s q), r t t' s (K.trans k h) (K.trans k h') (rs x k) (rs y k)
  r_loc : ∀ {p p' : K.P} {t : T p} {t' : T p'} {q : K.P} {h : K.le q p} {h' : K.le q p'} {x y},
    Loc q (fun s k => r t t' s (K.trans k h) (K.trans k h') (rs x k) (rs y k)) → r t t' q h h' x y
  e_mono : ∀ {p p' : K.P} {t : T p} {t' : T p'} {q : K.P} {h : K.le q p} {h' : K.le q p'},
    e t t' q h h' → ∀ s (k : K.le s q), e t t' s (K.trans k h) (K.trans k h')
  e_loc : ∀ {p p' : K.P} {t : T p} {t' : T p'} {q : K.P} {h : K.le q p} {h' : K.le q p'},
    Loc q (fun s k => e t t' s (K.trans k h) (K.trans k h')) → e t t' q h h'
  r_symm : ∀ {p p' : K.P} {t : T p} {t' : T p'} {q : K.P} {h : K.le q p} {h' : K.le q p'} {x y},
    r t t' q h h' x y → r t' t q h' h y x
  e_symm : ∀ {p p' : K.P} {t : T p} {t' : T p'} {q : K.P} {h : K.le q p} {h' : K.le q p'},
    e t t' q h h' → e t' t q h' h
  eE : ∀ {p p' p'' : K.P} {t : T p} {t' : T p'} {t'' : T p''} {q : K.P} {h : K.le q p} {h' : K.le q p'}
    {h'' : K.le q p''}, e t t' q h h' → e t t'' q h h'' → e t' t'' q h' h''
  eT : ∀ {p p' p'' : K.P} {t : T p} {t' : T p'} {t'' : T p''} {q : K.P} {h : K.le q p} {h' : K.le q p'}
    {h'' : K.le q p''}, e t t' q h h' → e t' t'' q h' h'' → e t t'' q h h''
  rE : ∀ {p p' p'' : K.P} {t : T p} {t' : T p'} {t'' : T p''} {q : K.P} {h : K.le q p} {h' : K.le q p'}
    {h'' : K.le q p''} {x y z}, e t t' q h h' → e t t'' q h h'' → r t t' q h h' x y → r t t'' q h h'' x z →
    r t' t'' q h' h'' y z
  rT : ∀ {p p' p'' : K.P} {t : T p} {t' : T p'} {t'' : T p''} {q : K.P} {h : K.le q p} {h' : K.le q p'}
    {h'' : K.le q p''} {x y z}, e t t' q h h' → e t' t'' q h' h'' → r t t' q h h' x y → r t' t'' q h' h'' y z →
    r t t'' q h h'' x z

/-- The elements of the base codes: a predicate on the raw elements, inside the domain of the relation and stable
under restriction. The relation of a base family may constrain a raw element only on a cover; the elements are the raw
elements that are constrained at every stage. -/
class Base.Strict {K : BasePreorder.{v}} [Topology K] (Bs : Base.{v, u} K) where
  /-- The elements of a base code at a stage. -/
  el : ∀ {p : K.P} (t : Bs.T p) (q : K.P) (h : K.le q p), Sec.{v, u} (Bs.L t) q h → Prop
  el_mono : ∀ {p : K.P} {t : Bs.T p} {q : K.P} {h : K.le q p} {x : Sec.{v, u} (Bs.L t) q h},
    el t q h x → ∀ s (k : K.le s q), el t s (K.trans k h) (rs x k)
  el_rel : ∀ {p : K.P} {t : Bs.T p} {q : K.P} {h : K.le q p} {x : Sec.{v, u} (Bs.L t) q h},
    el t q h x → Bs.r t t q h h x x

/-- The amalgamation and the cast for the base codes: the base family is a family of sheaves. -/
structure Base.Amalg {K : BasePreorder.{v}} [Topology K] (Bs : Base.{v, u} K) [Base.Strict Bs] where
  /-- The amalgamation of a compatible family of elements over a cover. -/
  gl : ∀ {p : K.P} (t : Bs.T p) (q : K.P) (h : K.le q p) (V : Cover K q)
    (g : ∀ s (k : K.le s q), V.C s k → Sec.{v, u} (Bs.L t) s (K.trans k h)),
    (∀ s k m, Base.Strict.el t s (K.trans k h) (g s k m)) →
    (∀ s (k : K.le s q) (m : V.C s k) t' (kt : K.le t' s) (m' : V.C t' (K.trans kt k)),
      Bs.r t t t' (K.trans kt (K.trans k h)) (K.trans kt (K.trans k h)) (rs (g s k m) kt) (g t' (K.trans kt k) m')) →
    Sec.{v, u} (Bs.L t) q h
  gl_el : ∀ {p : K.P} (t : Bs.T p) (q : K.P) (h : K.le q p) (V : Cover K q) g he hc,
    Base.Strict.el t q h (gl t q h V g he hc)
  gl_spec : ∀ {p : K.P} (t : Bs.T p) (q : K.P) (h : K.le q p) (V : Cover K q) g he hc s (k : K.le s q)
    (m : V.C s k), Bs.r t t s (K.trans k h) (K.trans k h) (g s k m) (rs (gl t q h V g he hc) k)
  /-- The cast between two base codes that are equal at a stage. -/
  cast : ∀ {p p' : K.P} (t : Bs.T p) (t' : Bs.T p') (q : K.P) (h : K.le q p) (h' : K.le q p'),
    Bs.e t t' q h h' → (x : Sec.{v, u} (Bs.L t) q h) → Base.Strict.el t q h x → Sec.{v, u} (Bs.L t') q h'
  cast_el : ∀ {p p' : K.P} (t : Bs.T p) (t' : Bs.T p') (q : K.P) (h : K.le q p) (h' : K.le q p') E x hx,
    Base.Strict.el t' q h' (cast t t' q h h' E x hx)
  cast_spec : ∀ {p p' : K.P} (t : Bs.T p) (t' : Bs.T p') (q : K.P) (h : K.le q p) (h' : K.le q p') E x hx,
    Bs.r t t' q h h' x (cast t t' q h h' E x hx)

/-- The cover of the stages below which a property holds, for a property that holds on a cover. -/
def Loc.toCover {q : K.P} {G : ∀ s, K.le s q → Prop} (H : Loc q G) : Cover K q :=
  Sieve.toCover (allSieve G) H

end Sheaf.Glue
