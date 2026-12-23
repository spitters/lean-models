/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.SetoidPresheaf

/-!
# Natural models over a preorder with a topology

A *natural model* (S. Awodey, *Natural models of homotopy type theory*, 2018) is a map of sheaves `tp : Tm → Ty`, from the terms
to the types, with a chosen pullback along every map into `Ty`, the context extension (`ContextExtension`). The type formers
are maps out of polynomial functors with a pullback square, stated here at every stage:

* `PiStructure tpA tpB tpC`: `Π` with domain, codomain and result in three levels;
* `EqStructure tpA tpP`: equality, with values in the level of propositions;
* `PropStructure tp₀`: the types of level `0` are the closed sieves;
* `UniverseStructure tp₀ tp₁`: a type of level `1` whose elements are the types of level `0`;
* `LiftStructure tp₀ tp₁`: every type of level `0` is, up to isomorphism, a type of level `1`.
-/

set_option autoImplicit false

namespace SheafModel

universe v w w₀ w₁ w₂ w₃ w₄ w₅ c

open Sheaf

variable {K : BasePreorder.{v}}

/-! ## Context extension -/

/-- **A chosen pullback of `tp` along `A : Γ ⟶ Ty`**: the extended context `obj`, the display map,
the variable, the commuting square, and its universal property (the pairing of a substitution
with a term over it, its two equations, and uniqueness up to the relation). -/
structure ContextExtension {Ty Tm : SetoidPresheaf.{v, w} K} (tp : SetoidPresheaf.Hom Tm Ty) {Γ : SetoidPresheaf.{v, c} K}
    (A : SetoidPresheaf.Hom Γ Ty) where
  /-- The extended context. -/
  obj : SetoidPresheaf.{v, c} K
  /-- The display map. -/
  disp : SetoidPresheaf.Hom obj Γ
  /-- The variable. -/
  var : SetoidPresheaf.Hom obj Tm
  /-- The square commutes. -/
  comm : SetoidPresheaf.Hom.Eqv (tp.comp var) (A.comp disp)
  /-- The pairing. -/
  lift : ∀ {Δ : SetoidPresheaf.{v, c} K} (σ : SetoidPresheaf.Hom Δ Γ) (a : SetoidPresheaf.Hom Δ Tm),
    SetoidPresheaf.Hom.Eqv (tp.comp a) (A.comp σ) → SetoidPresheaf.Hom Δ obj
  lift_disp : ∀ {Δ : SetoidPresheaf.{v, c} K} (σ : SetoidPresheaf.Hom Δ Γ) (a : SetoidPresheaf.Hom Δ Tm)
    (h : SetoidPresheaf.Hom.Eqv (tp.comp a) (A.comp σ)), SetoidPresheaf.Hom.Eqv (disp.comp (lift σ a h)) σ
  lift_var : ∀ {Δ : SetoidPresheaf.{v, c} K} (σ : SetoidPresheaf.Hom Δ Γ) (a : SetoidPresheaf.Hom Δ Tm)
    (h : SetoidPresheaf.Hom.Eqv (tp.comp a) (A.comp σ)), SetoidPresheaf.Hom.Eqv (var.comp (lift σ a h)) a
  /-- Uniqueness of the pairing. -/
  uniq : ∀ {Δ : SetoidPresheaf.{v, c} K} (f g : SetoidPresheaf.Hom Δ obj), SetoidPresheaf.Hom.Eqv (disp.comp f) (disp.comp g) →
    SetoidPresheaf.Hom.Eqv (var.comp f) (var.comp g) → SetoidPresheaf.Hom.Eqv f g

/-! ## Type formers -/

section Formers

variable {TyA TmA : SetoidPresheaf.{v, w₁} K} (tpA : SetoidPresheaf.Hom TmA TyA)
  {TyB TmB : SetoidPresheaf.{v, w₂} K} (tpB : SetoidPresheaf.Hom TmB TyB)
  {TyC TmC : SetoidPresheaf.{v, w₃} K} (tpC : SetoidPresheaf.Hom TmC TyC)

/-- **`Π` as a pullback square over the polynomial functor of `tpA`**: `Π : P_{tpA}(Ty_B) ⟶ Ty_C`,
`λ : P_{tpA}(Tm_B) ⟶ Tm_C`, the square `tp_C ∘ λ = Π ∘ P_{tpA}(tp_B)`, and its pullback property
pointwise: an element of `Tm_C` over `Π(A, B)` is `λ` of a unique family over `(A, B)` (`app`). -/
structure PiStructure where
  /-- The type former. -/
  Pi : SetoidPresheaf.Hom (SetoidPresheaf.Polynomial tpA TyB) TyC
  /-- Abstraction. -/
  lam : SetoidPresheaf.Hom (SetoidPresheaf.Polynomial tpA TmB) TmC
  /-- The square commutes. -/
  comm : SetoidPresheaf.Hom.Eqv (tpC.comp lam) (Pi.comp (SetoidPresheaf.Polynomial.map tpB))
  /-- Application: the family of an element over `Π(A, B)`. -/
  app : ∀ {p : K.P} (x : (SetoidPresheaf.Polynomial tpA TyB).V p) (f : TmC.V p),
    TyC.R (K.refl p) (tpC.map p f) (Pi.map p x) → (SetoidPresheaf.Polynomial tpA TmB).V p
  /-- The family lies over `(A, B)`. -/
  app_over : ∀ {p : K.P} (x : (SetoidPresheaf.Polynomial tpA TyB).V p) (f : TmC.V p)
    (h : TyC.R (K.refl p) (tpC.map p f) (Pi.map p x)),
    (SetoidPresheaf.Polynomial tpA TyB).R (K.refl p) ((SetoidPresheaf.Polynomial.map tpB).map p (app x f h)) x
  /-- `η`. -/
  lam_app : ∀ {p : K.P} (x : (SetoidPresheaf.Polynomial tpA TyB).V p) (f : TmC.V p)
    (h : TyC.R (K.refl p) (tpC.map p f) (Pi.map p x)), TmC.R (K.refl p) (lam.map p (app x f h)) f
  /-- `β`. -/
  app_lam : ∀ {p : K.P} (y : (SetoidPresheaf.Polynomial tpA TmB).V p)
    (h : TyC.R (K.refl p) (tpC.map p (lam.map p y)) (Pi.map p ((SetoidPresheaf.Polynomial.map tpB).map p y))),
    (SetoidPresheaf.Polynomial tpA TmB).R (K.refl p) (app ((SetoidPresheaf.Polynomial.map tpB).map p y) (lam.map p y) h) y

variable {TyP TmP : SetoidPresheaf.{v, w₀} K} (tpP : SetoidPresheaf.Hom TmP TyP)

/-- **Equality of two elements of a type of `tpA`, as a proposition of the level `tpP`**: the
type former (natural), reflexivity, the fibre over `Id(A, a, b)` inhabited exactly when `a` and
`b` are related (reflection: the extensional identity type of the setoid presentation) and proof
irrelevant. -/
structure EqStructure where
  /-- The equality type. -/
  Id : ∀ {p : K.P} (A : TyA.V p) (a b : TmA.V p), TyA.R (K.refl p) A (tpA.map p a) →
    TyA.R (K.refl p) A (tpA.map p b) → TyP.V p
  Id_R : ∀ {p q : K.P} (h : K.le q p) (A : TyA.V p) (A' : TyA.V q) (a b : TmA.V p)
    (a' b' : TmA.V q) (ha : TyA.R (K.refl p) A (tpA.map p a)) (hb : TyA.R (K.refl p) A (tpA.map p b))
    (ha' : TyA.R (K.refl q) A' (tpA.map q a')) (hb' : TyA.R (K.refl q) A' (tpA.map q b')),
    TyA.R h A A' → TmA.R h a a' → TmA.R h b b' → TyP.R h (Id A a b ha hb) (Id A' a' b' ha' hb')
  /-- Reflexivity. -/
  rfl : ∀ {p : K.P} (A : TyA.V p) (a : TmA.V p) (_ : TyA.R (K.refl p) A (tpA.map p a)), TmP.V p
  tp_rfl : ∀ {p : K.P} (A : TyA.V p) (a : TmA.V p) (ha : TyA.R (K.refl p) A (tpA.map p a)),
    TyP.R (K.refl p) (tpP.map p (rfl A a ha)) (Id A a a ha ha)
  /-- Reflection: an element over `Id(A, a, b)` relates `a` and `b`. -/
  reflect : ∀ {p : K.P} (A : TyA.V p) (a b : TmA.V p) (ha : TyA.R (K.refl p) A (tpA.map p a))
    (hb : TyA.R (K.refl p) A (tpA.map p b)) (e : TmP.V p),
    TyP.R (K.refl p) (tpP.map p e) (Id A a b ha hb) → TmA.R (K.refl p) a b
  /-- Related elements give `Id` the same type (with `rfl`, an element over `Id(A, a, b)`). -/
  Id_congr : ∀ {p : K.P} (A : TyA.V p) (a b : TmA.V p) (ha : TyA.R (K.refl p) A (tpA.map p a))
    (hb : TyA.R (K.refl p) A (tpA.map p b)), TmA.R (K.refl p) a b →
    TyP.R (K.refl p) (Id A a a ha ha) (Id A a b ha hb)
  /-- Proof irrelevance of the fibre. -/
  irrel : ∀ {p : K.P} (A : TyA.V p) (a b : TmA.V p) (ha : TyA.R (K.refl p) A (tpA.map p a))
    (hb : TyA.R (K.refl p) A (tpA.map p b)) (e e' : TmP.V p),
    TyP.R (K.refl p) (tpP.map p e) (Id A a b ha hb) →
    TyP.R (K.refl p) (tpP.map p e') (Id A a b ha hb) → TmP.R (K.refl p) e e'

end Formers

/-! ## Lifts and universes -/

section Levels

variable {Ty₀ Tm₀ : SetoidPresheaf.{v, w₀} K} (tp₀ : SetoidPresheaf.Hom Tm₀ Ty₀)
  {Ty₁ Tm₁ : SetoidPresheaf.{v, w₁} K} (tp₁ : SetoidPresheaf.Hom Tm₁ Ty₁)

/-- **The lift of a level into the next one** (cumulativity): maps `Ty₀ ⟶ Ty₁`, `Tm₀ ⟶ Tm₁`
forming a cartesian square over `tp₀`, `tp₁`: an element of `Tm₁` over a lifted type is the lift
of a unique element of `Tm₀`. -/
structure LiftStructure where
  /-- The lift of types. -/
  liftTy : SetoidPresheaf.Hom Ty₀ Ty₁
  /-- The lift of elements. -/
  liftTm : SetoidPresheaf.Hom Tm₀ Tm₁
  /-- The square commutes. -/
  comm : SetoidPresheaf.Hom.Eqv (tp₁.comp liftTm) (liftTy.comp tp₀)
  /-- The element of `Tm₀` under an element over a lifted type. -/
  down : ∀ {p : K.P} (A : Ty₀.V p) (b : Tm₁.V p),
    Ty₁.R (K.refl p) (tp₁.map p b) (liftTy.map p A) → Tm₀.V p
  down_tp : ∀ {p : K.P} (A : Ty₀.V p) (b : Tm₁.V p)
    (h : Ty₁.R (K.refl p) (tp₁.map p b) (liftTy.map p A)),
    Ty₀.R (K.refl p) (tp₀.map p (down A b h)) A
  lift_down : ∀ {p : K.P} (A : Ty₀.V p) (b : Tm₁.V p)
    (h : Ty₁.R (K.refl p) (tp₁.map p b) (liftTy.map p A)),
    Tm₁.R (K.refl p) (liftTm.map p (down A b h)) b
  down_lift : ∀ {p : K.P} (A : Ty₀.V p) (a : Tm₀.V p) (_ : Ty₀.R (K.refl p) (tp₀.map p a) A)
    (h : Ty₁.R (K.refl p) (tp₁.map p (liftTm.map p a)) (liftTy.map p A)),
    Tm₀.R (K.refl p) (down A (liftTm.map p a) h) a

/-- **A universe `U : 1 ⟶ Ty₁` classifying `tp₀`**: a global element `U` of `Ty₁`, the code of a
type of level `0` as an element over `U` (`code`), the type of an element over `U` (`el`),
inverse up to the relations, natural. -/
structure UniverseStructure {Ty₀ Tm₀ : SetoidPresheaf.{v, w₀} K} (tp₀ : SetoidPresheaf.Hom Tm₀ Ty₀)
    {Ty₁ Tm₁ : SetoidPresheaf.{v, w₁} K} (tp₁ : SetoidPresheaf.Hom Tm₁ Ty₁) where
  /-- The universe, at every stage. -/
  U : ∀ p : K.P, Ty₁.V p
  U_R : ∀ {p q : K.P} (h : K.le q p), Ty₁.R h (U p) (U q)
  /-- The code of a type. -/
  code : SetoidPresheaf.Hom Ty₀ Tm₁
  tp_code : ∀ {p : K.P} (A : Ty₀.V p), Ty₁.R (K.refl p) (tp₁.map p (code.map p A)) (U p)
  /-- The type of an element over `U`. -/
  el : ∀ {p : K.P} (a : Tm₁.V p), Ty₁.R (K.refl p) (tp₁.map p a) (U p) → Ty₀.V p
  el_R : ∀ {p q : K.P} (h : K.le q p) (a : Tm₁.V p) (a' : Tm₁.V q)
    (ha : Ty₁.R (K.refl p) (tp₁.map p a) (U p)) (ha' : Ty₁.R (K.refl q) (tp₁.map q a') (U q)),
    Tm₁.R h a a' → Ty₀.R h (el a ha) (el a' ha')
  el_code : ∀ {p : K.P} (A : Ty₀.V p), Ty₀.R (K.refl p) (el (code.map p A) (tp_code A)) A
  code_el : ∀ {p : K.P} (a : Tm₁.V p) (ha : Ty₁.R (K.refl p) (tp₁.map p a) (U p)),
    Tm₁.R (K.refl p) (code.map p (el a ha)) a

end Levels

/-! ## Propositions as the closed sieves -/

section PropOmega

variable [Topology K]

/-- **`Ω_J`**: the sieves closed for the topology, related along `h` when they agree below the
target. -/
@[reducible] def SetoidPresheaf.omegaClosed (K : BasePreorder.{v}) [Topology K] : SetoidPresheaf.{v, v} K where
  V p := {S : Sieve K p // ∀ (q : K.P) (h : K.le q p), (Topology.j S).1 q h → S.1 q h}
  R {_ q} h S T := ∀ (s : K.P) (h' : K.le s q), S.1.1 s (K.trans h' h) ↔ T.1.1 s h'
  R_refl _ _ _ _ := Iff.rfl
  R_symm {_ _ _} e s h' := (e s h').symm
  R_trans {_ _ _ _ h' _ _ _} e e' s k := (e s (K.trans k h')).trans (e' s k)
  res h S := ⟨Sieve.res h S.1, fun s k hs => S.2 s _ ((Topology.j_res h k S.1).1 hs)⟩
  res_R _ _ _ _ := Iff.rfl
  R_func {_ _ _ _ _ _} e e' s k := (e s k).symm.trans (e' s k)

variable {Ty₀ Tm₀ : SetoidPresheaf.{v, w₀} K} (tp₀ : SetoidPresheaf.Hom Tm₀ Ty₀)

/-- **The level of propositions is `Ω_J`, with `tp₀` restricted to subterminals**: an iso
`Ty₀ ≅ Ω_J` (`toΩ`, `ofΩ`), the fibre of `tp₀` over a proposition inhabited exactly when its sieve
contains the stage itself, and any two elements of a fibre related. -/
structure PropStructure where
  toΩ : SetoidPresheaf.Hom Ty₀ (SetoidPresheaf.omegaClosed K)
  ofΩ : SetoidPresheaf.Hom (SetoidPresheaf.omegaClosed K) Ty₀
  to_of : SetoidPresheaf.Hom.Eqv (toΩ.comp ofΩ) (SetoidPresheaf.Hom.id _)
  of_to : SetoidPresheaf.Hom.Eqv (ofΩ.comp toΩ) (SetoidPresheaf.Hom.id _)
  /-- An element over `A` exists exactly when `A` holds at the stage. -/
  inhab : ∀ {p : K.P} (A : Ty₀.V p), (toΩ.map p A).1.1 p (K.refl p) →
    {a : Tm₀.V p // Ty₀.R (K.refl p) (tp₀.map p a) A}
  holds : ∀ {p : K.P} (A : Ty₀.V p) (a : Tm₀.V p), Ty₀.R (K.refl p) (tp₀.map p a) A →
    (toΩ.map p A).1.1 p (K.refl p)
  /-- Proof irrelevance. -/
  irrel : ∀ {p : K.P} (a b : Tm₀.V p), Ty₀.R (K.refl p) (tp₀.map p a) (tp₀.map p b) →
    Tm₀.R (K.refl p) a b

end PropOmega

/-! ## One level, and the tower of five universes -/

/-- **A natural model** over the stages `K` with its topology, one level: a map of sheaves
`tp : Tm ⟶ Ty` with a chosen pullback along every map from a context of `SetoidPresheaf.{v, max c w} K`
into `Ty`. -/
structure NaturalModel (K : BasePreorder.{v}) [Topology K] where
  /-- The types. -/
  Ty : SetoidPresheaf.{v, w} K
  /-- The elements. -/
  Tm : SetoidPresheaf.{v, w} K
  /-- The typing map. -/
  tp : SetoidPresheaf.Hom Tm Ty
  /-- `Ty` is a sheaf. -/
  ty_sheaf : Ty.IsSheaf
  /-- `Tm` is a sheaf. -/
  tm_sheaf : Tm.IsSheaf
  /-- Context extension, for the contexts of `SetoidPresheaf.{v, max c w} K` (contexts at least as large as
  the types, so that the extension stays in the universe of its context). -/
  ext : ∀ {Γ : SetoidPresheaf.{v, max c w} K} (A : SetoidPresheaf.Hom Γ Ty), ContextExtension tp A

end SheafModel
