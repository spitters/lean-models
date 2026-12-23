/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Cwf.Quot
import Cwf.Bool
import Cwf.IdJ
import Cwf.Instances.Code

/-!
# The model of containers

A container `S ◃ P` is a type of shapes with a type of positions for each shape. A morphism maps
shapes forward and positions backward. It is written here fibrewise: `Elt Q X` is a shape of `X`
with a map of its positions to `Q`, and a morphism `X → Y` is a family `∀ s, Elt (X.P s) Y`.

`cwfOf E` is the natural model for any family of codes `U ℓ` with a container `E A` for each code: a
type over `Γ` is a family of codes over the shapes of `Γ`, a term is a family of codes with elements
of `Elt`, and context extension adds the positions. `cwf` is the instance with the propositions
(without positions) at level `0` and all containers of `Type u` at each level `ℓ + 1`.

Formers of `cwf`, all without `Classical.choice`: `pi` (`PiF Level.imax`), `sig`, `empty`, `boolF`,
`omega` (`NoContent` holds at level `0`), `quot`, and the identity type without reflection `intId`, which
compares the shapes of two terms. There is no identity type with reflection (`no_extId`), and
two terms with an inhabited identity type can differ (`intId_not_reflecting`).

`cwf` has no universe tower, for the reason given in `Cwf/Instances/Code.lean`.

Counterpart: M. Abbott, T. Altenkirch, N. Ghani, *Containers: constructing strictly positive types* (2005);
T. von Glehn, *Polynomials and models of type theory* (2015), for the model.
-/

namespace Cwf

universe u v

namespace ContF

open Cat

/-- A container. -/
structure Cont : Type (u + 1) where
  /-- The shapes. -/
  S : Type u
  /-- The positions. -/
  P : S → Type u

/-- **A shape with its positions in `Q`**: an element of the extension of the container at `Q`. -/
structure Elt (Q : Type u) (X : Cont.{u}) : Type u where
  /-- The shape. -/
  sh : X.S
  /-- The positions. -/
  pos : X.P sh → Q

namespace Elt

variable {Q R : Type u} {X : Cont.{u}}

/-- The functorial action in the type of positions. -/
@[reducible] def map (k : Q → R) (x : Elt Q X) : Elt R X := ⟨x.sh, fun p => k (x.pos p)⟩

theorem ext_pos {s : X.S} {f g : X.P s → Q} (h : ∀ p, f p = g p) : (⟨s, f⟩ : Elt Q X) = ⟨s, g⟩ :=
  congrArg (Elt.mk s) (funext h)

/-- Elements with the same shape are equal when that shape has no positions. -/
theorem ext_empty {x y : Elt Q X} (h : x.sh = y.sh) (he : X.P x.sh → False) : x = y := by
  obtain ⟨s, f⟩ := x
  obtain ⟨t, g⟩ := y
  cases h
  exact ext_pos fun p => (he p).elim

/-- A position of one of two equal elements is a position of the other. -/
theorem pos_of_eq {x y : Elt Q X} (h : x = y) (p : X.P x.sh) : ∃ q, x.pos p = y.pos q := by
  subst h
  exact ⟨p, rfl⟩

theorem map_injective {k : Q → R} (hk : ∀ a b, k a = k b → a = b) {x y : Elt Q X}
    (h : map k x = map k y) : x = y := by
  obtain ⟨s, f⟩ := x
  obtain ⟨t, g⟩ := y
  obtain rfl : s = t := congrArg Elt.sh h
  have e : (fun p => k (f p)) = fun p => k (g p) := eq_of_heq (Elt.mk.inj h).2
  exact ext_pos fun p => hk _ _ (congrFun e p)

end Elt

/-- The category of containers. -/
@[reducible] def contCat : Cat.{u + 1, u} where
  Obj := Cont.{u}
  Hom X Y := (s : X.S) → Elt (X.P s) Y
  id _ := fun s => ⟨s, fun p => p⟩
  comp f g := fun s => (g (f s).sh).map (f s).pos
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-! ## The natural model of a family of codes -/

section Model

variable {U : Nat → Type v} (E : (ℓ : Nat) → U ℓ → Cont.{u})

/-- Transport along an equation of codes. -/
abbrev castElt {E : (ℓ : Nat) → U ℓ → Cont.{u}} {ℓ : Nat} {Q : Type u} {A B : U ℓ} (h : A = B)
    (x : Elt Q (E ℓ A)) : Elt Q (E ℓ B) :=
  cast (congrArg (fun A => Elt Q (E ℓ A)) h) x

variable {E}

theorem castElt_heq {ℓ : Nat} {Q : Type u} {A B : U ℓ} (h : A = B) (x : Elt Q (E ℓ A)) :
    HEq (castElt (E := E) h x) x := cast_heq _ _

theorem map_castElt {ℓ : Nat} {Q R : Type u} (k : Q → R) {A B : U ℓ} (h : A = B)
    (x : Elt Q (E ℓ A)) : (castElt (E := E) h x).map k = castElt (E := E) h (x.map k) := by
  cases h
  rfl

theorem tm_ext {ℓ : Nat} {Q : Type u} {s t : Σ A : U ℓ, Elt Q (E ℓ A)} (h : s.1 = t.1)
    (h' : HEq s.2 t.2) : s = t := by
  obtain ⟨a, x⟩ := s
  obtain ⟨b, y⟩ := t
  cases h
  cases h'
  rfl

theorem castElt_congr {ℓ : Nat} {Q : Type u} {s t : Σ A : U ℓ, Elt Q (E ℓ A)} (e : s = t) {X : U ℓ}
    (h₁ : s.1 = X) (h₂ : t.1 = X) : castElt (E := E) h₁ s.2 = castElt (E := E) h₂ t.2 := by
  subst e
  rfl

/-- The sum of a container and a family of containers: context extension and `Σ`. -/
@[reducible] def sum (X : Cont.{u}) (Y : X.S → Cont.{u}) : Cont.{u} :=
  ⟨Σ s : X.S, (Y s).S, fun z => X.P z.1 ⊕ (Y z.1).P z.2⟩

variable {X : Cont.{u}} {Y : X.S → Cont.{u}} {Q R : Type u}

/-- Pairing. -/
@[reducible] def pairF (x : Elt Q X) (y : Elt Q (Y x.sh)) : Elt Q (sum X Y) :=
  ⟨⟨x.sh, y.sh⟩, fun p => Sum.elim x.pos y.pos p⟩

/-- The first component. -/
@[reducible] def fstF (z : Elt Q (sum X Y)) : Elt Q X := ⟨z.sh.1, fun p => z.pos (Sum.inl p)⟩

/-- The second component. -/
@[reducible] def sndF (z : Elt Q (sum X Y)) : Elt Q (Y z.sh.1) :=
  ⟨z.sh.2, fun p => z.pos (Sum.inr p)⟩

theorem pairF_eta (z : Elt Q (sum X Y)) : pairF (fstF z) (sndF z) = z :=
  Elt.ext_pos fun p =>
    match p with
    | Sum.inl _ => rfl
    | Sum.inr _ => rfl

theorem map_pairF (k : Q → R) (x : Elt Q X) (y : Elt Q (Y x.sh)) :
    (pairF x y).map k = pairF (Y := Y) (x.map k) (y.map k) :=
  Elt.ext_pos fun p =>
    match p with
    | Sum.inl _ => rfl
    | Sum.inr _ => rfl

theorem pairF_congr {x x' : Elt Q X} (h : x = x') {y : Elt Q (Y x.sh)} {y' : Elt Q (Y x'.sh)}
    (h' : HEq y y') : pairF (Y := Y) x y = pairF x' y' := by
  subst h
  cases h'
  rfl

theorem sum_ext {ℓ : Nat} {A : X.S → U ℓ} {z z' : Elt Q (sum X fun s => E ℓ (A s))}
    (h : fstF z = fstF z')
    (h' : (⟨A z.sh.1, sndF z⟩ : Σ A : U ℓ, Elt Q (E ℓ A)) = ⟨A z'.sh.1, sndF z'⟩) : z = z' := by
  rw [← pairF_eta z, ← pairF_eta z']
  exact pairF_congr h (Sigma.mk.inj h').2

variable (E) in
/-- **The natural model of containers** with the types given by the codes `U`. -/
@[reducible] def cwfOf : CwF.{u + 1, u, max u v} contCat.{u} where
  one := ⟨PUnit, fun _ => PEmpty⟩
  bang _ := fun _ => ⟨PUnit.unit, fun p => p.elim⟩
  bang_unique _ := funext fun _ => Elt.ext_pos fun p => p.elim
  Ty ℓ Γ := Γ.S → U ℓ
  subTy σ A := fun d => A (σ d).sh
  subTy_id _ := rfl
  subTy_comp _ _ _ := rfl
  Tm ℓ Γ := (s : Γ.S) → Σ A : U ℓ, Elt (Γ.P s) (E ℓ A)
  subTm σ t := fun d => ⟨(t (σ d).sh).1, (t (σ d).sh).2.map (σ d).pos⟩
  subTm_id _ := rfl
  subTm_comp _ _ _ := rfl
  tp t := fun s => (t s).1
  tp_subTm _ _ := rfl
  ext {ℓ} Γ A := sum Γ fun s => E ℓ (A s)
  p _ := fun x => ⟨x.1, Sum.inl⟩
  q A := fun x => ⟨A x.1, ⟨x.2, Sum.inr⟩⟩
  tp_q _ := rfl
  pair σ a h := fun d => pairF (σ d) (castElt (congrFun h d) (a d).2)
  p_pair _ _ _ := rfl
  q_pair _ a h := funext fun d => tm_ext (congrFun h d).symm (castElt_heq (congrFun h d) (a d).2)
  hom_ext _ _ h1 h2 := funext fun d => sum_ext (congrFun h1 d) (congrFun h2 d)

end Model

/-! ## The codes: propositions at level `0`, all containers above -/

/-- The containers of level `ℓ`: propositions without positions at `0`. -/
def Code : Nat → Type (u + 1)
  | 0 => ULift.{u + 1} Prop
  | _ + 1 => Cont.{u}

/-- The container of a code. -/
def El : {ℓ : Nat} → Code.{u} ℓ → Cont.{u}
  | 0, P => ⟨ULift.{u} (PLift P.down), fun _ => PEmpty⟩
  | _ + 1, X => X

/-- **The natural model of containers.** -/
@[reducible] def cwf : CwF.{u + 1, u, u + 1} contCat.{u} := cwfOf @El.{u}

/-- Transport along an equation of codes. -/
abbrev castCode {ℓ : Nat} {Q : Type u} {A B : Code.{u} ℓ} (h : A = B) (x : Elt Q (El A)) :
    Elt Q (El B) :=
  castElt (E := @El.{u}) h x

/-- The code of a proposition. -/
def prop (P : Prop) : Code.{u} 0 := ULift.up P

/-- A proof as an element. -/
def prove {Q : Type u} {P : Prop} (h : P) : Elt Q (El (prop.{u} P)) := ⟨⟨⟨h⟩⟩, fun p => p.elim⟩

/-- An element as a proof. -/
theorem holds {P : Prop} (x : (El (prop.{u} P)).S) : P := x.down.down

theorem prop_sub {Q : Type u} {P : Code.{u} 0} (x y : Elt Q (El P)) : x = y := by
  refine Elt.ext_empty ?_ fun p => p.elim
  obtain ⟨⟨⟨_⟩⟩, _⟩ := x
  obtain ⟨⟨⟨_⟩⟩, _⟩ := y
  rfl

/-- The code of a container, at a positive level. -/
def ofCont : (ℓ : Nat) → 0 < ℓ → Cont.{u} → Code.{u} ℓ
  | 0, h, _ => absurd h (Nat.lt_irrefl 0)
  | _ + 1, _, X => X

/-- The code has the elements of the container. -/
def ofIso : (ℓ : Nat) → (h : 0 < ℓ) → (X : Cont.{u}) → (Q : Type u) →
    Iso (Elt Q (El (ofCont ℓ h X))) (Elt Q X)
  | 0, h, _, _ => absurd h (Nat.lt_irrefl 0)
  | _ + 1, _, X, Q => Iso.refl (Elt Q X)

theorem ofIso_map : (ℓ : Nat) → (h : 0 < ℓ) → (X : Cont.{u}) → {Q R : Type u} → (k : Q → R) →
    (x : Elt Q (El (ofCont ℓ h X))) → (ofIso ℓ h X R).to (x.map k) = ((ofIso ℓ h X Q).to x).map k
  | 0, h, _, _, _, _, _ => absurd h (Nat.lt_irrefl 0)
  | _ + 1, _, _, _, _, _, _ => rfl

theorem ofIso_inv_map (ℓ : Nat) (h : 0 < ℓ) (X : Cont.{u}) {Q R : Type u} (k : Q → R)
    (x : Elt Q X) : ((ofIso ℓ h X Q).inv x).map k = (ofIso ℓ h X R).inv (x.map k) := by
  apply (ofIso ℓ h X R).to_injective
  rw [ofIso_map, (ofIso ℓ h X Q).to_inv, (ofIso ℓ h X R).to_inv]

/-! ## `Π` -/

/-- The container of the dependent functions: a function on shapes, with for every position of the
codomain either a position of the argument or the mark that it comes from the context; the positions
are the marked ones. -/
def piCont (A : Cont.{u}) (B : A.S → Cont.{u}) : Cont.{u} where
  S := Σ b : (∀ a : A.S, (B a).S), ∀ a : A.S, (B a).P (b a) → PUnit.{u + 1} ⊕ A.P a
  P f := Σ a : A.S, { q : (B a).P (f.1 a) // f.2 a q = Sum.inl PUnit.unit }

/-- The mark of a position. -/
@[reducible] def mark {Q R : Type u} (z : Q ⊕ R) : PUnit.{u + 1} ⊕ R :=
  Sum.elim (fun _ => Sum.inl PUnit.unit) Sum.inr z

/-- The position in the context of a marked position. -/
def fromCtx {Q R : Type u} : (z : Q ⊕ R) → mark z = Sum.inl PUnit.unit → Q
  | Sum.inl q, _ => q
  | Sum.inr _, h => nomatch h

/-- A position from its mark. -/
def toBody {Q R : Type u} : (z : PUnit.{u + 1} ⊕ R) → (z = Sum.inl PUnit.unit → Q) → Q ⊕ R
  | Sum.inl PUnit.unit, k => Sum.inl (k rfl)
  | Sum.inr r, _ => Sum.inr r

/-- The weakening of a map of positions. -/
@[reducible] def wkP {Q Q' : Type u} (k : Q → Q') (R : Type u) (z : Q ⊕ R) : Q' ⊕ R :=
  Sum.elim (fun q => Sum.inl (k q)) Sum.inr z

section Pi

variable {A : Cont.{u}} {B : A.S → Cont.{u}} {Q Q' : Type u}

/-- Abstraction. -/
def lamF (b : ∀ a : A.S, Elt (Q ⊕ A.P a) (B a)) : Elt Q (piCont A B) :=
  ⟨⟨fun a => (b a).sh, fun a q => mark ((b a).pos q)⟩, fun x => fromCtx ((b x.1).pos x.2.1) x.2.2⟩

/-- The body of a function. -/
def unlamF (f : Elt Q (piCont A B)) : ∀ a : A.S, Elt (Q ⊕ A.P a) (B a) :=
  fun a => ⟨f.sh.1 a, fun q => toBody (f.sh.2 a q) fun h => f.pos ⟨a, q, h⟩⟩

theorem unlamF_lamF (b : ∀ a : A.S, Elt (Q ⊕ A.P a) (B a)) : unlamF (lamF b) = b := by
  funext a
  refine Elt.ext_pos fun q => ?_
  show toBody (mark ((b a).pos q)) (fun h => fromCtx ((b a).pos q) h) = (b a).pos q
  cases (b a).pos q with
  | inl _ => rfl
  | inr _ => rfl

theorem fromCtx_toBody {R : Type u} (z : PUnit.{u + 1} ⊕ R) (e : z = Sum.inl PUnit.unit)
    (k : z = Sum.inl PUnit.unit → Q) (h : mark (toBody z k) = Sum.inl PUnit.unit) :
    fromCtx (toBody z k) h = k e := by
  subst e
  rfl

theorem mark_toBody {R : Type u} (z : PUnit.{u + 1} ⊕ R) (k : z = Sum.inl PUnit.unit → Q) :
    mark (toBody z k) = z := by
  revert k
  cases z with
  | inl _ => intro _; rfl
  | inr _ => intro _; rfl

theorem piCont_ext {sh : ∀ a : A.S, (B a).S} {m m' : ∀ a : A.S, (B a).P (sh a) → PUnit.{u + 1} ⊕ A.P a}
    {k : (piCont A B).P ⟨sh, m⟩ → Q} {k' : (piCont A B).P ⟨sh, m'⟩ → Q} (e : m' = m)
    (hk : ∀ a q h h', k' ⟨a, q, h'⟩ = k ⟨a, q, h⟩) :
    (⟨⟨sh, m'⟩, k'⟩ : Elt Q (piCont A B)) = ⟨⟨sh, m⟩, k⟩ := by
  subst e
  exact Elt.ext_pos (X := piCont A B) fun x => hk x.1 x.2.1 x.2.2 x.2.2

theorem lamF_unlamF (f : Elt Q (piCont A B)) : lamF (unlamF f) = f :=
  piCont_ext (funext fun _ => funext fun _ => mark_toBody _ _)
    fun a q h h' => fromCtx_toBody (f.sh.2 a q) h (fun h => f.pos ⟨a, q, h⟩) h'

theorem toBody_map {R : Type u} (k : Q → Q') (z : PUnit.{u + 1} ⊕ R)
    (g : z = Sum.inl PUnit.unit → Q) : toBody z (fun h => k (g h)) = wkP k R (toBody z g) := by
  revert g
  cases z with
  | inl _ => intro _; rfl
  | inr _ => intro _; rfl

theorem unlamF_map (k : Q → Q') (f : Elt Q (piCont A B)) :
    unlamF (f.map k) = fun a => (unlamF f a).map (wkP k (A.P a)) := by
  funext a
  exact Elt.ext_pos fun q => toBody_map k (f.sh.2 a q) fun h => f.pos ⟨a, q, h⟩

end Pi

/-- The code of a dependent product. -/
def piC : {ℓ ℓ' : Nat} → (A : Code.{u} ℓ) → ((El A).S → Code.{u} ℓ') → Code.{u} (Level.imax ℓ ℓ')
  | _, 0, A, B => prop (∀ a : (El A).S, (B a).down)
  | ℓ, n + 1, A, B => ofCont (Level.imax ℓ (n + 1)) (Code.imax_pos ℓ n)
      (piCont (El A) fun a => El (B a))

/-- The elements of a dependent product are the families of elements over the extended context. -/
def piIso : {ℓ ℓ' : Nat} → (A : Code.{u} ℓ) → (B : (El A).S → Code.{u} ℓ') → (Q : Type u) →
    Iso (Elt Q (El (piC A B))) (∀ a : (El A).S, Elt (Q ⊕ (El A).P a) (El (B a)))
  | _, 0, _, _, _ =>
    { to := fun f a => ⟨⟨⟨holds f.sh a⟩⟩, fun p => p.elim⟩
      inv := fun f => prove fun a => (f a).sh.down.down
      inv_to := fun _ => prop_sub _ _
      to_inv := fun _ => funext fun _ => prop_sub _ _ }
  | ℓ, n + 1, A, B, Q =>
    { to := fun f => unlamF ((ofIso _ (Code.imax_pos ℓ n) _ Q).to f)
      inv := fun b => (ofIso _ (Code.imax_pos ℓ n) (piCont (El A) fun a => El (B a)) Q).inv (lamF b)
      inv_to := fun f => (congrArg (ofIso _ (Code.imax_pos ℓ n) _ Q).inv (lamF_unlamF _)).trans
        ((ofIso _ (Code.imax_pos ℓ n) _ Q).inv_to f)
      to_inv := fun b => (congrArg unlamF ((ofIso _ (Code.imax_pos ℓ n) _ Q).to_inv _)).trans
        (unlamF_lamF b) }

theorem piIso_map : {ℓ ℓ' : Nat} → (A : Code.{u} ℓ) → (B : (El A).S → Code.{u} ℓ') →
    {Q R : Type u} → (k : Q → R) → (f : Elt Q (El (piC A B))) →
    (piIso A B R).to (f.map k) = fun a => ((piIso A B Q).to f a).map (wkP k ((El A).P a))
  | _, 0, _, _, _, _, _, _ => funext fun _ => prop_sub _ _
  | ℓ, n + 1, _, _, _, _, k, f =>
    (congrArg unlamF (ofIso_map _ (Code.imax_pos ℓ n) _ k f)).trans (unlamF_map k _)

theorem piIso_inv_map {ℓ ℓ' : Nat} (A : Code.{u} ℓ) (B : (El A).S → Code.{u} ℓ') {Q R : Type u}
    (k : Q → R) (b : ∀ a : (El A).S, Elt (Q ⊕ (El A).P a) (El (B a))) :
    ((piIso A B Q).inv b).map k = (piIso A B R).inv fun a => (b a).map (wkP k ((El A).P a)) := by
  apply (piIso A B R).to_injective
  rw [piIso_map, (piIso A B Q).to_inv, (piIso A B R).to_inv]

/-- **`Π`-types**, at Lean's rule. -/
def pi : cwf.{u}.PiF Level.imax where
  Pi A B := fun s => piC (A s) fun x => B ⟨s, x⟩
  subTy_Pi _ _ _ := rfl
  lam A b := fun s =>
    ⟨piC (A s) (fun x => (b ⟨s, x⟩).1), (piIso _ _ _).inv fun x => (b ⟨s, x⟩).2⟩
  tp_lam _ _ := rfl
  subTm_lam σ A b := funext fun d =>
    tm_ext rfl (heq_of_eq (piIso_inv_map (A (σ d).sh) _ (σ d).pos _))
  unlam A B f h := fun x =>
    ⟨B x, (piIso (A x.1) (fun y => B ⟨x.1, y⟩) _).to (castCode (congrFun h x.1) (f x.1).2) x.2⟩
  tp_unlam _ _ _ _ := rfl
  unlam_lam {_ _ Γ} A b _ := funext fun x => by
    have e := congrFun ((piIso (A x.1) (fun y => (b ⟨x.1, y⟩).1) (Γ.P x.1)).to_inv
      fun y => (b ⟨x.1, y⟩).2) x.2
    exact tm_ext rfl (heq_of_eq e)
  lam_unlam A B f h := funext fun s =>
    tm_ext (congrFun h s).symm
      ((heq_of_eq ((piIso (A s) (fun x => B ⟨s, x⟩) _).inv_to (castCode (congrFun h s) (f s).2))).trans
        (castElt_heq (congrFun h s) (f s).2))

/-! ## `Σ` -/

/-- The code of a dependent sum: pairs of shapes, the sum of the positions. -/
def sigC {ℓ ℓ' : Nat} (A : Code.{u} ℓ) (B : (El A).S → Code.{u} ℓ') :
    Code.{u} (max 1 (max ℓ ℓ')) :=
  ofCont _ (Code.max_pos _) (sum (El A) fun a => El (B a))

/-- The elements of a dependent sum. -/
abbrev sigIso {ℓ ℓ' : Nat} (A : Code.{u} ℓ) (B : (El A).S → Code.{u} ℓ') (Q : Type u) :
    Iso (Elt Q (El (sigC A B))) (Elt Q (sum (El A) fun a => El (B a))) :=
  ofIso _ (Code.max_pos _) _ Q

theorem snd_heq {A : Cont.{u}} {B : A.S → Cont.{u}} {Q : Type u} {z z' : Elt Q (sum A B)}
    (h : z = z') : HEq (sndF z) (sndF z') := by
  subst h
  rfl

theorem sndC_eq {ℓ ℓ' : Nat} {A : Code.{u} ℓ} (B : (El A).S → Code.{u} ℓ') {Q : Type u}
    {z z' : Elt Q (sum (El A) fun a => El (B a))} (h : z = z') :
    (⟨B z.sh.1, sndF z⟩ : Σ X : Code.{u} ℓ', Elt Q (El X)) = ⟨B z'.sh.1, sndF z'⟩ := by
  subst h
  rfl

/-- **`Σ`-types.** -/
def sig : cwf.{u}.SigF where
  Sig A B := fun s => sigC (A s) fun x => B ⟨s, x⟩
  subTy_Sig _ _ _ := rfl
  pr A B a ha b hb := fun s =>
    ⟨sigC (A s) (fun x => B ⟨s, x⟩), (sigIso _ _ _).inv
      (pairF (castCode (congrFun ha s) (a s).2) (castCode (congrFun hb s) (b s).2))⟩
  tp_pr _ _ _ _ _ _ := rfl
  fst A B t ht := fun s =>
    ⟨A s, fstF ((sigIso (A s) (fun x => B ⟨s, x⟩) _).to (castCode (congrFun ht s) (t s).2))⟩
  tp_fst _ _ _ _ := rfl
  snd A B t ht := fun s =>
    ⟨B ⟨s, ((sigIso (A s) (fun x => B ⟨s, x⟩) _).to (castCode (congrFun ht s) (t s).2)).sh.1⟩,
      sndF ((sigIso (A s) (fun x => B ⟨s, x⟩) _).to (castCode (congrFun ht s) (t s).2))⟩
  tp_snd _ _ _ _ := rfl
  fst_pr A B _ ha _ _ _ := funext fun s =>
    tm_ext (congrFun ha s).symm
      ((heq_of_eq (congrArg fstF ((sigIso (A s) (fun x => B ⟨s, x⟩) _).to_inv _))).trans
        (castElt_heq (congrFun ha s) _))
  snd_pr A B a ha b hb _ := funext fun s =>
    (sndC_eq (fun x => B ⟨s, x⟩) ((sigIso (A s) (fun x => B ⟨s, x⟩) _).to_inv
      (pairF (castCode (congrFun ha s) (a s).2) (castCode (congrFun hb s) (b s).2)))).trans
      (tm_ext (congrFun hb s).symm (castElt_heq (congrFun hb s) _))
  pr_fst_snd A B _ ht := funext fun s =>
    tm_ext (congrFun ht s).symm
      ((heq_of_eq ((congrArg (sigIso (A s) (fun x => B ⟨s, x⟩) _).inv (pairF_eta _)).trans
        ((sigIso (A s) (fun x => B ⟨s, x⟩) _).inv_to _))).trans (castElt_heq (congrFun ht s) _))
  subTm_fst σ _ _ _ ht _ := funext fun d =>
    tm_ext rfl (heq_of_eq (congrArg fstF
      ((ofIso_map _ (Code.max_pos _) _ (σ d).pos _).symm.trans
        (congrArg _ (map_castElt (σ d).pos (congrFun ht (σ d).sh) _)))))
  subTm_snd σ _ B _ ht _ := funext fun d =>
    sndC_eq (fun x => B ⟨(σ d).sh, x⟩)
      ((ofIso_map _ (Code.max_pos _) _ (σ d).pos _).symm.trans
        (congrArg _ (map_castElt (σ d).pos (congrFun ht (σ d).sh) _)))

/-! ## `False`, `Bool`, `Ω` -/

/-- A proof of `False` in the context, at a shape. -/
theorem absurdAt {Γ : Cont.{u}} (e : cwf.{u}.Tm 0 Γ) (he : cwf.tp e = fun _ => prop False)
    (s : Γ.S) : False :=
  holds (castCode (congrFun he s) (e s).2).sh

/-- `False`, with its large elimination. -/
def empty : cwf.{u}.EmptyF where
  Empty _ := fun _ => prop False
  subTy_Empty _ := rfl
  absurd _ e he := fun s => (absurdAt e he s).elim
  tp_absurd _ e he := funext fun s => (absurdAt e he s).elim
  absurd_unique _ e he _ _ := funext fun s => (absurdAt e he s).elim

/-- The container of the booleans: two shapes without positions. -/
def bool : Code.{u} 1 := (⟨ULift.{u} Bool, fun _ => PEmpty⟩ : Cont.{u})

/-- A type without positions adds none to the context. -/
theorem inl_elim {Q : Type u} (g : PEmpty.{u + 1} → Q) (z : Q ⊕ PEmpty.{u + 1}) :
    (Sum.inl (Sum.elim (fun p => p) g z) : Q ⊕ PEmpty.{u + 1}) = z :=
  match z with
  | Sum.inl _ => rfl
  | Sum.inr q => q.elim

/-- `Bool`, with its large elimination by cases. -/
def boolF : cwf.{u}.BoolF where
  B _ := fun _ => bool
  subTy_B _ := rfl
  tt _ := fun _ => ⟨bool, ⟨ULift.up true, fun p => p.elim⟩⟩
  tp_tt _ := rfl
  subTm_tt _ := funext fun _ => tm_ext rfl (heq_of_eq (Elt.ext_pos (X := El bool) fun p => p.elim))
  ff _ := fun _ => ⟨bool, ⟨ULift.up false, fun p => p.elim⟩⟩
  tp_ff _ := rfl
  subTm_ff _ := funext fun _ => tm_ext rfl (heq_of_eq (Elt.ext_pos (X := El bool) fun p => p.elim))
  elim P t f ht hf := fun x =>
    match x with
    | ⟨s, ⟨true⟩⟩ => ⟨P ⟨s, ULift.up true⟩, (castCode (congrFun ht s) (t s).2).map Sum.inl⟩
    | ⟨s, ⟨false⟩⟩ => ⟨P ⟨s, ULift.up false⟩, (castCode (congrFun hf s) (f s).2).map Sum.inl⟩
  tp_elim _ _ _ _ _ := funext fun x =>
    match x with
    | ⟨_, ⟨true⟩⟩ => rfl
    | ⟨_, ⟨false⟩⟩ => rfl
  elim_tt _ _ _ ht _ := funext fun s =>
    tm_ext (congrFun ht s).symm (castElt_heq (congrFun ht s) _)
  elim_ff _ _ _ _ hf := funext fun s =>
    tm_ext (congrFun hf s).symm (castElt_heq (congrFun hf s) _)
  elim_unique _ t h ht hf := funext fun x =>
    match x with
    | ⟨s, ⟨true⟩⟩ => by
      refine tm_ext (congrFun h _) (HEq.symm ?_)
      refine (heq_of_eq (map_castElt Sum.inl (congrFun ht s) _)).trans ((castElt_heq _ _).trans ?_)
      exact heq_of_eq (Elt.ext_pos fun p => inl_elim _ ((t ⟨s, ULift.up true⟩).2.pos p))
    | ⟨s, ⟨false⟩⟩ => by
      refine tm_ext (congrFun h _) (HEq.symm ?_)
      refine (heq_of_eq (map_castElt Sum.inl (congrFun hf s) _)).trans ((castElt_heq _ _).trans ?_)
      exact heq_of_eq (Elt.ext_pos fun p => inl_elim _ ((t ⟨s, ULift.up false⟩).2.pos p))

/-- The proposition of a type of level `0`: itself. -/
def toProp : {ℓ : Nat} → {Γ : Cont.{u}} → cwf.{u}.Ty ℓ Γ → ℓ = 0 → cwf.{u}.Ty 0 Γ
  | 0, _, A, _ => A
  | n + 1, _, _, h => absurd h (Nat.succ_ne_zero n)

/-- The variable of a type of level `0`, as a proof of its proposition. -/
def toPropIn : {ℓ : Nat} → {Γ : Cont.{u}} → (A : cwf.{u}.Ty ℓ Γ) → (h : ℓ = 0) →
    { t : cwf.{u}.Tm 0 (cwf.ext Γ A) // cwf.tp t = cwf.subTy (cwf.p A) (toProp A h) }
  | 0, _, A, _ => ⟨cwf.q A, rfl⟩
  | n + 1, _, _, h => absurd h (Nat.succ_ne_zero n)

/-- A proof of the proposition of a type of level `0`, as a term of the type. -/
def toPropOut : {ℓ : Nat} → {Γ : Cont.{u}} → (A : cwf.{u}.Ty ℓ Γ) → (h : ℓ = 0) →
    { t : cwf.{u}.Tm ℓ (cwf.ext Γ (toProp A h)) // cwf.tp t = cwf.subTy (cwf.p (toProp A h)) A }
  | 0, _, A, _ => ⟨cwf.q A, rfl⟩
  | n + 1, _, _, h => absurd h (Nat.succ_ne_zero n)

/-- Two proofs of equal propositions are equal. -/
theorem omega_irrel {Q : Type u} {s t : Σ A : Code.{u} 0, Elt Q (El A)} (h : s.1 = t.1) : s = t :=
  tm_ext h ((castElt_heq h s.2).symm.trans (heq_of_eq (prop_sub _ _)))

/-- **`Ω`**: the types without computational content are those of level `0`. -/
def omega : cwf.{u}.OmegaF where
  prop_irrel s _ h := funext fun x => tm_ext (congrFun h x)
    ((castElt_heq (congrFun h x) (s x).2).symm.trans (heq_of_eq (prop_sub _ _)))
  NoContent {ℓ _} _ := ℓ = 0
  noContent_subTy _ _ h := h
  noContent_prop _ := rfl
  classify A _ h := toProp A h
  classifyIn A _ h := (toPropIn A h).1
  tp_classifyIn A _ h := (toPropIn A h).2
  classifyOut A _ h := (toPropOut A h).1
  tp_classifyOut A _ h := (toPropOut A h).2
  prop_ext _ _ f g hf hg := funext fun s =>
    congrArg ULift.up (propext
      ⟨fun x => (castCode (congrFun hf ⟨s, ⟨⟨x⟩⟩⟩) (f ⟨s, ⟨⟨x⟩⟩⟩).2).sh.down.down,
       fun x => (castCode (congrFun hg ⟨s, ⟨⟨x⟩⟩⟩) (g ⟨s, ⟨⟨x⟩⟩⟩).2).sh.down.down⟩)

/-! ## The identity type without reflection -/

/-- The shape of a term of the type `A`, at a shape of the context. -/
abbrev shAt {ℓ : Nat} {Γ : Cont.{u}} {A : cwf.{u}.Ty ℓ Γ} (a : cwf.{u}.Tm ℓ Γ) (ha : cwf.tp a = A)
    (s : Γ.S) : (El (A s)).S :=
  (castCode (congrFun ha s) (a s).2).sh

/-- The identity type from `a` to the variable: the shapes are equal. The positions of the two terms
are not compared. -/
@[reducible] def idC {ℓ : Nat} {Γ : Cont.{u}} (A : cwf.{u}.Ty ℓ Γ) (a : cwf.{u}.Tm ℓ Γ)
    (ha : cwf.tp a = A) : cwf.{u}.Ty 0 (cwf.ext Γ A) :=
  fun z => prop (shAt a ha z.1 = z.2)

/-- Every shape of the context of an endpoint and a proof is the shape of `a` with `refl`. -/
theorem idC_pt {ℓ : Nat} {Γ : Cont.{u}} (A : cwf.{u}.Ty ℓ Γ) (a : cwf.{u}.Tm ℓ Γ)
    (ha : cwf.tp a = A) (y : (cwf.ext (cwf.ext Γ A) (idC A a ha)).S) :
    (⟨⟨y.1.1, shAt a ha y.1.1⟩, ⟨⟨rfl⟩⟩⟩ : (cwf.ext (cwf.ext Γ A) (idC A a ha)).S) = y := by
  obtain ⟨⟨s, x⟩, ⟨⟨h⟩⟩⟩ := y
  have h' : shAt a ha s = x := h
  subst h'
  rfl

/-- **The identity type of the container model**: equality of shapes, without positions. The
eliminator takes its positions from the given term. -/
def intId : cwf.{u}.IntId where
  Id := idC
  subTy_Id σ _ _ ha _ := funext fun z => congrArg prop (congrArg (· = z.2)
    (congrArg Elt.sh (map_castElt (σ z.1).pos (congrFun ha (σ z.1).sh) _)))
  refl _ a ha := fun s => ⟨prop (shAt a ha s = shAt a ha s), prove rfl⟩
  tp_refl _ _ _ := rfl
  subTm_refl σ _ _ ha _ := funext fun d =>
    omega_irrel (congrArg prop (congrArg (fun x => x = x)
      (congrArg Elt.sh (map_castElt (σ d).pos (congrFun ha (σ d).sh) _))))
  J A a ha P d hd := fun y =>
    ⟨P y, (castCode ((congrFun hd y.1.1).trans (congrArg P (idC_pt A a ha y))) (d y.1.1).2).map
      fun p => Sum.inl (Sum.inl p)⟩
  tp_J _ _ _ _ _ _ := rfl
  J_refl _ _ _ _ _ hd := funext fun s =>
    tm_ext (congrFun hd s).symm (castElt_heq (congrFun hd s) _)
  subTm_J σ _ _ _ _ _ _ _ _ := funext fun y =>
    tm_ext rfl (heq_of_eq (congrArg (Elt.map fun p => Sum.inl (Sum.inl p))
      (map_castElt (σ y.1.1).pos _ _)))

/-- One shape with the positions `Q`. -/
@[reducible] def oneShape (Q : Type u) : Cont.{u} := ⟨PUnit, fun _ => Q⟩

/-- The type with one shape and one position. -/
@[reducible] def onePosTy (Γ : Cont.{u}) : cwf.{u}.Ty 1 Γ := fun _ => oneShape PUnit

/-- The term of `onePosTy` over one shape that picks the position `q`. -/
@[reducible] def pick {Q : Type u} (q : Q) : cwf.{u}.Tm 1 (oneShape Q) :=
  fun _ => ⟨oneShape PUnit, ⟨PUnit.unit, fun _ => q⟩⟩

theorem pick_ne : pick (ULift.up.{u} true) ≠ pick (ULift.up false) := fun h => by
  have e := eq_of_heq (Sigma.mk.inj (congrFun h PUnit.unit)).2
  exact Bool.noConfusion (congrArg (fun z : Elt _ (oneShape PUnit) =>
    (z.pos PUnit.unit).down) e)

/-- **Two terms with an inhabited identity type can differ**: they have the same shape and different
positions. -/
theorem intId_not_reflecting : ∃ (Γ : Cont.{u}) (A : cwf.{u}.Ty 1 Γ) (a b : cwf.{u}.Tm 1 Γ)
    (ha : cwf.tp a = A) (hb : cwf.tp b = A) (e : cwf.{u}.Tm 0 Γ),
    cwf.tp e = intId.Id₂ A a b ha hb ∧ a ≠ b :=
  ⟨oneShape (ULift.{u} Bool), onePosTy _, pick (ULift.up true), pick (ULift.up false), rfl, rfl,
    fun _ => ⟨prop (PUnit.unit.{u + 1} = PUnit.unit), prove rfl⟩,
    funext fun _ => congrArg prop (propext ⟨fun _ => rfl, fun _ => rfl⟩), pick_ne⟩

/-- **No identity type of level `0` with equality reflection**, also for typed terms only. Two terms that pick
different positions of the context become equal after a substitution that identifies the positions.
A stable identity type is then inhabited before the substitution, since substitution does not
change the shapes of a type and propositions have no positions. -/
theorem no_extId (I : cwf.{u}.ExtId) : False := by
  let Γ : Cont.{u} := oneShape (ULift.{u} Bool)
  let Δ : Cont.{u} := oneShape PUnit
  let a : cwf.{u}.Tm 1 Γ := pick (ULift.up true)
  let b : cwf.{u}.Tm 1 Γ := pick (ULift.up false)
  let σ : contCat.{u}.Hom Δ Γ := fun s => ⟨s, fun _ => PUnit.unit⟩
  have h := I.subTy_Id σ (onePosTy Γ) a b rfl rfl rfl rfl
  have r := I.tp_refl (onePosTy Δ) (pick PUnit.unit) rfl
  have x : (El (I.Id (onePosTy Γ) a b rfl rfl PUnit.unit)).S :=
    cast (congrArg (fun F : Δ.S → Code.{u} 0 => (El (F PUnit.unit)).S) (r.trans h.symm))
      (I.refl (onePosTy Δ) (pick PUnit.unit) rfl PUnit.unit).2.sh
  exact pick_ne (I.eq_of_id (onePosTy Γ) a b
    (fun _ => ⟨I.Id (onePosTy Γ) a b rfl rfl PUnit.unit, ⟨x, fun p => PEmpty.elim p⟩⟩) rfl rfl rfl)

/-! ## Quotients

The shapes of the quotient are the classes. A class has positions only when it consists of one
element that is related to nothing: a map that respects the relation uses, at related elements,
positions of the context only. No choice and no case distinction is needed. -/

section Quot

variable {X T : Cont.{u}} {r : X.S → X.S → Prop} {G G' Q Q' : Type u}

/-- `a` is related to nothing. -/
def Isolated (r : X.S → X.S → Prop) (a : X.S) : Prop := ∀ b, ¬ r a b ∧ ¬ r b a

/-- The class of an isolated element has one element. -/
theorem Isolated.eq {a b : X.S} (h : Isolated r a) (e : Quot.mk r b = Quot.mk r a) : b = a := by
  let f : Quot r → Prop := Quot.lift (fun b => b = a) fun b c hbc =>
    propext ⟨fun e => ((h c).1 (e ▸ hbc)).elim, fun e => ((h b).2 (e ▸ hbc)).elim⟩
  have h' : f (Quot.mk r b) = f (Quot.mk r a) := congrArg f e
  exact h'.symm.mp rfl

/-- **The quotient of a container.** A position of a class is a family of positions of its elements;
there is none when two elements of the class are related. -/
def quotCont (X : Cont.{u}) (r : X.S → X.S → Prop) : Cont.{u} where
  S := Quot r
  P c := { _p : ∀ a, Quot.mk r a = c → X.P a // ∀ a b, r a b → Quot.mk r a = c → False }

/-- The quotient map, at an element. -/
def mkF (r : X.S → X.S → Prop) (a : X.S) (k : X.P a → Q) : Elt Q (quotCont X r) :=
  ⟨Quot.mk r a, fun p => k (p.1 a rfl)⟩

/-- A position of an isolated element, as a position of its class. -/
def classPos (a : X.S) (h : Isolated r a) (p : X.P a) : (quotCont X r).P (Quot.mk r a) :=
  ⟨fun _ e => cast (congrArg X.P (h.eq e).symm) p,
    fun _ c hbc e => ((h c).1 ((h.eq e) ▸ hbc)).elim⟩

/-- A position over an element, as one over its class. -/
def toClass (a : X.S) : (z : G ⊕ X.P a) → (∀ p, z = Sum.inr p → Isolated r a) →
    G ⊕ (quotCont X r).P (Quot.mk r a)
  | Sum.inl g, _ => Sum.inl g
  | Sum.inr p, h => Sum.inr (classPos a (h p rfl) p)

/-- A family of elements of `T` that uses positions of `X` at isolated elements only, and takes equal
values at related elements. -/
structure Resp (r : X.S → X.S → Prop) (F : ∀ a : X.S, Elt (G ⊕ X.P a) T) : Prop where
  iso : ∀ a t p, (F a).pos t = Sum.inr p → Isolated r a
  rel : ∀ a b, r a b → ∃ w : Elt G T, F a = w.map Sum.inl ∧ F b = w.map Sum.inl

/-- The position of the context, where there is no other. -/
def getL {R : Type u} : (z : G ⊕ R) → (∀ p, z ≠ Sum.inr p) → G
  | Sum.inl g, _ => g
  | Sum.inr p, h => (h p rfl).elim

theorem inl_getL {R : Type u} (z : G ⊕ R) (h : ∀ p, z ≠ Sum.inr p) : Sum.inl (getL z h) = z :=
  match z, h with
  | Sum.inl _, _ => rfl
  | Sum.inr p, h => (h p rfl).elim

/-- The positions over the first element, among the positions over a pair of related elements. -/
@[reducible] def inFst {R R' : Type u} (z : G ⊕ R) : ((G ⊕ R) ⊕ R') ⊕ PEmpty.{u + 1} :=
  Sum.inl (Sum.inl z)

/-- The positions over the second element, among the positions over a pair of related elements. -/
@[reducible] def inSnd {R R' : Type u} (z : G ⊕ R') : ((G ⊕ R) ⊕ R') ⊕ PEmpty.{u + 1} :=
  Sum.inl (Sum.elim (fun g => Sum.inl (Sum.inl g)) Sum.inr z)

theorem inSnd_injective {R R' : Type u} (z z' : G ⊕ R')
    (h : (inSnd z : ((G ⊕ R) ⊕ R') ⊕ PEmpty.{u + 1}) = inSnd z') : z = z' := by
  cases z with
  | inl g => cases z' with
    | inl g' => cases h; rfl
    | inr _ => cases h
  | inr _ => cases z' with
    | inl _ => cases h
    | inr _ => cases h; rfl

theorem inFst_ne {R R' : Type u} (p : R) (z : G ⊕ R') :
    (inFst (Sum.inr p : G ⊕ R) : ((G ⊕ R) ⊕ R') ⊕ PEmpty.{u + 1}) ≠ inSnd z := by
  cases z with
  | inl _ => intro h; cases h
  | inr _ => intro h; cases h

theorem inSnd_ne {R R' : Type u} (p : R') (z : G ⊕ R) :
    (inSnd (Sum.inr p : G ⊕ R') : ((G ⊕ R) ⊕ R') ⊕ PEmpty.{u + 1}) ≠ inFst z :=
  fun h => by cases h

/-- **A family that respects the relation satisfies `Resp`**: it is enough that its values at two
related elements are equal over the context of the two elements and the proof. -/
theorem Resp.of {F : ∀ a : X.S, Elt (G ⊕ X.P a) T}
    (h : ∀ a b, r a b → (F a).map (inFst (R' := X.P b)) = (F b).map (inSnd (R := X.P a))) :
    Resp r F := by
  have hl : ∀ a b, r a b → ∀ t p, (F a).pos t ≠ Sum.inr p := fun a b hab t p e => by
    obtain ⟨q, hq⟩ := Elt.pos_of_eq (h a b hab) t
    refine inFst_ne p _ (Eq.trans ?_ hq)
    exact congrArg inFst e.symm
  have hr : ∀ a b, r a b → ∀ t p, (F b).pos t ≠ Sum.inr p := fun a b hab t p e => by
    obtain ⟨q, hq⟩ := Elt.pos_of_eq (h a b hab).symm t
    refine inSnd_ne p _ (Eq.trans ?_ hq)
    exact congrArg inSnd e.symm
  refine ⟨fun a t p e b => ⟨fun hab => hl a b hab t p e, fun hba => hr b a hba t p e⟩, ?_⟩
  intro a b hab
  have ea : F a = Elt.map Sum.inl ⟨(F a).sh, fun t => getL ((F a).pos t) (hl a b hab t)⟩ :=
    Elt.ext_pos fun t => (inl_getL _ _).symm
  refine ⟨_, ea, Elt.map_injective inSnd_injective ((h a b hab).symm.trans ?_)⟩
  exact congrArg (Elt.map inFst) ea

/-- The value at a class, with positions over the class. -/
def atClass (F : ∀ a : X.S, Elt (G ⊕ X.P a) T) (hF : Resp r F) (a : X.S) :
    Elt (G ⊕ (quotCont X r).P (Quot.mk r a)) T :=
  ⟨(F a).sh, fun t => toClass a ((F a).pos t) fun p => hF.iso a t p⟩

theorem toClass_inl (a : X.S) {z : G ⊕ X.P a} {g : G} (e : z = Sum.inl g)
    (h : ∀ p, z = Sum.inr p → Isolated r a) : toClass a z h = Sum.inl g := by
  subst e
  rfl

theorem atClass_inl {F : ∀ a : X.S, Elt (G ⊕ X.P a) T} (hF : Resp r F) {a : X.S} {w : Elt G T}
    (e : F a = w.map Sum.inl) : atClass F hF a = w.map Sum.inl := by
  have key : ∀ (y : Elt (G ⊕ X.P a) T) (hy : ∀ t p, y.pos t = Sum.inr p → Isolated r a),
      y = w.map Sum.inl → (⟨y.sh, fun t => toClass a (y.pos t) (hy t)⟩ :
        Elt (G ⊕ (quotCont X r).P (Quot.mk r a)) T) = w.map Sum.inl := by
    intro y hy e
    subst e
    rfl
  exact key (F a) (hF.iso a) e

theorem congr_heq_class {c c' : Quot r} (e : c = c') (w : Elt G T) :
    HEq (w.map Sum.inl : Elt (G ⊕ (quotCont X r).P c) T)
      (w.map Sum.inl : Elt (G ⊕ (quotCont X r).P c') T) := by
  subst e
  rfl

/-- The value on the quotient. -/
def onQuot (F : ∀ a : X.S, Elt (G ⊕ X.P a) T) (hF : Resp r F) (c : Quot r) :
    Elt (G ⊕ (quotCont X r).P c) T :=
  Quot.hrecOn (motive := fun c => Elt (G ⊕ (quotCont X r).P c) T) c (atClass F hF)
    fun a b hab => by
      obtain ⟨w, ha, hb⟩ := hF.rel a b hab
      rw [atClass_inl hF ha, atClass_inl hF hb]
      exact congr_heq_class (Quot.sound hab) w

/-- **The lift**, at an element of the quotient with positions in `Q`. -/
def liftF (F : ∀ a : X.S, Elt (G ⊕ X.P a) T) (hF : Resp r F) (i : G → Q)
    (z : Elt Q (quotCont X r)) : Elt Q T :=
  (onQuot F hF z.sh).map (Sum.elim i z.pos)

theorem liftF_map (F : ∀ a : X.S, Elt (G ⊕ X.P a) T) (hF : Resp r F) (i : G → Q) (k : Q → Q')
    (z : Elt Q (quotCont X r)) :
    (liftF F hF i z).map k = liftF F hF (fun g => k (i g)) (z.map k) :=
  Elt.ext_pos fun t => by
    show k (Sum.elim i z.pos _) = Sum.elim (fun g => k (i g)) (fun p => k (z.pos p)) _
    cases (onQuot F hF z.sh).pos t with
    | inl _ => rfl
    | inr _ => rfl

theorem elim_toClass (a : X.S) (i : G → Q) (k : X.P a → Q) (z : G ⊕ X.P a)
    (h : ∀ p, z = Sum.inr p → Isolated r a) :
    Sum.elim i (fun p : (quotCont X r).P (Quot.mk r a) => k (p.1 a rfl)) (toClass a z h) =
      Sum.elim i k z :=
  match z, h with
  | Sum.inl _, _ => rfl
  | Sum.inr _, _ => rfl

/-- `ι`. -/
theorem liftF_mkF (F : ∀ a : X.S, Elt (G ⊕ X.P a) T) (hF : Resp r F) (i : G → Q) (a : X.S)
    (k : X.P a → Q) : liftF F hF i (mkF r a k) = (F a).map (Sum.elim i k) :=
  Elt.ext_pos fun t => elim_toClass a i k ((F a).pos t) _

theorem elim_wkP {R : Type u} (k : G → G') (i : G' → Q) (j : R → Q) (z : G ⊕ R) :
    Sum.elim i j (wkP k R z) = Sum.elim (fun g => i (k g)) j z :=
  match z with
  | Sum.inl _ => rfl
  | Sum.inr _ => rfl

theorem toClass_wkP (k : G → G') (a : X.S) (z : G ⊕ X.P a)
    (h : ∀ p, z = Sum.inr p → Isolated r a) (h' : ∀ p, wkP k _ z = Sum.inr p → Isolated r a) :
    toClass a (wkP k _ z) h' = wkP k _ (toClass a z h) :=
  match z, h, h' with
  | Sum.inl _, _, _ => rfl
  | Sum.inr _, _, _ => rfl

/-- The lift is natural in the positions of the context. -/
theorem liftF_nat (F : ∀ a : X.S, Elt (G ⊕ X.P a) T) (hF : Resp r F) (k : G → G')
    (hF' : Resp r fun a => (F a).map (wkP k (X.P a))) (i : G' → Q) (z : Elt Q (quotCont X r)) :
    liftF (fun a => (F a).map (wkP k (X.P a))) hF' i z = liftF F hF (fun g => i (k g)) z := by
  obtain ⟨c, p⟩ := z
  induction c using Quot.ind with
  | mk a =>
    exact Elt.ext_pos fun t => by
      show Sum.elim i p (toClass a (wkP k _ ((F a).pos t)) _) =
        Sum.elim (fun g => i (k g)) p (toClass a ((F a).pos t) _)
      rw [toClass_wkP k a _ (fun p => hF.iso a t p), elim_wkP]

theorem liftF_congr {F F' : ∀ a : X.S, Elt (G ⊕ X.P a) T} (e : F = F') (hF : Resp r F)
    (hF' : Resp r F') (i : G → Q) (z : Elt Q (quotCont X r)) :
    liftF F hF i z = liftF F' hF' i z := by
  subst e
  rfl

theorem mkF_sound {a b : X.S} (h : r a b) (k : X.P a → Q) (k' : X.P b → Q) :
    mkF r a k = mkF r b k' :=
  Elt.ext_empty (Quot.sound h) fun p => p.2 a b h rfl

/-- Every shape of the code of a quotient is a class. -/
theorem exists_mk : (ℓ : Nat) → (h : 0 < ℓ) → (X : Cont.{u}) → (r : X.S → X.S → Prop) →
    {Q : X.S → Type u} → (k : ∀ a, X.P a → Q a) → (c : (El (ofCont ℓ h (quotCont X r))).S) →
    ∃ a, ((ofIso ℓ h (quotCont X r) (Q a)).inv (mkF r a (k a))).sh = c
  | 0, h, _, _, _, _, _ => absurd h (Nat.lt_irrefl 0)
  | _ + 1, _, _, _, _, _, c => Quot.ind (β := fun c => ∃ a, Quot.mk _ a = c) (fun a => ⟨a, rfl⟩) c

theorem elim_inl_inr {R : Type u} (z : G ⊕ R) : Sum.elim Sum.inl Sum.inr z = z :=
  match z with
  | Sum.inl _ => rfl
  | Sum.inr _ => rfl

end Quot

/-- The relation at a shape of the context. -/
@[reducible] def relAt {ℓ : Nat} {Γ : Cont.{u}} (A : cwf.{u}.Ty ℓ Γ) (R : cwf.{u}.Ty 0 (cwf.ext2 Γ A))
    (s : Γ.S) (a b : (El (A s)).S) : Prop :=
  Nonempty (El (R ⟨⟨s, a⟩, b⟩)).S

/-- The quotient, as a type. -/
@[reducible] def quotTy {ℓ : Nat} {Γ : Cont.{u}} (A : cwf.{u}.Ty ℓ Γ)
    (R : cwf.{u}.Ty 0 (cwf.ext2 Γ A)) : cwf.{u}.Ty (max 1 ℓ) Γ :=
  fun s => ofCont _ (Code.max_pos ℓ) (quotCont (El (A s)) (relAt A R s))

/-- The elements of the quotient at a shape. -/
abbrev quotIso {ℓ : Nat} {Γ : Cont.{u}} (A : cwf.{u}.Ty ℓ Γ) (R : cwf.{u}.Ty 0 (cwf.ext2 Γ A))
    (s : Γ.S) (Q : Type u) :
    Iso (Elt Q (El (quotTy A R s))) (Elt Q (quotCont (El (A s)) (relAt A R s))) :=
  ofIso _ (Code.max_pos ℓ) _ Q

/-- The quotient map. -/
@[reducible] def quotMk {ℓ : Nat} {Γ : Cont.{u}} (A : cwf.{u}.Ty ℓ Γ)
    (R : cwf.{u}.Ty 0 (cwf.ext2 Γ A)) : contCat.Hom (cwf.ext Γ A) (cwf.ext Γ (quotTy A R)) :=
  fun x => pairF ⟨x.1, Sum.inl⟩ ((quotIso A R x.1 _).inv (mkF (relAt A R x.1) x.2 Sum.inr))

theorem inv_mkF_sound {ℓ : Nat} {Γ : Cont.{u}} (A : cwf.{u}.Ty ℓ Γ)
    (R : cwf.{u}.Ty 0 (cwf.ext2 Γ A)) (s : Γ.S) {a b : (El (A s)).S} (h : relAt A R s a b)
    {Q₁ Q₂ Q : Type u} (j₁ : (El (A s)).P a → Q₁) (j₂ : (El (A s)).P b → Q₂) (k₁ : Q₁ → Q)
    (k₂ : Q₂ → Q) : ((quotIso A R s Q₁).inv (mkF (relAt A R s) a j₁)).map k₁ =
      ((quotIso A R s Q₂).inv (mkF (relAt A R s) b j₂)).map k₂ :=
  (ofIso_inv_map _ (Code.max_pos ℓ) _ k₁ _).trans
    ((congrArg (quotIso A R s Q).inv (mkF_sound h (fun p => k₁ (j₁ p)) fun p => k₂ (j₂ p))).trans
      (ofIso_inv_map _ (Code.max_pos ℓ) (quotCont (El (A s)) (relAt A R s)) k₂
        (mkF (relAt A R s) b j₂)).symm)

section Lift

variable {ℓ k : Nat} {Γ : Cont.{u}} (A : cwf.{u}.Ty ℓ Γ) (R : cwf.{u}.Ty 0 (cwf.ext2 Γ A))
  (X : cwf.{u}.Ty k Γ) (f : cwf.{u}.Tm k (cwf.ext Γ A)) (hf : cwf.tp f = cwf.subTy (cwf.p A) X)

/-- The term to be lifted, at a shape of the context. -/
@[reducible] def liftFam (s : Γ.S) (a : (El (A s)).S) :
    Elt (Γ.P s ⊕ (El (A s)).P a) (El (X s)) :=
  castCode (congrFun hf ⟨s, a⟩) (f ⟨s, a⟩).2

theorem liftFam_resp
    (hr : cwf.subTm (contCat.comp (cwf.p R) (cwf.proj1 A)) f =
      cwf.subTm (contCat.comp (cwf.p R) (cwf.proj2 A)) f) (s : Γ.S) :
    Resp (relAt A R s) (liftFam A X f hf s) :=
  Resp.of fun a b ⟨e⟩ => by
    have h := castElt_congr (E := @El.{u}) (congrFun hr ⟨⟨⟨s, a⟩, b⟩, e⟩)
      (congrFun hf ⟨s, a⟩) (congrFun hf ⟨s, b⟩)
    exact (map_castElt _ _ _).trans (h.trans (map_castElt _ _ _).symm)

end Lift

/-- **Quotients of the container model.** -/
def quot : cwf.{u}.QuotF where
  Quot := quotTy
  subTy_Quot _ _ _ := rfl
  mkHom := quotMk
  mkHom_p _ _ := rfl
  sound A R := funext fun z => by
    let k₁ := (contCat.comp (cwf.p R) (cwf.proj1 A) z).pos
    let k₂ := (contCat.comp (cwf.p R) (cwf.proj2 A) z).pos
    have e₁ := map_pairF (Y := fun s => El (quotTy A R s)) k₁ ⟨z.1.1.1, Sum.inl⟩
      ((quotIso A R z.1.1.1 _).inv (mkF (relAt A R z.1.1.1) z.1.1.2 Sum.inr))
    have e₂ := map_pairF (Y := fun s => El (quotTy A R s)) k₂ ⟨z.1.1.1, Sum.inl⟩
      ((quotIso A R z.1.1.1 _).inv (mkF (relAt A R z.1.1.1) z.1.2 Sum.inr))
    have e := inv_mkF_sound A R z.1.1.1 ⟨z.2⟩ Sum.inr Sum.inr k₁ k₂
    exact e₁.trans ((pairF_congr rfl (heq_of_eq e)).trans e₂.symm)
  lift A R X f hf hr := fun y =>
    ⟨X y.1, liftF (liftFam A X f hf y.1) (liftFam_resp A R X f hf hr y.1) Sum.inl
      ((quotIso A R y.1 _).to ⟨y.2, Sum.inr⟩)⟩
  tp_lift _ _ _ _ _ _ := rfl
  lift_mk A R X f hf hr := funext fun x => by
    refine tm_ext (congrFun hf x).symm (HEq.trans (heq_of_eq ?_) (castElt_heq (congrFun hf x) _))
    refine (liftF_map _ _ _ _ _).trans ?_
    have e := (ofIso_map _ (Code.max_pos _) _ (quotMk A R x).pos
        (⟨(quotMk A R x).sh.2, Sum.inr⟩ : Elt _ (El (quotTy A R x.1)))).symm.trans
      ((quotIso A R x.1 _).to_inv (mkF (relAt A R x.1) x.2 Sum.inr))
    refine (congrArg (liftF (liftFam A X f hf x.1) (liftFam_resp A R X f hf hr x.1) Sum.inl) e).trans ?_
    refine (liftF_mkF _ _ _ _ _).trans ?_
    exact Elt.ext_pos fun t => elim_inl_inr _
  ind A R P h hh := fun y =>
    ⟨P y, ⟨⟨⟨by
      obtain ⟨a, ha⟩ := exists_mk _ (Code.max_pos _) (El (A y.1)) (relAt A R y.1)
        (fun a => (Sum.inr : _ → _ ⊕ (El (A y.1)).P a)) y.2
      have hp := (castCode (congrFun hh ⟨y.1, a⟩) (h ⟨y.1, a⟩).2).sh.down.down
      have e : (quotMk A R ⟨y.1, a⟩).sh = y := congrArg (Sigma.mk y.1) ha
      exact e ▸ hp⟩⟩, fun p => PEmpty.elim p⟩⟩
  tp_ind _ _ _ _ _ := rfl
  mkHom_wk σ A R := funext fun x =>
    sum_ext rfl (tm_ext rfl (heq_of_eq
      (ofIso_inv_map _ (Code.max_pos _) _ (wkP (σ x.1).pos _) (mkF _ x.2 Sum.inr)).symm))
  subTm_lift σ A R X f hf hr hf' hr' := funext fun y => by
    refine tm_ext rfl (heq_of_eq ?_)
    refine (liftF_map _ _ _ _ _).trans ?_
    have e := (ofIso_map _ (Code.max_pos _) _ (wkP (σ y.1).pos _)
        (⟨y.2, Sum.inr⟩ : Elt _ (El (quotTy A R (σ y.1).sh)))).symm
    have hk : (contCat.comp (cwf.reext (rfl : cwf.subTy σ (quotTy A R) = cwf.subTy σ (quotTy A R)))
        (cwf.wk σ (quotTy A R)) y).pos = wkP (σ y.1).pos _ := funext fun p =>
      match p with
      | Sum.inl _ => rfl
      | Sum.inr _ => rfl
    refine (congrArg (fun k : _ → _ => liftF (liftFam A X f hf (σ y.1).sh)
      (liftFam_resp A R X f hf hr (σ y.1).sh) (fun g => k (Sum.inl g)) (Elt.map k _)) hk).trans ?_
    refine (congrArg (liftF (liftFam A X f hf (σ y.1).sh)
      (liftFam_resp A R X f hf hr (σ y.1).sh) fun g => Sum.inl ((σ y.1).pos g)) e).trans ?_
    have h := fun a => map_castElt (E := @El.{u}) (wkP (σ y.1).pos ((El (A (σ y.1).sh)).P a))
      (congrFun hf ⟨(σ y.1).sh, a⟩) (f ⟨(σ y.1).sh, a⟩).2
    have hF := liftFam_resp _ _ _ _ hf' hr' y.1
    have eF : (fun a => (liftFam A X f hf (σ y.1).sh a).map (wkP (σ y.1).pos _)) =
        liftFam (cwf.subTy σ A) (cwf.subTy σ X) (cwf.subTm (cwf.wk σ A) f) hf' y.1 := funext h
    refine (liftF_nat _ _ (σ y.1).pos (eF ▸ hF) _ _).symm.trans ?_
    exact liftF_congr eF _ hF _ _

end ContF

end Cwf
