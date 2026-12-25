/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.KripkeCore
import Sheaf.PresheafUniverse
import Sheaf.PresheafProposition

/-!
# The Kripke core of the presheaf model

For a preorder `K`, the presheaves of setoids over `K` form a setoid model at every stage:

* the codes of level `0` at a stage `p` are the sieves on `p`;
* the codes of a positive level at `p` are the presheaves of codes over the stages below `p` (`Sheaf.CodePresheaf`);
* `up` sends a code of any level to a presheaf of codes; the elements, the relations, the equality of codes, the cast
  and the restriction of a code are those of its presheaf of codes.

`presheafCore K` is the resulting `KripkeCore`. All positive levels have the same codes: the model has the proposition
level and one level of types.
-/

set_option autoImplicit false

universe u

namespace SheafModel

open Sheaf Sheaf.Code
open Sheaf.Setoid (CodedSetoid CodedSetoid.carrier CodedSetoid.code)

variable {K : BasePreorder.{u + 1}}

namespace PresheafModel

/-! ## The code of a proposition -/

/-- The code of a proposition: the identity type of the proposition and `True` in the type of propositions. Its
carrier is `PUnit`, and it has an element exactly when the proposition holds. -/
def propCode (P : Prop) : CodedSetoid.{u} :=
  ⟨PUnit, Code.id Code.prop ⟨P⟩ ⟨True⟩, ⟨trivial, Iff.rfl, Iff.rfl⟩⟩

theorem propCode_rel {P Q : Prop} (x y : PUnit) : CodeRel (propCode.{u} P) (propCode.{u} Q) x y ↔ P :=
  ⟨fun h => h.mpr trivial, fun h => ⟨fun _ => trivial, fun _ => h⟩⟩

theorem propCode_eq {P Q : Prop} : CodeEq (propCode.{u} P) (propCode.{u} Q) ↔ (P ↔ Q) :=
  ⟨fun h => h.2.1, fun h => ⟨trivial, h, Iff.rfl⟩⟩

/-- The presheaf of codes of a sieve. -/
def sieveCode {p : K.P} (S : Sieve K p) : CodePresheaf K p where
  c := fun q h => propCode (S.1 q h)
  ρ := fun _ _ _ _ x => x
  ρ_rel := fun q s h h' {_ _} r => (propCode_rel _ _).mpr (S.2 q s h h' ((propCode_rel _ _).mp r))
  ρ_refl := fun _ _ {_} r => r
  ρ_trans := fun q _ t h h' h'' {_} r =>
    (propCode_rel _ _).mpr (S.2 q t h (K.trans h'' h') ((propCode_rel _ _).mp r))

theorem sieveCode_rel {p q : K.P} (h : K.le q p) (S : Sieve K p) (T : Sieve K q) :
    CodePresheaf.Rel h (sieveCode S) (sieveCode T) ↔ ∀ s (h' : K.le s q), S.1 s (K.trans h' h) ↔ T.1 s h' :=
  ⟨fun H s h' => propCode_eq.mp (H.1 s h'),
    fun H => ⟨fun s h' => propCode_eq.mpr (H s h'), fun s t h' h'' _ _ r =>
      (propCode_rel _ _).mpr (S.2 s t (K.trans h' h) h'' ((propCode_rel _ _).mp r))⟩⟩

/-! ## The setoid of a presheaf of codes at its stage -/

/-- The elements of a presheaf of codes at its own stage. -/
abbrev El₁ {p : K.P} (F : CodePresheaf K p) : Type (u + 1) :=
  ULift.{u + 1} {x : (F.c p (K.refl p)).carrier // CodeRel (F.c p (K.refl p)) (F.c p (K.refl p)) x x}

/-- The relation of the elements. -/
abbrev Eqv₁ {p : K.P} (F : CodePresheaf K p) (x y : El₁ F) : Prop :=
  CodeRel (F.c p (K.refl p)) (F.c p (K.refl p)) x.down.1 y.down.1

/-- The cast along an equality of presheaves of codes. -/
noncomputable def cast₁ {p : K.P} {F G : CodePresheaf K p} (e : CodePresheaf.Rel (K.refl p) F G) (x : El₁ F) :
    El₁ G :=
  ⟨⟨coe _ _ (e.1 p (K.refl p)) x.down.1, rel_right (e.1 p (K.refl p)) (coe_rel _ _ (e.1 p (K.refl p)) x.down.2)⟩⟩

/-- An element is related to its cast. -/
theorem cast₁_rel {p : K.P} {F G : CodePresheaf K p} (e : CodePresheaf.Rel (K.refl p) F G) (x : El₁ F) :
    CodeRel (F.c p (K.refl p)) (G.c p (K.refl p)) x.down.1 (cast₁ e x).down.1 :=
  coe_rel _ _ (e.1 p (K.refl p)) x.down.2

/-- The restriction of an element. -/
def resEl₁ {p q : K.P} (h : K.le q p) {F : CodePresheaf K p} (x : El₁ F) : El₁ (CodePresheaf.res h F) :=
  ⟨⟨F.ρ p q (K.refl p) h x.down.1, F.ρ_rel p q (K.refl p) h x.down.2⟩⟩

/-- The relation of the casts of an element along two equalities of codes: heterogeneous elements related to one
element are related. -/
theorem rel_of_cast₁ {p : K.P} {F G : CodePresheaf K p} (e : CodePresheaf.Rel (K.refl p) F G) {x : El₁ F}
    {y : El₁ G} : Eqv₁ G (cast₁ e x) y ↔ CodeRel (F.c p (K.refl p)) (G.c p (K.refl p)) x.down.1 y.down.1 :=
  ⟨fun r => rel_trans (e.1 p (K.refl p)) (G.c p (K.refl p)).2.2 (cast₁_rel e x) r,
    fun r => rel_trans (eq_symm (e.1 p (K.refl p))) (e.1 p (K.refl p))
      (rel_symm (e.1 p (K.refl p)) (cast₁_rel e x)) r⟩

/-! ## The codes of every level -/

/-- The codes at a stage: sieves at level `0`, presheaves of codes at the positive levels. -/
def PU (K : BasePreorder.{u + 1}) (p : K.P) : Nat → Type (u + 1)
  | 0 => Sieve K p
  | _ + 1 => CodePresheaf K p

/-- The presheaf of codes of a code. -/
def up {p : K.P} : {ℓ : Nat} → PU K p ℓ → CodePresheaf K p
  | 0, S => sieveCode S
  | _ + 1, F => F

/-- The restriction of a code. -/
def resPU {p q : K.P} (h : K.le q p) : {ℓ : Nat} → PU K p ℓ → PU K q ℓ
  | 0, S => Sieve.res h S
  | _ + 1, F => CodePresheaf.res h F

/-- The presheaf of codes of a restriction is the restriction of the presheaf of codes. -/
theorem up_resPU {p q : K.P} (h : K.le q p) : ∀ {ℓ : Nat} (A : PU K p ℓ), up (resPU h A) = CodePresheaf.res h (up A)
  | 0, _ => rfl
  | _ + 1, _ => rfl

/-- The restriction of an element of a code. -/
def resElPU {p q : K.P} (h : K.le q p) : {ℓ : Nat} → {A : PU K p ℓ} → El₁ (up A) → El₁ (up (resPU h A))
  | 0, _, x => resEl₁ h x
  | _ + 1, _, x => resEl₁ h x

/-- The setoid model at a stage. -/
noncomputable def stage (K : BasePreorder.{u + 1}) (p : K.P) : SetoidCore.{u + 1} where
  U := PU K p
  El := fun A => El₁ (up A)
  Eqv := fun A x y => Eqv₁ (up A) x y
  eqv_equiv := fun A =>
    ⟨fun x => x.down.2, fun r => rel_symm ((up A).c p (K.refl p)).2.2 r,
      fun r r' => rel_trans ((up A).c p (K.refl p)).2.2 ((up A).c p (K.refl p)).2.2 r r'⟩
  CodeEq := fun A B => CodePresheaf.Rel (K.refl p) (up A) (up B)
  codeEq_equiv := fun _ =>
    ⟨fun A => CodePresheaf.Rel_refl (up A), fun r => CodePresheaf.Rel_symm r,
      fun r r' => CodePresheaf.Rel_trans r r'⟩
  cast := fun e x => cast₁ e x
  cast_eqv := fun {_ A _} e {x y} r => by
    have e' := e.1 p (K.refl p)
    exact rel_trans (eq_symm e') e' (rel_symm e' (cast₁_rel e x))
      (rel_trans ((up A).c p (K.refl p)).2.2 e' r (cast₁_rel e y))
  cast_refl := fun {_ _} e x => coe_refl (e.1 p (K.refl p)) x.down.2
  cast_trans := fun {_ _ _ _} e₁ e₂ e₃ x =>
    coe_trans (e₁.1 p (K.refl p)) (e₂.1 p (K.refl p)) (e₃.1 p (K.refl p)) x.down.2

/-! ## Restriction -/

theorem res_congr₁ {p q : K.P} (h : K.le q p) {F G : CodePresheaf K p} (e : CodePresheaf.Rel (K.refl p) F G) :
    CodePresheaf.Rel (K.refl q) (CodePresheaf.res h F) (CodePresheaf.res h G) :=
  ⟨fun s h' => e.1 s (K.trans h' h), fun s t h' h'' x y r => e.2 s t (K.trans h' h) h'' x y r⟩

theorem resEl₁_rel {p q : K.P} (h : K.le q p) {F G : CodePresheaf K p} (e : CodePresheaf.Rel (K.refl p) F G)
    {x : El₁ F} {y : El₁ G} (r : CodeRel (F.c p (K.refl p)) (G.c p (K.refl p)) x.down.1 y.down.1) :
    CodeRel (F.c q h) (G.c q h) (resEl₁ h x).down.1 (resEl₁ h y).down.1 :=
  e.2 p q (K.refl p) h _ _ r

theorem resEl₁_refl {p : K.P} {F : CodePresheaf K p}
    (e : CodePresheaf.Rel (K.refl p) (CodePresheaf.res (K.refl p) F) F) (x : El₁ F) :
    Eqv₁ F (cast₁ e (resEl₁ (K.refl p) x)) x :=
  (rel_of_cast₁ e (x := resEl₁ (K.refl p) x) (y := x)).mpr (F.ρ_refl p (K.refl p) x.down.2)

theorem resEl₁_trans {p q s : K.P} (h : K.le q p) (h' : K.le s q) {F : CodePresheaf K p}
    (e : CodePresheaf.Rel (K.refl s) (CodePresheaf.res h' (CodePresheaf.res h F))
      (CodePresheaf.res (K.trans h' h) F)) (x : El₁ F) :
    Eqv₁ (CodePresheaf.res (K.trans h' h) F) (cast₁ e (resEl₁ h' (resEl₁ h x))) (resEl₁ (K.trans h' h) x) :=
  (rel_of_cast₁ e (x := resEl₁ h' (resEl₁ h x)) (y := resEl₁ (K.trans h' h) x)).mpr
    (F.ρ_trans p q s (K.refl p) h h' x.down.2)

end PresheafModel

open PresheafModel

/-- **The Kripke core of the presheaf model** over a preorder. -/
noncomputable def presheafCore (K : BasePreorder.{u + 1}) : KripkeCore.{u + 1, u + 1} K where
  S := stage K
  resU := fun {_ _} h {_} A => resPU h A
  resEl := fun {_ _} h {_ _} x => resElPU h x
  resU_congr := fun {_ _} h {ℓ} {A B} e => by
    cases ℓ <;> exact res_congr₁ h e
  resEl_hEqv := fun {_ _} h {ℓ} {A B} c {x y} r => by
    cases ℓ <;>
      exact (rel_of_cast₁ (res_congr₁ h c) (x := resEl₁ h x) (y := resEl₁ h y)).mpr
        (resEl₁_rel h c (x := x) (y := y) ((rel_of_cast₁ c (x := x) (y := y)).mp r))
  resU_refl := fun {p ℓ} A => by
    cases ℓ <;> exact CodePresheaf.Rel_refl _
  resEl_refl := fun {p ℓ A} x => by
    cases ℓ <;> exact resEl₁_refl (CodePresheaf.Rel_refl _) x
  resU_trans := fun {_ _ _} h h' {ℓ} A => by
    cases ℓ <;> exact CodePresheaf.Rel_refl _
  resEl_trans := fun {p q s} h h' {ℓ A} x => by
    cases ℓ <;> exact resEl₁_trans h h' (CodePresheaf.Rel_refl _) x
  prop_irrel := fun {p A} x y =>
    (propCode_rel (P := A.1 p (K.refl p)) (Q := A.1 p (K.refl p)) x.down.1 y.down.1).mpr
      ((propCode_rel x.down.1 x.down.1).mp x.down.2)

end SheafModel
