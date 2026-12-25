/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.PresheafFamily
import Sheaf.PresheafUniversePi

/-!
# Sums, unit, equality and the universe of propositions in the presheaf model

The Kripke core `presheafCore K` of the presheaves of setoids over a preorder `K` has

* `presheafSum`: binary sums in every positive level. The code of the sum at a stage is `Code.sum` of the codes of the
  summands; the case analysis is by cases on the underlying element.
* `presheafUnit`: the unit type in every positive level, the constant presheaf of the code `Code.unit`.
* `presheafEq`: equality, the sieve of the stages at which the restrictions of two elements are related.
* `presheafUniv`: over a lifted preorder, one universe: the code of level `1` whose elements at a stage are the sieves
  on this stage over the small preorder, related when they have the same stages.
* `presheaf_prop_ext`: two propositions that imply each other at every later stage are equal codes.
-/

set_option autoImplicit false

universe u

namespace SheafModel

open Sheaf Sheaf.Code
open Sheaf.Setoid (CodedSetoid CodedSetoid.carrier CodedSetoid.code SmallSetoid)

namespace PresheafModel

variable {K : BasePreorder.{u + 1}}

/-! ## Restriction of related presheaves of codes -/

/-- Two presheaves of codes related along an arrow have equal restrictions to every later stage. -/
theorem rel_res {p q s : K.P} (h : K.le q p) (h' : K.le s q) {F : CodePresheaf K p} {G : CodePresheaf K q}
    (e : CodePresheaf.Rel h F G) :
    CodePresheaf.Rel (K.refl s) (CodePresheaf.res (K.trans h' h) F) (CodePresheaf.res h' G) :=
  ⟨fun t h'' => e.1 t (K.trans h'' h'), fun t w h'' h''' x y r => e.2 t w (K.trans h'' h') h''' x y r⟩

/-! ## The presheaf of codes of a sum -/

/-- The map of a sum. -/
def sumMap {A B A' B' : Type u} (f : A → A') (g : B → B') : A ⊕ B → A' ⊕ B'
  | Sum.inl a => Sum.inl (f a)
  | Sum.inr b => Sum.inr (g b)

/-- The map of a sum respects the relations of sums. -/
theorem sumRel_map {A B A' B' A₂ B₂ A₂' B₂' : Type u} {r : A → A' → Prop} {s : B → B' → Prop}
    {r₂ : A₂ → A₂' → Prop} {s₂ : B₂ → B₂' → Prop} {f : A → A₂} {g : B → B₂} {f' : A' → A₂'} {g' : B' → B₂'}
    (ha : ∀ a a', r a a' → r₂ (f a) (f' a')) (hb : ∀ b b', s b b' → s₂ (g b) (g' b')) :
    ∀ (x : A ⊕ B) (y : A' ⊕ B'), sumRel r s x y → sumRel r₂ s₂ (sumMap f g x) (sumMap f' g' y)
  | Sum.inl a, Sum.inl a', t => ha a a' t
  | Sum.inl _, Sum.inr _, t => False.elim t
  | Sum.inr _, Sum.inl _, t => False.elim t
  | Sum.inr b, Sum.inr b', t => hb b b' t

/-- **The presheaf of codes of the sum** of two presheaves of codes. -/
def sumCode {p : K.P} (A B : CodePresheaf K p) : CodePresheaf K p where
  c := fun q h => ⟨(A.c q h).carrier ⊕ (B.c q h).carrier, Code.sum (A.c q h).code (B.c q h).code,
    ⟨(A.c q h).2.2, (B.c q h).2.2⟩⟩
  ρ := fun q s h h' => sumMap (A.ρ q s h h') (B.ρ q s h h')
  ρ_rel := fun q s h h' {x y} r =>
    sumRel_map (fun _ _ t => A.ρ_rel q s h h' t) (fun _ _ t => B.ρ_rel q s h h' t) x y r
  ρ_refl := fun q h {x} =>
    match x with
    | Sum.inl _ => fun r => A.ρ_refl q h r
    | Sum.inr _ => fun r => B.ρ_refl q h r
  ρ_trans := fun q s t h h' h'' {x} =>
    match x with
    | Sum.inl _ => fun r => A.ρ_trans q s t h h' h'' r
    | Sum.inr _ => fun r => B.ρ_trans q s t h h' h'' r

/-- The sums of related presheaves of codes are related. -/
theorem sumCode_rel {p q : K.P} {h : K.le q p} {A B : CodePresheaf K p} {A₁ B₁ : CodePresheaf K q}
    (a : CodePresheaf.Rel h A A₁) (b : CodePresheaf.Rel h B B₁) :
    CodePresheaf.Rel h (sumCode A B) (sumCode A₁ B₁) :=
  ⟨fun s h' => ⟨a.1 s h', b.1 s h'⟩, fun s t h' h'' x y r =>
    sumRel_map (fun _ _ t' => a.2 s t h' h'' _ _ t') (fun _ _ t' => b.2 s t h' h'' _ _ t') x y r⟩

/-- The sum of two codes of a positive level. -/
def sumPU {p : K.P} : {ℓ : Nat} → 1 ≤ ℓ → PU K p ℓ → PU K p ℓ → PU K p ℓ
  | 0, h, _, _ => absurd h (Nat.not_succ_le_zero 0)
  | _ + 1, _, A, B => sumCode A B

/-! ## The injections -/

/-- Two elements of two presheaves of codes, as codes of a positive level, are related when the presheaves are
related and the elements are. -/
theorem related_of_rel (n : Nat) {p : K.P} {F G : CodePresheaf K p} (x : El₁ F) (y : El₁ G)
    (e : CodePresheaf.Rel (K.refl p) F G)
    (r : CodeRel (F.c p (K.refl p)) (G.c p (K.refl p)) x.down.1 y.down.1) :
    Related (stage K p) (ℓ := n + 1) (A := F) (B := G) x y :=
  (related_iff (ℓ := n + 1) (A := F) (B := G) x y).mpr ⟨e, r⟩

/-- The left injection of an element. -/
def inl₁ {q : K.P} {F G : CodePresheaf K q} (y : El₁ F) : El₁ (sumCode F G) := ⟨⟨Sum.inl y.down.1, y.down.2⟩⟩

/-- The right injection of an element. -/
def inr₁ {q : K.P} {F G : CodePresheaf K q} (y : El₁ G) : El₁ (sumCode F G) := ⟨⟨Sum.inr y.down.1, y.down.2⟩⟩

/-- The left injection, at every later stage. -/
noncomputable def inlFun {p : K.P} (n : Nat) (A B : ((presheafCore K).S p).U (n + 1)) :
    KripkeFunction (presheafCore K) A (constFamily (presheafCore K) (ℓ' := n + 1) A (sumCode A B)) where
  f := fun {_} h y => inl₁ (F := CodePresheaf.res h A) (G := CodePresheaf.res h B) y
  resp := fun {_} h {y y'} r =>
    Related.hEqv (related_of_rel n (F := CodePresheaf.res h (sumCode A B)) (G := CodePresheaf.res h (sumCode A B))
      (inl₁ (F := CodePresheaf.res h A) (G := CodePresheaf.res h B) y)
      (inl₁ (F := CodePresheaf.res h A) (G := CodePresheaf.res h B) y') (CodePresheaf.Rel_refl _) r) _
  nat := fun {_ _} h h' y =>
    Related.hEqv (related_of_rel n (F := CodePresheaf.res h' (CodePresheaf.res h (sumCode A B)))
      (G := CodePresheaf.res (K.trans h' h) (sumCode A B))
      (resEl₁ h' (inl₁ (F := CodePresheaf.res h A) (G := CodePresheaf.res h B) y))
      (inl₁ (F := CodePresheaf.res (K.trans h' h) A) (G := CodePresheaf.res (K.trans h' h) B)
        (resR (presheafCore K) (ℓ := n + 1) h h' y))
      (CodePresheaf.Rel_refl _)
      (cast₁_rel (F := CodePresheaf.res h' (CodePresheaf.res h A)) (G := CodePresheaf.res (K.trans h' h) A)
        (CodePresheaf.Rel_refl _) (resEl₁ h' y))) _

/-- The right injection, at every later stage. -/
noncomputable def inrFun {p : K.P} (n : Nat) (A B : ((presheafCore K).S p).U (n + 1)) :
    KripkeFunction (presheafCore K) B (constFamily (presheafCore K) (ℓ' := n + 1) B (sumCode A B)) where
  f := fun {_} h y => inr₁ (F := CodePresheaf.res h A) (G := CodePresheaf.res h B) y
  resp := fun {_} h {y y'} r =>
    Related.hEqv (related_of_rel n (F := CodePresheaf.res h (sumCode A B)) (G := CodePresheaf.res h (sumCode A B))
      (inr₁ (F := CodePresheaf.res h A) (G := CodePresheaf.res h B) y)
      (inr₁ (F := CodePresheaf.res h A) (G := CodePresheaf.res h B) y') (CodePresheaf.Rel_refl _) r) _
  nat := fun {_ _} h h' y =>
    Related.hEqv (related_of_rel n (F := CodePresheaf.res h' (CodePresheaf.res h (sumCode A B)))
      (G := CodePresheaf.res (K.trans h' h) (sumCode A B))
      (resEl₁ h' (inr₁ (F := CodePresheaf.res h A) (G := CodePresheaf.res h B) y))
      (inr₁ (F := CodePresheaf.res (K.trans h' h) A) (G := CodePresheaf.res (K.trans h' h) B)
        (resR (presheafCore K) (ℓ := n + 1) h h' y))
      (CodePresheaf.Rel_refl _)
      (cast₁_rel (F := CodePresheaf.res h' (CodePresheaf.res h B)) (G := CodePresheaf.res (K.trans h' h) B)
        (CodePresheaf.Rel_refl _) (resEl₁ h' y))) _

/-- The left injection of a code of a positive level. -/
noncomputable def inlPU {p : K.P} {ℓ : Nat} (hℓ : 1 ≤ ℓ) (A B : PU K p ℓ) :
    KripkeFunction (presheafCore K) A (constFamily (presheafCore K) A (sumPU hℓ A B)) := by
  cases ℓ with
  | zero => exact absurd hℓ (Nat.not_succ_le_zero 0)
  | succ n => exact inlFun n A B

/-- The right injection of a code of a positive level. -/
noncomputable def inrPU {p : K.P} {ℓ : Nat} (hℓ : 1 ≤ ℓ) (A B : PU K p ℓ) :
    KripkeFunction (presheafCore K) B (constFamily (presheafCore K) B (sumPU hℓ A B)) := by
  cases ℓ with
  | zero => exact absurd hℓ (Nat.not_succ_le_zero 0)
  | succ n => exact inrFun n A B

theorem inlFun_along {p q : K.P} (h : K.le q p) (n : Nat) {A B : ((presheafCore K).S p).U (n + 1)} {A₁ B₁ : ((presheafCore K).S q).U (n + 1)}
    (a : CodePresheaf.Rel h A A₁) (b : CodePresheaf.Rel h B B₁) :
    FunctionAlong (presheafCore K) h (inlFun n A B) (inlFun n A₁ B₁) :=
  fun {_} h' _ _ r =>
    (related_iff _ _).mpr ⟨rel_res h h' (sumCode_rel a b), ((related_iff _ _).mp r).2⟩

theorem inrFun_along {p q : K.P} (h : K.le q p) (n : Nat) {A B : ((presheafCore K).S p).U (n + 1)} {A₁ B₁ : ((presheafCore K).S q).U (n + 1)}
    (a : CodePresheaf.Rel h A A₁) (b : CodePresheaf.Rel h B B₁) :
    FunctionAlong (presheafCore K) h (inrFun n A B) (inrFun n A₁ B₁) :=
  fun {_} h' _ _ r =>
    (related_iff _ _).mpr ⟨rel_res h h' (sumCode_rel a b), ((related_iff _ _).mp r).2⟩

/-! ## The case analysis -/

section SumRec

variable {p : K.P} {n ℓ' : Nat} {A B : ((presheafCore K).S p).U (n + 1)}
  (M : KripkeFamily (presheafCore K) (ℓ := n + 1) (sumCode A B) ℓ')
  (l : KripkeSection (presheafCore K) A (fun h a => M.fam h ((inlFun n A B).f h a)))
  (r : KripkeSection (presheafCore K) B (fun h b => M.fam h ((inrFun n A B).f h b)))

/-- The value of the case analysis: by cases on the underlying element. -/
def sumRecVal {q : K.P} (h : K.le q p) :
    (y : El₁ (CodePresheaf.res h (sumCode A B))) → ((presheafCore K).S q).El (M.fam h y)
  | ⟨⟨Sum.inl a, ha⟩⟩ => l.f h ⟨⟨a, ha⟩⟩
  | ⟨⟨Sum.inr b, hb⟩⟩ => r.f h ⟨⟨b, hb⟩⟩

/-- The case analysis is natural along restriction. -/
theorem sumRecVal_coh {q s : K.P} (h : K.le q p) (h' : K.le s q)
    (y : El₁ (CodePresheaf.res h (sumCode A B))) (z : El₁ (CodePresheaf.res (K.trans h' h) (sumCode A B)))
    (rr : Related ((presheafCore K).S s) (ℓ := n + 1)
      ((presheafCore K).resEl h' (ℓ := n + 1) (A := CodePresheaf.res h (sumCode A B)) y) z) :
    Related ((presheafCore K).S s) ((presheafCore K).resEl h' (sumRecVal M l r h y))
      (sumRecVal M l r (K.trans h' h) z) := by
  obtain ⟨⟨a | b, ha⟩⟩ := y <;> obtain ⟨⟨a' | b', ha'⟩⟩ := z
  · exact l.coh h h' ⟨⟨a, ha⟩⟩ ⟨⟨a', ha'⟩⟩
      ((related_iff _ _).mpr ⟨CodePresheaf.Rel_refl _, ((related_iff _ _).mp rr).2⟩)
  · exact False.elim ((related_iff _ _).mp rr).2
  · exact False.elim ((related_iff _ _).mp rr).2
  · exact r.coh h h' ⟨⟨b, ha⟩⟩ ⟨⟨b', ha'⟩⟩
      ((related_iff _ _).mpr ⟨CodePresheaf.Rel_refl _, ((related_iff _ _).mp rr).2⟩)

/-- **The case analysis of a sum**, as a Kripke function over the motive. -/
noncomputable def sumRecFun : KripkeFunction (presheafCore K) (ℓ := n + 1) (sumCode A B) M where
  f := fun {_} h y => sumRecVal M l r h y
  resp := fun {q} h {y y'} e =>
    Related.hEqv (Related.trans (Related.symm ((presheafCore K).resEl_refl_related _))
      (sumRecVal_coh M l r h (K.refl q) y y'
        (Related.trans ((presheafCore K).resEl_refl_related (ℓ := n + 1) y) (Related.of_eqv e)))) _
  nat := fun {_ _} h h' y =>
    Related.hEqv (sumRecVal_coh M l r h h' y (resR (presheafCore K) (ℓ := n + 1) h h' y) (Related.cast _ _)) _

end SumRec

theorem sumRecFun_along {p q : K.P} (h : K.le q p) {n ℓ' : Nat} {A B : ((presheafCore K).S p).U (n + 1)} {A₁ B₁ : ((presheafCore K).S q).U (n + 1)}
    {M : KripkeFamily (presheafCore K) (ℓ := n + 1) (sumCode A B) ℓ'}
    {M₁ : KripkeFamily (presheafCore K) (ℓ := n + 1) (sumCode A₁ B₁) ℓ'}
    {l : KripkeSection (presheafCore K) A (fun h a => M.fam h ((inlFun n A B).f h a))}
    {r : KripkeSection (presheafCore K) B (fun h b => M.fam h ((inrFun n A B).f h b))}
    {l₁ : KripkeSection (presheafCore K) A₁ (fun h a => M₁.fam h ((inlFun n A₁ B₁).f h a))}
    {r₁ : KripkeSection (presheafCore K) B₁ (fun h b => M₁.fam h ((inrFun n A₁ B₁).f h b))}
    (a : CodePresheaf.Rel h A A₁) (b : CodePresheaf.Rel h B B₁)
    (Hl : SectionAlong (presheafCore K) h l l₁) (Hr : SectionAlong (presheafCore K) h r r₁) :
    FunctionAlong (presheafCore K) h (sumRecFun M l r) (sumRecFun M₁ l₁ r₁) := by
  intro s h' y y₁ rr
  obtain ⟨⟨x | x, hx⟩⟩ := y <;> obtain ⟨⟨x₁ | x₁, hx₁⟩⟩ := y₁
  · exact Hl h' ⟨⟨x, hx⟩⟩ ⟨⟨x₁, hx₁⟩⟩
      ((related_iff _ _).mpr ⟨rel_res h h' a, ((related_iff _ _).mp rr).2⟩)
  · exact False.elim ((related_iff _ _).mp rr).2
  · exact False.elim ((related_iff _ _).mp rr).2
  · exact Hr h' ⟨⟨x, hx⟩⟩ ⟨⟨x₁, hx₁⟩⟩
      ((related_iff _ _).mpr ⟨rel_res h h' b, ((related_iff _ _).mp rr).2⟩)

/-- The case analysis of a sum of codes of a positive level. -/
noncomputable def sumRecPU {p : K.P} {ℓ ℓ' : Nat} (hℓ : 1 ≤ ℓ) {A B : PU K p ℓ}
    (M : KripkeFamily (presheafCore K) (sumPU hℓ A B) ℓ')
    (l : KripkeSection (presheafCore K) A (fun h a => M.fam h ((inlPU hℓ A B).f h a)))
    (r : KripkeSection (presheafCore K) B (fun h b => M.fam h ((inrPU hℓ A B).f h b))) :
    KripkeFunction (presheafCore K) (sumPU hℓ A B) M := by
  cases ℓ with
  | zero => exact absurd hℓ (Nat.not_succ_le_zero 0)
  | succ n => exact sumRecFun M l r

/-! ## The unit code -/

/-- The constant presheaf of the code of the unit type. -/
def unitCode (p : K.P) : CodePresheaf K p where
  c := fun _ _ => ⟨PUnit, Code.unit, trivial⟩
  ρ := fun _ _ _ _ x => x
  ρ_rel := fun _ _ _ _ {_ _} _ => trivial
  ρ_refl := fun _ _ {_} _ => trivial
  ρ_trans := fun _ _ _ _ _ _ {_} _ => trivial

/-- The unit code of a positive level. -/
def unitPU (p : K.P) : {ℓ : Nat} → 1 ≤ ℓ → PU K p ℓ
  | 0, h => absurd h (Nat.not_succ_le_zero 0)
  | _ + 1, _ => unitCode p

/-- The element of the unit code. -/
def starPU (p : K.P) {ℓ : Nat} (hℓ : 1 ≤ ℓ) : El₁ (up (unitPU p hℓ)) := by
  cases ℓ with
  | zero => exact absurd hℓ (Nat.not_succ_le_zero 0)
  | succ n => exact ⟨⟨PUnit.unit, trivial⟩⟩

/-! ## The sieve of an equality -/

/-- **The sieve of the equality of two elements**: the stages at which their restrictions are related. -/
def eqSieve {p : K.P} (F : CodePresheaf K p) (x y : El₁ F) : Sieve K p :=
  ⟨fun q h => CodeRel (F.c q h) (F.c q h) (F.ρ p q (K.refl p) h x.down.1) (F.ρ p q (K.refl p) h y.down.1),
    fun q s h h' r =>
      have e := (F.c s (K.trans h' h)).2.2
      rel_trans e e (rel_symm e (F.ρ_trans p q s (K.refl p) h h' x.down.2))
        (rel_trans e e (F.ρ_rel q s h h' r) (F.ρ_trans p q s (K.refl p) h h' y.down.2))⟩

/-- The sieve of an equality holds at the stage itself exactly when the elements are related. -/
theorem eqSieve_iff {p : K.P} (F : CodePresheaf K p) (x y : El₁ F) :
    (eqSieve F x y).1 p (K.refl p) ↔ Eqv₁ F x y :=
  have e := (F.c p (K.refl p)).2.2
  ⟨fun t => rel_trans e e (rel_symm e (F.ρ_refl p (K.refl p) x.down.2))
      (rel_trans e e t (F.ρ_refl p (K.refl p) y.down.2)),
    fun t => rel_trans e e (F.ρ_refl p (K.refl p) x.down.2)
      (rel_trans e e t (rel_symm e (F.ρ_refl p (K.refl p) y.down.2)))⟩

/-- The sieves of the equalities of related elements agree. -/
theorem eqSieve_along {p q : K.P} (h : K.le q p) {F : CodePresheaf K p} {G : CodePresheaf K q}
    (E : CodePresheaf.Rel h F G) {x y : El₁ F} {x₁ y₁ : El₁ G}
    (rx : CodeRel (F.c q h) (G.c q (K.refl q)) (F.ρ p q (K.refl p) h x.down.1) x₁.down.1)
    (ry : CodeRel (F.c q h) (G.c q (K.refl q)) (F.ρ p q (K.refl p) h y.down.1) y₁.down.1) :
    ∀ s (h' : K.le s q), (eqSieve F x y).1 s (K.trans h' h) ↔ (eqSieve G x₁ y₁).1 s h' := by
  intro s h'
  have e : CodeEq (F.c s (K.trans h' h)) (G.c s h') := E.1 s h'
  have eF := (F.c s (K.trans h' h)).2.2
  have eG := (G.c s h').2.2
  have hx : CodeRel (F.c s (K.trans h' h)) (G.c s h') (F.ρ p s (K.refl p) (K.trans h' h) x.down.1)
      (G.ρ q s (K.refl q) h' x₁.down.1) :=
    rel_trans eF e (rel_symm eF (F.ρ_trans p q s (K.refl p) h h' x.down.2)) (E.2 q s (K.refl q) h' _ _ rx)
  have hy : CodeRel (F.c s (K.trans h' h)) (G.c s h') (F.ρ p s (K.refl p) (K.trans h' h) y.down.1)
      (G.ρ q s (K.refl q) h' y₁.down.1) :=
    rel_trans eF e (rel_symm eF (F.ρ_trans p q s (K.refl p) h h' y.down.2)) (E.2 q s (K.refl q) h' _ _ ry)
  exact ⟨fun t => rel_trans (eq_symm e) e (rel_symm e hx) (rel_trans eF e t hy),
    fun t => rel_trans e (eq_symm e) hx (rel_trans eG (eq_symm e) t (rel_symm e hy))⟩

/-! ## The code of the propositions -/

section Univ

variable {K₀ : BasePreorder.{u}}

/-- The relation of two elements of the code of a small setoid is the relation of the setoid. -/
theorem embed_rel {X : SmallSetoid.{u}} {x y : X.carrier} :
    (Code.embed X).rel (Code.embed X) x y ↔ X.eqv x y :=
  ⟨fun ⟨_, e⟩ => e, fun e => ⟨rfl, e⟩⟩

/-- The small setoid of the sieves on a stage of a small preorder: two sieves are related when they have the same
stages. -/
def sieveSetoid (K₀ : BasePreorder.{u}) (r : K₀.P) : SmallSetoid.{u} where
  carrier := Sieve K₀ r
  eqv := fun S T => ∀ s (h : K₀.le s r), S.1 s h ↔ T.1 s h
  eqv_refl := fun _ _ _ => Iff.rfl
  eqv_symm := fun e s h => (e s h).symm
  eqv_trans := fun e e' s h => (e s h).trans (e' s h)

/-- **The presheaf of codes of the propositions**: at a stage, the code of the setoid of the sieves on it. -/
def univCode (p : (BasePreorder.lift K₀).P) : CodePresheaf (BasePreorder.lift K₀) p where
  c := fun q _ => ⟨Sieve K₀ q.down, Code.embed (sieveSetoid K₀ q.down), rfl⟩
  ρ := fun q s _ h' S => Sieve.res (K := K₀) (p := q.down) (q := s.down) h' S
  ρ_rel := fun _ _ _ h' {_ _} r => embed_rel.mpr (fun t h'' => embed_rel.mp r t (K₀.trans h'' h'))
  ρ_refl := fun _ _ {_} _ => embed_rel.mpr (fun _ _ => Iff.rfl)
  ρ_trans := fun _ _ _ _ _ _ {_} _ => embed_rel.mpr (fun _ _ => Iff.rfl)

/-- A sieve over the lifted preorder, as an element of the code of the propositions. -/
def univIn₀ {p : (BasePreorder.lift K₀).P} (S : Sieve (BasePreorder.lift K₀) p) : El₁ (univCode p) :=
  ⟨⟨⟨fun s h => S.1 ⟨s⟩ h, fun q s h h' a => S.2 ⟨q⟩ ⟨s⟩ h h' a⟩, embed_rel.mpr (fun _ _ => Iff.rfl)⟩⟩

/-- An element of the code of the propositions, as a sieve over the lifted preorder. -/
def univOut₀ {p : (BasePreorder.lift K₀).P} (x : El₁ (univCode p)) : Sieve (BasePreorder.lift K₀) p :=
  ⟨fun s h => x.down.1.1 s.down h, fun q s h h' a => x.down.1.2 q.down s.down h h' a⟩

/-- The code of level `ℓ < 1` of an element of the universe. -/
def univInPU {p : (BasePreorder.lift K₀).P} {ℓ : Nat} (h : ℓ < 1) (A : PU (BasePreorder.lift K₀) p ℓ) :
    El₁ (univCode p) := by
  cases ℓ with
  | zero => exact univIn₀ A
  | succ n => exact absurd (Nat.lt_of_succ_lt_succ h) (Nat.not_lt_zero n)

/-- The element of the universe of a code of level `ℓ < 1`. -/
def univOutPU {p : (BasePreorder.lift K₀).P} {ℓ : Nat} (h : ℓ < 1) (x : El₁ (univCode p)) :
    PU (BasePreorder.lift K₀) p ℓ := by
  cases ℓ with
  | zero => exact univOut₀ x
  | succ n => exact absurd (Nat.lt_of_succ_lt_succ h) (Nat.not_lt_zero n)

theorem univCode_along {p q : (BasePreorder.lift K₀).P} (hq : (BasePreorder.lift K₀).le q p) :
    CodePresheaf.Rel hq (univCode p) (univCode q) :=
  ⟨fun _ _ => rfl, fun _ _ _ h'' _ _ r =>
    embed_rel.mpr (fun w h''' => embed_rel.mp r w (K₀.trans h''' h''))⟩

end Univ

end PresheafModel

open PresheafModel

/-! ## The structures -/

/-- **Binary sums of the presheaf model**, in every positive level, with the case analysis into every level. -/
noncomputable def presheafSum (K : BasePreorder.{u + 1}) : FullSum (presheafCore K) where
  sum := fun {_ _} hℓ A B => sumPU hℓ A B
  inl := fun {_ _} hℓ A B => inlPU hℓ A B
  inr := fun {_ _} hℓ A B => inrPU hℓ A B
  sum_along := fun {p q} h {ℓ} hℓ {A B A₁ B₁} a b => by
    cases ℓ with
    | zero => exact absurd hℓ (Nat.not_succ_le_zero 0)
    | succ n =>
      exact (codeAlong_iff h (ℓ := n + 1) _ _).mpr
        (sumCode_rel ((codeAlong_iff h (ℓ := n + 1) A A₁).mp a) ((codeAlong_iff h (ℓ := n + 1) B B₁).mp b))
  inl_along := fun {p q} h {ℓ} hℓ {A B A₁ B₁} a b => by
    cases ℓ with
    | zero => exact absurd hℓ (Nat.not_succ_le_zero 0)
    | succ n =>
      exact inlFun_along h n ((codeAlong_iff h (ℓ := n + 1) A A₁).mp a) ((codeAlong_iff h (ℓ := n + 1) B B₁).mp b)
  inr_along := fun {p q} h {ℓ} hℓ {A B A₁ B₁} a b => by
    cases ℓ with
    | zero => exact absurd hℓ (Nat.not_succ_le_zero 0)
    | succ n =>
      exact inrFun_along h n ((codeAlong_iff h (ℓ := n + 1) A A₁).mp a) ((codeAlong_iff h (ℓ := n + 1) B B₁).mp b)
  sumRec := fun {_ _ _} hℓ {_ _} M l r => sumRecPU hℓ M l r
  sumRec_inl := fun {p ℓ ℓ'} hℓ {A B} M l r {q} h a => by
    cases ℓ with
    | zero => exact absurd hℓ (Nat.not_succ_le_zero 0)
    | succ n => exact ((presheafCore K).S q).eqv_refl _ _
  sumRec_inr := fun {p ℓ ℓ'} hℓ {A B} M l r {q} h b => by
    cases ℓ with
    | zero => exact absurd hℓ (Nat.not_succ_le_zero 0)
    | succ n => exact ((presheafCore K).S q).eqv_refl _ _
  sumRec_along := fun {p q} h {ℓ ℓ'} hℓ {A B A₁ B₁ M M₁ l r l₁ r₁} a b _ Hl Hr => by
    cases ℓ with
    | zero => exact absurd hℓ (Nat.not_succ_le_zero 0)
    | succ n =>
      exact sumRecFun_along h ((codeAlong_iff h (ℓ := n + 1) A A₁).mp a)
        ((codeAlong_iff h (ℓ := n + 1) B B₁).mp b) Hl Hr

/-- **The unit type of the presheaf model**, in every positive level. -/
noncomputable def presheafUnit (K : BasePreorder.{u + 1}) : FullUnit (presheafCore K) where
  unit := fun p {_} hℓ => unitPU p hℓ
  star := fun p {_} hℓ => starPU p hℓ
  unit_eqv := fun {p ℓ} hℓ x y => by
    cases ℓ with
    | zero => exact absurd hℓ (Nat.not_succ_le_zero 0)
    | succ n => exact trivial
  unit_along := fun {p q} h {ℓ} hℓ => by
    cases ℓ with
    | zero => exact absurd hℓ (Nat.not_succ_le_zero 0)
    | succ n =>
      exact (codeAlong_iff h (ℓ := n + 1) _ _).mpr ⟨fun _ _ => trivial, fun _ _ _ _ _ _ _ => trivial⟩

/-- **Equality of the presheaf model**: the proposition of the stages at which two elements are related. -/
noncomputable def presheafEq (K : BasePreorder.{u + 1}) : FullEq (presheafCore K) where
  eq := fun {_ _} A x y => eqSieve (up A) x y
  eq_intro := fun {_ _ A x y} r =>
    ⟨⟨PUnit.unit, (propCode_rel _ _).mpr ((eqSieve_iff (up A) x y).mpr r)⟩⟩
  eq_elim := fun {_ _ A x y} t => (eqSieve_iff (up A) x y).mp ((propCode_rel _ _).mp t.down.2)
  eq_along := fun {_ _} h {_ _ _ x y x₁ y₁} rx ry =>
    (codeAlong_iff h (ℓ := 0) _ _).mpr ((sieveCode_rel h _ _).mpr
      (eqSieve_along h ((elAlong_iff h x x₁).mp rx).1 ((elAlong_iff h x x₁).mp rx).2
        ((elAlong_iff h y y₁).mp ry).2))

/-- **The universe of the propositions of the presheaf model** over a lifted preorder: a code of level `1` whose
elements are the sieves. -/
noncomputable def presheafUniv (K₀ : BasePreorder.{u}) : FullUniv (presheafCore (BasePreorder.lift K₀)) 1 where
  univ := fun p _ _ => univCode p
  univIn := fun {_ _} h A => univInPU h A
  univOut := fun {_ _} h x => univOutPU h x
  univOut_in := fun {p ℓ} h A => by
    cases ℓ with
    | zero => exact (sieveCode_rel (K₀.refl p.down) (univOut₀ (univIn₀ A)) A).mpr (fun _ _ => Iff.rfl)
    | succ n => exact absurd (Nat.lt_of_succ_lt_succ h) (Nat.not_lt_zero n)
  univ_eqv := fun {p ℓ} h x y => by
    cases ℓ with
    | zero =>
      exact ⟨fun r => (sieveCode_rel (K₀.refl p.down) (univOut₀ x) (univOut₀ y)).mpr
          (fun s h' => embed_rel.mp r s.down h'),
        fun r => embed_rel.mpr
          (fun s h' => (sieveCode_rel (K₀.refl p.down) (univOut₀ x) (univOut₀ y)).mp r ⟨s⟩ h')⟩
    | succ n => exact absurd (Nat.lt_of_succ_lt_succ h) (Nat.not_lt_zero n)
  univ_along := fun {p q} hq {ℓ} _ =>
    (codeAlong_iff hq (ℓ := ℓ + 1) (univCode p) (univCode q)).mpr (univCode_along hq)
  univOut_along := fun {p q} hq {ℓ} h a a₁ r => by
    cases ℓ with
    | zero =>
      exact (codeAlong_iff hq (ℓ := 0) _ _).mpr ((sieveCode_rel hq (univOut₀ a) (univOut₀ a₁)).mpr
        (fun s h' => embed_rel.mp
          ((elAlong_iff hq (ℓ := 1) (A := univCode p) (A₁ := univCode q) a a₁).mp r).2 s.down h'))
    | succ n => exact absurd (Nat.lt_of_succ_lt_succ h) (Nat.not_lt_zero n)

/-- **Extensionality of propositions in the presheaf model**: two propositions that imply each other at every later
stage are equal codes. -/
theorem presheaf_prop_ext (K : BasePreorder.{u + 1}) {p : K.P} {A B : ((presheafCore K).S p).U 0}
    (f : ∀ {q : K.P} (h : K.le q p),
      ((presheafCore K).S q).El ((presheafCore K).resU h A) → ((presheafCore K).S q).El ((presheafCore K).resU h B))
    (g : ∀ {q : K.P} (h : K.le q p),
      ((presheafCore K).S q).El ((presheafCore K).resU h B) → ((presheafCore K).S q).El ((presheafCore K).resU h A)) :
    ((presheafCore K).S p).CodeEq A B :=
  (sieveCode_rel (K.refl p) A B).mpr (fun _ h' =>
    ⟨fun a => (propCode_rel _ _).mp (f h' ⟨⟨PUnit.unit, (propCode_rel _ _).mpr a⟩⟩).down.2,
      fun b => (propCode_rel _ _).mp (g h' ⟨⟨PUnit.unit, (propCode_rel _ _).mpr b⟩⟩).down.2⟩)

end SheafModel
