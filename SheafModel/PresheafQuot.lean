/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.PresheafFamily

/-!
# Quotients in the presheaf model

The presheaf model has quotients of a code by a relation with values in the propositions (`FullQuot`).

* At level `0` the quotient of a proposition is the proposition itself.
* At a positive level the quotient of a presheaf of codes `A` by a relation `R` is the presheaf of the quotient codes
  `Code.quot` on the same carriers (`quotPresheaf`): at a stage `q` two elements are identified when the proposition
  `R x y` holds at `q` (`Rq`). The relation of the quotient code is the equivalence that the relation of `A` and
  `Rq` generate. Restriction is that of `A`; it respects the generated equivalence because the sieves are closed
  under restriction (`closure_res`).
* The class map is the identity on the carriers (`clsS`). A function on `A` that respects `R` respects the generated
  equivalence (`lift_resp`), so it is a function on the quotient (`liftS`), and the computation rule holds by
  reflexivity. Every element of the quotient is a class, which gives the induction principle.

`presheafQuot K` is the resulting structure `FullQuot (presheafCore K)`.
-/

set_option autoImplicit false

universe u

namespace SheafModel

open Sheaf Sheaf.Code
open Sheaf.Setoid (CodedSetoid CodedSetoid.carrier CodedSetoid.code)

namespace PresheafModel

variable {K : BasePreorder.{u + 1}}

/-! ## Quotient codes -/

/-- Related elements of two codes are related in their quotients. -/
theorem quot_rel_of {X Y : Type u} {a : Code X} {b : Code Y} {r : X → X → Prop} {r' : Y → Y → Prop}
    (e : a.eq b) {x : X} {y : Y} (h : a.rel b x y) : (Code.quot a r).rel (Code.quot b r') x y :=
  ⟨rel_left e h, x, Closure.refl x, h⟩

/-- An element of a quotient code is an element of the code. -/
theorem quot_rel_left {X Y : Type u} {a : Code X} {b : Code Y} {r : X → X → Prop} {r' : Y → Y → Prop}
    {x : X} {y : Y} (h : (Code.quot a r).rel (Code.quot b r') x y) : a.rel a x x :=
  h.1

/-- The quotient of a coded setoid by a relation that respects its relation. -/
def quotCode (a : CodedSetoid.{u}) (r : a.carrier → a.carrier → Prop)
    (hr : ∀ x x' y y', CodeRel a a x x → CodeRel a a y y → CodeRel a a x x' → CodeRel a a y y' →
      (r x y ↔ r x' y')) : CodedSetoid.{u} :=
  ⟨a.carrier, Code.quot a.code r, ⟨a.2.2, hr, fun x gx => ⟨x, gx, gx⟩, fun x gx => ⟨x, gx, gx⟩⟩⟩

/-! ## Propositions -/

/-- A proof of a proposition that holds at the stage. -/
def sievePrf {q : K.P} (S : Sieve K q) (m : S.1 q (K.refl q)) : El₁ (sieveCode S) :=
  ⟨⟨PUnit.unit, (propCode_rel PUnit.unit PUnit.unit).mpr m⟩⟩

/-- A proposition with a proof holds at the stage. -/
theorem sievePrf_holds {q : K.P} {S : Sieve K q} (x : El₁ (sieveCode S)) : S.1 q (K.refl q) :=
  (propCode_rel x.down.1 x.down.1).mp x.down.2

/-- The restriction of a relation of presheaves of codes to a later stage. -/
theorem resRel {p q s : K.P} {h : K.le q p} {F : CodePresheaf K p} {G : CodePresheaf K q}
    (H : CodePresheaf.Rel h F G) (h' : K.le s q) :
    CodePresheaf.Rel (K.refl s) (CodePresheaf.res (K.trans h' h) F) (CodePresheaf.res h' G) :=
  ⟨fun t h'' => H.1 t (K.trans h'' h'), fun t w h'' h''' x y r => H.2 t w (K.trans h'' h') h''' x y r⟩

/-! ## The quotient at a positive level -/

/-- A relation with values in the propositions on a presheaf of codes, as a code of the level `n + 1`. -/
abbrev PRel (n : Nat) {p : K.P} (A : CodePresheaf K p) : Type (u + 1) :=
  KripkeRelation (presheafCore K) (p := p) (ℓ := n + 1) A

/-- An element of a presheaf of codes at a later stage. -/
def mkEl {p : K.P} (A : CodePresheaf K p) {q : K.P} (h : K.le q p) (x : (A.c q h).carrier)
    (hx : CodeRel (A.c q h) (A.c q h) x x) : El₁ (CodePresheaf.res h A) :=
  ⟨⟨x, hx⟩⟩

section Positive

variable {n : Nat} {p : K.P} {A : CodePresheaf K p} (R : PRel n A)

/-- The proposition of a relation at two elements, as a sieve. -/
def PRel.sieve {q : K.P} (h : K.le q p) (a b : El₁ (CodePresheaf.res h A)) : Sieve K q :=
  R.rel h a b

/-- The relation of the carrier at a stage: both are elements and the proposition holds at the stage. -/
def Rq {q : K.P} (h : K.le q p) (x y : (A.c q h).carrier) : Prop :=
  ∃ (hx : CodeRel (A.c q h) (A.c q h) x x) (hy : CodeRel (A.c q h) (A.c q h) y y),
    (R.sieve h (mkEl A h x hx) (mkEl A h y hy)).1 q (K.refl q)

/-- The proposition of a relation at a later stage is its value at the restricted elements. -/
theorem relSieve_res {q s : K.P} (h : K.le q p) (h' : K.le s q) (a b : El₁ (CodePresheaf.res h A))
    (a' b' : El₁ (CodePresheaf.res (K.trans h' h) A))
    (ra : CodeRel (A.c s (K.trans h' h)) (A.c s (K.trans h' h)) (A.ρ q s h h' a.down.1) a'.down.1)
    (rb : CodeRel (A.c s (K.trans h' h)) (A.c s (K.trans h' h)) (A.ρ q s h h' b.down.1) b'.down.1) :
    (R.sieve h a b).1 s h' ↔ (R.sieve (K.trans h' h) a' b').1 s (K.refl s) := by
  have e := R.coh h h' a b a' b'
    ((related_iff (ℓ := n + 1) (A := CodePresheaf.res h' (CodePresheaf.res h A))
      (B := CodePresheaf.res (K.trans h' h) A) (resEl₁ h' a) a').mpr ⟨CodePresheaf.Rel_refl _, ra⟩)
    ((related_iff (ℓ := n + 1) (A := CodePresheaf.res h' (CodePresheaf.res h A))
      (B := CodePresheaf.res (K.trans h' h) A) (resEl₁ h' b) b').mpr ⟨CodePresheaf.Rel_refl _, rb⟩)
  exact (sieveCode_rel (K.refl s) _ _).mp e s (K.refl s)

/-- The relation of the carriers is stable under restriction, up to the relation of the code. -/
theorem Rq_res {q s : K.P} (h : K.le q p) (h' : K.le s q) {x y : (A.c q h).carrier}
    {x' y' : (A.c s (K.trans h' h)).carrier} (r : Rq R h x y)
    (rx : CodeRel (A.c s (K.trans h' h)) (A.c s (K.trans h' h)) (A.ρ q s h h' x) x')
    (ry : CodeRel (A.c s (K.trans h' h)) (A.c s (K.trans h' h)) (A.ρ q s h h' y) y') :
    Rq R (K.trans h' h) x' y' := by
  obtain ⟨hx, hy, m⟩ := r
  have e := (A.c s (K.trans h' h)).2.2
  exact ⟨rel_right e rx, rel_right e ry,
    (relSieve_res R h h' (mkEl A h x hx) (mkEl A h y hy) (mkEl A (K.trans h' h) x' (rel_right e rx))
      (mkEl A (K.trans h' h) y' (rel_right e ry)) rx ry).mp
      ((R.sieve h (mkEl A h x hx) (mkEl A h y hy)).2 q s (K.refl q) h' m)⟩

/-- The relation of the carriers respects the relation of the code. -/
theorem Rq_congr {q : K.P} (h : K.le q p) (x x' y y' : (A.c q h).carrier)
    (gx : CodeRel (A.c q h) (A.c q h) x x) (gy : CodeRel (A.c q h) (A.c q h) y y)
    (rx : CodeRel (A.c q h) (A.c q h) x x') (ry : CodeRel (A.c q h) (A.c q h) y y') :
    Rq R h x y ↔ Rq R h x' y' := by
  have e := (A.c q h).2.2
  have gx' := rel_right e rx
  have gy' := rel_right e ry
  exact ⟨fun r => Rq_res R h (K.refl q) r (rel_trans e e (A.ρ_refl q h gx) rx)
      (rel_trans e e (A.ρ_refl q h gy) ry),
    fun r => Rq_res R h (K.refl q) r (rel_trans e e (A.ρ_refl q h gx') (rel_symm e rx))
      (rel_trans e e (A.ρ_refl q h gy') (rel_symm e ry))⟩

/-- A chain of generating steps of the quotient restricts to a chain at a later stage. -/
theorem closure_res {q s : K.P} (h : K.le q p) (h' : K.le s q) {x z : (A.c q h).carrier}
    (c : Closure (qstep (CodeRel (A.c q h) (A.c q h)) (Rq R h)) x z)
    (gx : CodeRel (A.c q h) (A.c q h) x x) :
    ∃ z', Closure (qstep (CodeRel (A.c s (K.trans h' h)) (A.c s (K.trans h' h))) (Rq R (K.trans h' h)))
        (A.ρ q s h h' x) z' ∧
      CodeRel (A.c s (K.trans h' h)) (A.c s (K.trans h' h)) (A.ρ q s h h' z) z' := by
  have e := (A.c s (K.trans h' h)).2.2
  exact closure_transport
    (fun u v => CodeRel (A.c s (K.trans h' h)) (A.c s (K.trans h' h)) (A.ρ q s h h' u) v)
    (fun r t => rel_trans e e (rel_symm e (A.ρ_rel q s h h' r)) t)
    (fun t₁ t₂ => rel_trans e e (rel_symm e t₁) t₂)
    (fun _ _ t₁ t₂ r => Rq_res R h h' r t₁ t₂)
    (fun u gu => ⟨A.ρ q s h h' u, A.ρ_rel q s h h' gu⟩) c gx (A.ρ q s h h' x) (A.ρ_rel q s h h' gx)

/-- **The quotient of a presheaf of codes by a relation**: the quotient codes on the same carriers, with the
restriction of the presheaf. -/
def quotPresheaf : CodePresheaf K p where
  c := fun q h => quotCode (A.c q h) (Rq R h) (Rq_congr R h)
  ρ := A.ρ
  ρ_rel := fun q s h h' {x y} r => by
    obtain ⟨gx, z, c, rz⟩ := r
    obtain ⟨z', c', rz'⟩ := closure_res R h h' c gx
    have e := (A.c s (K.trans h' h)).2.2
    exact ⟨A.ρ_rel q s h h' gx, z', c', rel_trans e e (rel_symm e rz') (A.ρ_rel q s h h' rz)⟩
  ρ_refl := fun q h {_} r => quot_rel_of (A.c q h).2.2 (A.ρ_refl q h (quot_rel_left r))
  ρ_trans := fun q s t h h' h'' {_} r =>
    quot_rel_of (A.c t (K.trans h'' (K.trans h' h))).2.2 (A.ρ_trans q s t h h' h'' (quot_rel_left r))

/-- The quotient respects the relations along an arrow of stages. -/
theorem quotPresheaf_rel {q : K.P} (h : K.le q p) {A₁ : CodePresheaf K q} {R₁ : PRel n A₁}
    (hA : CodePresheaf.Rel h A A₁) (hR : RelationAlong (presheafCore K) h R R₁) :
    CodePresheaf.Rel h (quotPresheaf R) (quotPresheaf R₁) := by
  refine ⟨fun s h' => ?_, fun s t h' h'' x y r => ?_⟩
  · have e := hA.1 s h'
    refine ⟨e, fun x x' y y' gx gy rx ry => ?_,
      fun x gx => ⟨coe _ _ e x, rel_right e (coe_rel _ _ e gx), coe_rel _ _ e gx⟩,
      fun x' gx' => ⟨coeBack _ _ e x', rel_left e (coeBack_rel _ _ e gx'), coeBack_rel _ _ e gx'⟩⟩
    have gx' := rel_right e rx
    have gy' := rel_right e ry
    have i := hR h' (mkEl A (K.trans h' h) x gx) (mkEl A (K.trans h' h) y gy) (mkEl A₁ h' x' gx')
      (mkEl A₁ h' y' gy')
      ((related_iff (ℓ := n + 1) (A := CodePresheaf.res (K.trans h' h) A) (B := CodePresheaf.res h' A₁)
        (mkEl A (K.trans h' h) x gx) (mkEl A₁ h' x' gx')).mpr ⟨resRel hA h', rx⟩)
      ((related_iff (ℓ := n + 1) (A := CodePresheaf.res (K.trans h' h) A) (B := CodePresheaf.res h' A₁)
        (mkEl A (K.trans h' h) y gy) (mkEl A₁ h' y' gy')).mpr ⟨resRel hA h', ry⟩)
    have j := (sieveCode_rel (K.refl s) _ _).mp i s (K.refl s)
    exact ⟨fun r => r.elim fun _ r => r.elim fun _ m => ⟨gx', gy', j.mp m⟩,
      fun r => r.elim fun _ r => r.elim fun _ m => ⟨gx, gy, j.mpr m⟩⟩
  · obtain ⟨gx, z, c, rz⟩ := r
    obtain ⟨z', c', rz'⟩ := closure_res R (K.trans h' h) h'' c gx
    have e := (A.c t (K.trans h'' (K.trans h' h))).2.2
    exact ⟨A.ρ_rel s t (K.trans h' h) h'' gx, z', c',
      rel_trans e (hA.1 t (K.trans h'' h')) (rel_symm e rz') (hA.2 s t h' h'' z y rz)⟩

/-- The class of an element at a later stage: the element itself. -/
def clsEl {q : K.P} (h : K.le q p) (y : El₁ (CodePresheaf.res h A)) : El₁ (CodePresheaf.res h (quotPresheaf R)) :=
  ⟨⟨y.down.1, quot_rel_of (A.c q (K.trans (K.refl q) h)).2.2 y.down.2⟩⟩

/-- **The class map**: the identity on the carriers. -/
noncomputable def clsS :
    KripkeFunction (presheafCore K) (ℓ := n + 1) (ℓ' := n + 1) A
      (constFamily (presheafCore K) (ℓ := n + 1) (ℓ' := n + 1) A (quotPresheaf R)) where
  f := fun {_} h y => clsEl R h y
  resp := fun {q} h {y y'} r => Related.hEqv
    ((related_iff (ℓ := n + 1) (A := CodePresheaf.res h (quotPresheaf R))
      (B := CodePresheaf.res h (quotPresheaf R)) (clsEl R h y) (clsEl R h y')).mpr
      ⟨CodePresheaf.Rel_refl _, quot_rel_of (x := y.down.1) (y := y'.down.1)
        (A.c q (K.trans (K.refl q) h)).2.2 r⟩) _
  nat := fun {_ s} h h' y => Related.hEqv
    ((related_iff (ℓ := n + 1) (A := CodePresheaf.res h' (CodePresheaf.res h (quotPresheaf R)))
      (B := CodePresheaf.res (K.trans h' h) (quotPresheaf R)) (resEl₁ h' (clsEl R h y))
      (clsEl R (K.trans h' h) (resR (presheafCore K) h h' (ℓ := n + 1) (A := A) y))).mpr
      ⟨CodePresheaf.Rel_refl _, quot_rel_of (A.c s (K.trans (K.refl s) (K.trans h' h))).2.2
        (cast₁_rel ((presheafCore K).resU_trans h h' (ℓ := n + 1) A) (resEl₁ h' y))⟩) _

/-- The class map respects the relations along an arrow of stages. -/
theorem clsS_along {q : K.P} (h : K.le q p) {A₁ : CodePresheaf K q} {R₁ : PRel n A₁}
    (hA : CodePresheaf.Rel h A A₁) (hR : RelationAlong (presheafCore K) h R R₁) :
    FunctionAlong (presheafCore K) h (clsS R) (clsS R₁) :=
  fun {s} h' y y₁ r =>
    (related_iff (ℓ := n + 1) (A := CodePresheaf.res (K.trans h' h) (quotPresheaf R))
      (B := CodePresheaf.res h' (quotPresheaf R₁)) (clsEl R (K.trans h' h) y) (clsEl R₁ h' y₁)).mpr
      ⟨resRel (quotPresheaf_rel R h hA hR) h', quot_rel_of (x := y.down.1) (y := y₁.down.1)
        (hA.1 s (K.trans (K.refl s) h'))
        ((related_iff (ℓ := n + 1) (A := CodePresheaf.res (K.trans h' h) A) (B := CodePresheaf.res h' A₁)
          y y₁).mp r).2⟩

/-- Related elements have equal classes. -/
theorem clsS_sound {q : K.P} (h : K.le q p) (a b : El₁ (CodePresheaf.res h A))
    (x : El₁ (sieveCode (R.sieve h a b))) :
    ((presheafCore K).S q).Eqv _ ((clsS R).f h a) ((clsS R).f h b) :=
  show (Code.quot (A.c q h).code (Rq R h)).rel (Code.quot (A.c q h).code (Rq R h)) a.down.1 b.down.1 from
    ⟨a.down.2, b.down.1,
      Closure.base ⟨a.down.2, b.down.2, Or.inr ⟨a.down.2, b.down.2, sievePrf_holds x⟩⟩, b.down.2⟩

section Lift

variable {ℓ₂ : Nat} {B : PU K p ℓ₂}
  (f : KripkeFunction (presheafCore K) (ℓ := n + 1) A (constFamily (presheafCore K) (ℓ := n + 1) A B))
  (hf : ∀ {q : K.P} (h : K.le q p) (a b : ((presheafCore K).S q).El ((presheafCore K).resU h (ℓ := n + 1) A)),
    ((presheafCore K).S q).El (R.rel h a b) → ((presheafCore K).S q).Eqv _ (f.f h a) (f.f h b))

include hf

/-- A function that respects the relation has equal values along a chain of generating steps. -/
theorem lift_resp {q : K.P} (h : K.le q p) {x z : (A.c q h).carrier}
    (c : Closure (qstep (CodeRel (A.c q h) (A.c q h)) (Rq R h)) x z) :
    ∀ (gx : CodeRel (A.c q h) (A.c q h) x x) (gz : CodeRel (A.c q h) (A.c q h) z z),
      ((presheafCore K).S q).Eqv _ (f.f h (mkEl A h x gx)) (f.f h (mkEl A h z gz)) := by
  induction c with
  | base st =>
    intro gx gz
    obtain ⟨_, _, st⟩ := st
    cases st with
    | inl r => exact Related.eqv ⟨_, f.resp h (y := mkEl A h _ gx) (y' := mkEl A h _ gz) r⟩
    | inr r =>
      obtain ⟨_, _, m⟩ := r
      exact hf h (mkEl A h _ gx) (mkEl A h _ gz) (sievePrf (R.sieve h (mkEl A h _ gx) (mkEl A h _ gz)) m)
  | refl x =>
    intro _ _
    exact ((presheafCore K).S q).eqv_refl _ _
  | symm _ ih =>
    intro gx gz
    exact ((presheafCore K).S q).eqv_symm (ih gz gx)
  | trans c₁ _ ih₁ ih₂ =>
    intro gx gz
    have gy := closure_good_right c₁ gx
    exact ((presheafCore K).S q).eqv_trans (ih₁ gx gy) (ih₂ gy gz)

/-- A function that respects the relation has equal values at elements with equal classes. -/
theorem lift_qrel {q : K.P} (h : K.le q p) {x y : (A.c q h).carrier}
    (gx : CodeRel (A.c q h) (A.c q h) x x) (gy : CodeRel (A.c q h) (A.c q h) y y)
    (r : (Code.quot (A.c q h).code (Rq R h)).rel (Code.quot (A.c q h).code (Rq R h)) x y) :
    ((presheafCore K).S q).Eqv _ (f.f h (mkEl A h x gx)) (f.f h (mkEl A h y gy)) := by
  obtain ⟨_, z, c, rz⟩ := r
  have gz := closure_good_right c gx
  exact ((presheafCore K).S q).eqv_trans (lift_resp R f hf h c gx gz)
    (Related.eqv ⟨_, f.resp h (y := mkEl A h z gz) (y' := mkEl A h y gy) rz⟩)

/-- **The lift of a function that respects the relation** to the quotient: the function itself. -/
noncomputable def liftS :
    KripkeFunction (presheafCore K) (ℓ := n + 1) (quotPresheaf R)
      (constFamily (presheafCore K) (ℓ := n + 1) (quotPresheaf R) B) where
  f := fun {_} h y => f.f h (mkEl A h y.down.1 (quot_rel_left y.down.2))
  resp := fun {_} h {y y'} r => Related.hEqv
    (Related.of_eqv (lift_qrel R f hf h (quot_rel_left y.down.2) (quot_rel_left y'.down.2) r)) _
  nat := fun {_ s} h h' y => Related.hEqv
    (Related.trans ⟨_, f.nat h h' (mkEl A h y.down.1 (quot_rel_left y.down.2))⟩
      (Related.of_eqv (lift_qrel R f hf (K.trans h' h) _ _
        (rel_trans (quotPresheaf R |>.c s (K.trans h' h)).2.2 (quotPresheaf R |>.c s (K.trans h' h)).2.2
          (rel_symm (quotPresheaf R |>.c s (K.trans h' h)).2.2
            (quot_rel_of (A.c s (K.trans h' h)).2.2
              (cast₁_rel ((presheafCore K).resU_trans h h' (ℓ := n + 1) A)
                (resEl₁ h' (mkEl A h y.down.1 (quot_rel_left y.down.2))))))
          (cast₁_rel ((presheafCore K).resU_trans h h' (ℓ := n + 1) (quotPresheaf R)) (resEl₁ h' y)))))) _

end Lift

/-- The lift respects the relations along an arrow of stages. -/
theorem liftS_along {q : K.P} (h : K.le q p) {A₁ : CodePresheaf K q} {R₁ : PRel n A₁} {ℓ₂ : Nat}
    {B : PU K p ℓ₂} {B₁ : PU K q ℓ₂}
    {f : KripkeFunction (presheafCore K) (ℓ := n + 1) A (constFamily (presheafCore K) (ℓ := n + 1) A B)}
    {f₁ : KripkeFunction (presheafCore K) (ℓ := n + 1) A₁ (constFamily (presheafCore K) (ℓ := n + 1) A₁ B₁)}
    (hf : ∀ {s : K.P} (h : K.le s p) (a b : ((presheafCore K).S s).El ((presheafCore K).resU h (ℓ := n + 1) A)),
      ((presheafCore K).S s).El (R.rel h a b) → ((presheafCore K).S s).Eqv _ (f.f h a) (f.f h b))
    (hf₁ : ∀ {s : K.P} (h : K.le s q)
      (a b : ((presheafCore K).S s).El ((presheafCore K).resU h (ℓ := n + 1) A₁)),
      ((presheafCore K).S s).El (R₁.rel h a b) → ((presheafCore K).S s).Eqv _ (f₁.f h a) (f₁.f h b))
    (hA : CodePresheaf.Rel h A A₁) (hff : FunctionAlong (presheafCore K) h f f₁) :
    FunctionAlong (presheafCore K) h (liftS R f hf) (liftS R₁ f₁ hf₁) :=
  fun {s} h' y y₁ r => by
    obtain ⟨_, gy, z, c, rz⟩ := (related_iff (ℓ := n + 1)
      (A := CodePresheaf.res (K.trans h' h) (quotPresheaf R)) (B := CodePresheaf.res h' (quotPresheaf R₁))
      y y₁).mp r
    have gz := closure_good_right c gy
    have gy₁ := rel_right (hA.1 s (K.trans (K.refl s) h')) rz
    exact Related.trans (Related.of_eqv (lift_resp R f hf (K.trans h' h) c gy gz))
      (hff h' (mkEl A (K.trans h' h) z gz) (mkEl A₁ h' y₁.down.1 gy₁)
        ((related_iff (ℓ := n + 1) (A := CodePresheaf.res (K.trans h' h) A) (B := CodePresheaf.res h' A₁)
          (mkEl A (K.trans h' h) z gz) (mkEl A₁ h' y₁.down.1 gy₁)).mpr ⟨resRel hA h', rz⟩))

end Positive

/-! ## The quotient at every level -/

/-- **The quotient of a code by a relation**: the proposition itself at level `0`, the presheaf of the quotient
codes at a positive level. -/
def quotPU {p : K.P} : {ℓ : Nat} → (A : PU K p ℓ) → KripkeRelation (presheafCore K) (p := p) (ℓ := ℓ) A → PU K p ℓ
  | 0, A, _ => A
  | _ + 1, _, R => quotPresheaf R

/-- The identity of a proposition, as a function into the constant family. -/
def idProp {p : K.P} (A : Sieve K p) :
    KripkeFunction (presheafCore K) (ℓ := 0) (ℓ' := 0) A (constFamily (presheafCore K) (ℓ := 0) (ℓ' := 0) A A) where
  f := fun {_} _ y => y
  resp := fun {_} _ {_ _} _ => (presheafCore K).prop_irrel _ _
  nat := fun {_ _} _ _ _ => (presheafCore K).prop_irrel _ _

/-- **The class map** at every level. -/
noncomputable def clsPU {p : K.P} : {ℓ : Nat} → (A : PU K p ℓ) →
    (R : KripkeRelation (presheafCore K) (p := p) (ℓ := ℓ) A) →
    KripkeFunction (presheafCore K) (ℓ := ℓ) A (constFamily (presheafCore K) (ℓ := ℓ) A (quotPU A R))
  | 0, A, _ => idProp A
  | _ + 1, _, R => clsS R

/-- **The lift** at every level. -/
noncomputable def liftPU {p : K.P} {ℓ₂ : Nat} : {ℓ : Nat} → {A : PU K p ℓ} →
    (R : KripkeRelation (presheafCore K) (p := p) (ℓ := ℓ) A) → (B : PU K p ℓ₂) →
    (f : KripkeFunction (presheafCore K) (ℓ := ℓ) A (constFamily (presheafCore K) (ℓ := ℓ) A B)) →
    (∀ {q : K.P} (h : K.le q p) (a b : ((presheafCore K).S q).El ((presheafCore K).resU h A)),
      ((presheafCore K).S q).El (R.rel h a b) → ((presheafCore K).S q).Eqv _ (f.f h a) (f.f h b)) →
    KripkeFunction (presheafCore K) (ℓ := ℓ) (quotPU A R)
      (constFamily (presheafCore K) (ℓ := ℓ) (quotPU A R) B)
  | 0, _, _, _, f, _ => f
  | _ + 1, _, R, _, f, hf => liftS R f hf

end PresheafModel

open PresheafModel

/-- **Quotients in the presheaf model.** -/
noncomputable def presheafQuot (K : BasePreorder.{u + 1}) : FullQuot (presheafCore K) where
  quot := fun {_ _} A R => quotPU A R
  cls := fun {_ _} A R => clsPU A R
  quot_along := fun {p q} h {ℓ A A₁ R R₁} hA hR => by
    cases ℓ with
    | zero => exact hA
    | succ n => exact quotPresheaf_rel R h hA hR
  cls_along := fun {p q} h {ℓ A A₁ R R₁} hA hR => by
    cases ℓ with
    | zero => exact fun _ _ _ r => r
    | succ n => exact clsS_along R h hA hR
  sound := fun {p ℓ A} R {q} h a b x => by
    cases ℓ with
    | zero => exact (presheafCore K).prop_irrel _ _
    | succ n => exact clsS_sound R h a b x
  lift := fun {_ _ _ _} R B f hf => liftPU R B f hf
  lift_cls := fun {p ℓ ℓ₂ A} R B f hf {q} h a => by
    cases ℓ with
    | zero => exact ((presheafCore K).S q).eqv_refl _ _
    | succ n => exact ((presheafCore K).S q).eqv_refl _ _
  lift_along := fun {p q} h {ℓ ℓ₂ A A₁ R R₁ B B₁ f f₁} hf hf₁ hA hR hB hff => by
    cases ℓ with
    | zero => exact hff
    | succ n => exact liftS_along R h hf hf₁ hA hff
  ind := fun {p ℓ A} R β H {q} h x => by
    cases ℓ with
    | zero => exact H h x
    | succ n => exact H h (mkEl A h x.down.1 (quot_rel_left x.down.2))

end SheafModel
