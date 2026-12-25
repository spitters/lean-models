/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Realizability.Pi
import Cwf.InductiveFamily

/-!
# Inductive families of assemblies

The inductive family of the data `I`, `A`, `B`, `src` over `Γ` has at `γ` and `i` the assembly `treeAssembly`. Its elements are
the well-founded trees that have a realizer. A node `sup a f` of a tree (`Tree`) has a shape `a` at its index and children `f b`
at the indices `src a b`. A realizer of `sup a f` is a pair of a realizer of `a` and a value that sends every realizer of a
position `b` to a realizer of the child `f b` (`TreeRealizes`, an inductive relation).

This module has the type former `inductiveTy`, the constructor `supHom` and induction into propositions (`inductionTm`). For
W-types in realizability see van Oosten, *Realizability*, §2.6, for the effective topos, and B. van den Berg, *Predicative
topos theory and models for constructive set theory*, PhD thesis, Utrecht, 2006.
-/

namespace Realizability

open Cwf ApplicativeStructure

universe u w

variable {A : ApplicativeStructure.{u}} {P : A.PCA}

section Trees

variable {I' : Type w} (XA : I' → Assembly.{u, w} P) (XB : (i : I') → (XA i).X → Assembly.{u, w} P)
  (src' : (i : I') → (a : (XA i).X) → (XB i a).X → I')

/-- The well-founded trees of an indexed container. -/
inductive Tree : I' → Type w
  | sup {i : I'} (a : (XA i).X) (f : (b : (XB i a).X) → Tree (src' i a b)) : Tree i

/-- **The realizers of a tree**: pairs of a realizer of the shape and a value sending realizers
of positions to realizers of the children. -/
inductive TreeRealizes : (i : I') → Tree XA XB src' i → A.V → Prop
  | sup {i : I'} {a : (XA i).X} {f : (b : (XB i a).X) → Tree XA XB src' (src' i a b)}
      {va vk v : A.V} (ha : (XA i).R a va) (hk : P.D vk)
      (hex : ∀ b vb, (XB i a).R b vb → ∃ w, A.app vk vb w)
      (hch : ∀ b vb, (XB i a).R b vb → ∀ w, A.app vk vb w → TreeRealizes (src' i a b) (f b) w)
      (hv : P.PairOf va vk v) : TreeRealizes i (.sup a f) v

theorem TreeRealizes.val {i : I'} {t : Tree XA XB src' i} {v : A.V} (h : TreeRealizes XA XB src' i t v) : P.D v := by
  cases h with
  | sup ha hk _ _ hv => exact P.pairOf_D ((XA _).val _ _ ha) hk hv

/-- **The assembly of realised trees at an index.** -/
def treeAssembly (i : I') : Assembly.{u, w} P where
  X := {t : Tree XA XB src' i // ∃ v, TreeRealizes XA XB src' i t v}
  R t v := TreeRealizes XA XB src' i t.1 v
  total t := t.2
  val _ _ h := TreeRealizes.val XA XB src' h

end Trees

/-! ## The type former -/

section Former

variable {ℓI ℓA ℓB : Nat} {Γ : Assembly.{u, w} P} (I : Ty ℓI Γ) (Ah : Ty ℓA (extAssembly Γ I))
  (Bt : Ty ℓB (extAssembly (extAssembly Γ I) Ah)) (src : Tm ℓI (extAssembly (extAssembly (extAssembly Γ I) Ah) Bt))
  (h : (assemblyCwF P).tp src = (assemblyCwF P).subTy ((assemblyCwF P).positionProj I Ah Bt) I)

/-- The index of the child at a position, at `γ`. -/
def childIndexAt (γ : Γ.X) (i : (I.1 γ).X) (a : (Ah.1 ⟨γ, i⟩).X) (b : (Bt.1 ⟨⟨γ, i⟩, a⟩).X) :
    (I.1 γ).X :=
  castCarrier h ⟨⟨⟨γ, i⟩, a⟩, b⟩ (src.sec ⟨⟨⟨γ, i⟩, a⟩, b⟩)

/-- The fibre of the inductive family at `⟨γ, i⟩`. -/
def inductiveFiber (γ : Γ.X) (i : (I.1 γ).X) : Assembly.{u, w} P :=
  treeAssembly (fun i => Ah.1 ⟨γ, i⟩) (fun i a => Bt.1 ⟨⟨γ, i⟩, a⟩) (childIndexAt I Ah Bt src h γ) i

/-- **The inductive family**, a type over `ext Γ I`. -/
def inductiveTy : Ty (max 1 (max ℓA ℓB)) (extAssembly Γ I) :=
  ⟨fun z => inductiveFiber I Ah Bt src h z.1 z.2, fun e => absurd e (Nat.ne_of_gt (Nat.le_max_left 1 _))⟩

end Former

/-! ## The functions of a `Π` at a positive level -/

/-- The function of an element of a `Π` at a positive level. -/
def piFun : (ℓ' : Nat) → ℓ' ≠ 0 → {X : Assembly.{u, w} P} → {Y : X.X → Assembly.{u, w} P} →
    (piAssembly ℓ' X Y).X → (x : X.X) → (Y x).X
  | 0, h, _, _, _ => absurd rfl h
  | _ + 1, _, _, _, g => g.1

theorem piFun_R : (ℓ' : Nat) → (h : ℓ' ≠ 0) → {X : Assembly.{u, w} P} → {Y : X.X → Assembly.{u, w} P} →
    (g : (piAssembly ℓ' X Y).X) → (e : A.V) → (piAssembly ℓ' X Y).R g e →
    P.D e ∧ ∀ x a, X.R x a → ∃ b, A.app e a b ∧ (Y x).R (piFun ℓ' h g x) b
  | 0, h, _, _, _, _, _ => absurd rfl h
  | _ + 1, _, _, _, _, _, he => he

/-- An element of a `Π` at a positive level from a tracked function. -/
def piMk : (ℓ' : Nat) → ℓ' ≠ 0 → {X : Assembly.{u, w} P} → {Y : X.X → Assembly.{u, w} P} →
    (f : (x : X.X) → (Y x).X) → Tracked X Y f → (piAssembly ℓ' X Y).X
  | 0, h, _, _, _, _ => absurd rfl h
  | _ + 1, _, _, _, f, hf => ⟨f, hf⟩

theorem piFun_piMk : (ℓ' : Nat) → (h h' : ℓ' ≠ 0) → {X : Assembly.{u, w} P} →
    {Y : X.X → Assembly.{u, w} P} → (f : (x : X.X) → (Y x).X) → (hf : Tracked X Y f) →
    piFun ℓ' h (piMk ℓ' h' f hf) = f
  | 0, h, _, _, _, _, _ => absurd rfl h
  | _ + 1, _, _, _, _, _, _ => rfl

theorem unlamSection_eq_piFun : (ℓ' : Nat) → (h : ℓ' ≠ 0) → {ℓ : Nat} → {Γ : Assembly.{u, w} P} →
    (T : Ty ℓ Γ) → (B : Ty ℓ' (extAssembly Γ T)) →
    (g : (γ : Γ.X) → (piAssembly ℓ' (T.1 γ) (fun x => B.1 ⟨γ, x⟩)).X) → (z : (extAssembly Γ T).X) →
    unlamSection ℓ' T B g z = piFun ℓ' h (g z.1) z.2
  | 0, h, _, _, _, _, _, _ => absurd rfl h
  | _ + 1, _, _, _, _, _, _, _ => rfl

/-! ## The constructor -/

section Sup

variable {ℓI ℓA ℓB : Nat} {Γ : Assembly.{u, w} P} (I : Ty ℓI Γ) (Ah : Ty ℓA (extAssembly Γ I))
  (Bt : Ty ℓB (extAssembly (extAssembly Γ I) Ah)) (src : Tm ℓI (extAssembly (extAssembly (extAssembly Γ I) Ah) Bt))
  (h : (assemblyCwF P).tp src = (assemblyCwF P).subTy ((assemblyCwF P).positionProj I Ah Bt) I)

/-- The fibres of the children of a node. -/
abbrev childFamily (z : (extAssembly (extAssembly Γ I) Ah).X) (b : (Bt.1 z).X) : Assembly.{u, w} P :=
  ((assemblyCwF P).subTy ((assemblyCwF P).childIndexHom I Ah Bt src h) (inductiveTy I Ah Bt src h)).1 ⟨z, b⟩

/-- The `b`-th child of the generic node, at a positive level. -/
theorem childHom_f {k : Nat} (hk : k ≠ 0) (X : Ty k (extAssembly Γ I))
    (z : ((assemblyCwF P).argCtx (pi P) I Ah Bt src h X).X) (b : (Bt.1 z.1).X) :
    ((assemblyCwF P).childHom (pi P) I Ah Bt src h X).f ⟨z, b⟩ =
      ⟨⟨z.1.1.1, childIndexAt I Ah Bt src h z.1.1.1 z.1.1.2 z.1.2 b⟩,
        piFun k hk (X := Bt.1 z.1)
          (Y := fun b => ((assemblyCwF P).subTy ((assemblyCwF P).childIndexHom I Ah Bt src h) X).1 ⟨z.1, b⟩) z.2 b⟩ := by
  refine Sigma.ext rfl ?_
  dsimp only [CwF.childHom, CwF.child]
  refine (castCarrier_heq _ _ _).trans ?_
  exact heq_of_eq (unlamSection_eq_piFun k hk _ _ _ _)

/-- The children of a realised node are realised, by the second component of its realizer. -/
theorem children_realised {γ : Γ.X} {i : (I.1 γ).X} {a : (Ah.1 ⟨γ, i⟩).X}
    {f : (b : (Bt.1 ⟨⟨γ, i⟩, a⟩).X) → Tree (fun i => Ah.1 ⟨γ, i⟩) (fun i a => Bt.1 ⟨⟨γ, i⟩, a⟩)
      (childIndexAt I Ah Bt src h γ) (childIndexAt I Ah Bt src h γ i a b)}
    (ht : ∃ v, TreeRealizes (fun i => Ah.1 ⟨γ, i⟩) (fun i a => Bt.1 ⟨⟨γ, i⟩, a⟩)
      (childIndexAt I Ah Bt src h γ) i (.sup a f) v) :
    ∃ va vk, (Ah.1 ⟨γ, i⟩).R a va ∧ P.D vk ∧ ∀ b vb, (Bt.1 ⟨⟨γ, i⟩, a⟩).R b vb →
      ∃ w, A.app vk vb w ∧ TreeRealizes (fun i => Ah.1 ⟨γ, i⟩) (fun i a => Bt.1 ⟨⟨γ, i⟩, a⟩)
        (childIndexAt I Ah Bt src h γ) (childIndexAt I Ah Bt src h γ i a b) (f b) w := by
  obtain ⟨v, hv⟩ := ht
  cases hv with
  | sup ha hk hex hch _ =>
    refine ⟨_, _, ha, hk, fun b vb hb => ?_⟩
    obtain ⟨w, hw⟩ := hex b vb hb
    exact ⟨w, hw, hch b vb hb w hw⟩

/-- The node of the generic constructor. -/
def supFun (z : ((assemblyCwF P).argCtx (pi P) I Ah Bt src h (inductiveTy I Ah Bt src h)).X) :
    ((assemblyCwF P).ext ((assemblyCwF P).ext Γ I) (inductiveTy I Ah Bt src h)).X :=
  ⟨z.1.1, ⟨.sup z.1.2 (fun b => (piFun (max 1 (max ℓA ℓB)) (Nat.ne_of_gt (Nat.le_max_left 1 _)) (X := Bt.1 z.1)
    (Y := childFamily I Ah Bt src h z.1) z.2 b).1), by
    obtain ⟨e, he⟩ := ((assemblyCwF P).argCtx (pi P) I Ah Bt src h (inductiveTy I Ah Bt src h)).total z
    obtain ⟨d, eg, -, heg, -⟩ := he
    obtain ⟨hegD, hg⟩ := piFun_R (max 1 (max ℓA ℓB)) (Nat.ne_of_gt (Nat.le_max_left 1 _)) (X := Bt.1 z.1)
      (Y := childFamily I Ah Bt src h z.1) z.2 eg heg
    obtain ⟨va, hva⟩ := (Ah.1 z.1.1).total z.1.2
    obtain ⟨v, hv, -⟩ := P.pairOf_exists ((Ah.1 z.1.1).val _ _ hva) hegD
    refine ⟨v, .sup hva hegD (fun b vb hb => ?_) (fun b vb hb w hw => ?_) hv⟩
    · obtain ⟨w, hw, -⟩ := hg b vb hb
      exact ⟨w, hw⟩
    · obtain ⟨w', hw', hw''⟩ := hg b vb hb
      cases P.det hw hw'
      exact hw''⟩⟩

/-- The node built from realizers of a shape and of the children. -/
theorem treeRealizes_node (z : ((assemblyCwF P).argCtx (pi P) I Ah Bt src h (inductiveTy I Ah Bt src h)).X)
    {va vg vn : A.V} (hva : (Ah.1 z.1.1).R z.1.2 va)
    (hvg : ((assemblyCwF P).childrenTy (pi P) I Ah Bt src h (inductiveTy I Ah Bt src h)).1 z.1 |>.R z.2 vg)
    (hvn : P.PairOf va vg vn) :
    ((inductiveTy I Ah Bt src h).1 (supFun I Ah Bt src h z).1).R (supFun I Ah Bt src h z).2 vn := by
  obtain ⟨hvgD, hg⟩ := piFun_R (max 1 (max ℓA ℓB)) (Nat.ne_of_gt (Nat.le_max_left 1 _)) (X := Bt.1 z.1)
    (Y := childFamily I Ah Bt src h z.1) z.2 vg hvg
  refine .sup hva hvgD (fun b vb hb => ?_) (fun b vb hb w hw => ?_) hvn
  · obtain ⟨w, hw, -⟩ := hg b vb hb
    exact ⟨w, hw⟩
  · obtain ⟨w', hw', hw''⟩ := hg b vb hb
    cases P.det hw hw'
    exact hw''

/-- **The constructor is tracked.** -/
theorem supFun_tracked :
    Tracked ((assemblyCwF P).argCtx (pi P) I Ah Bt src h (inductiveTy I Ah Bt src h))
      (fun _ => (assemblyCwF P).ext ((assemblyCwF P).ext Γ I) (inductiveTy I Ah Bt src h)) (supFun I Ah Bt src h) := by
  obtain ⟨c₁, hc₁D, hc₁⟩ := P.compose P.fst_D P.fst_D
  obtain ⟨c₂, hc₂D, hc₂⟩ := P.compose P.fst_D P.snd_D
  obtain ⟨c₃, hc₃D, hc₃⟩ := P.fork hc₂D P.snd_D
  obtain ⟨c, hcD, hc⟩ := P.fork hc₁D hc₃D
  refine ⟨c, hcD, fun z p hp => ?_⟩
  obtain ⟨p₁, vg, hp₁, hvg, hp⟩ := hp
  obtain ⟨p₀, va, hp₀, hva, hp₁'⟩ := hp₁
  have hp₀D := ((assemblyCwF P).ext Γ I).val _ _ hp₀
  have hvaD := (Ah.1 z.1.1).val _ _ hva
  have hp₁D := P.pairOf_D hp₀D hvaD hp₁'
  have hvgD := (((assemblyCwF P).childrenTy (pi P) I Ah Bt src h (inductiveTy I Ah Bt src h)).1 z.1).val _ _ hvg
  have hpD := P.pairOf_D hp₁D hvgD hp
  obtain ⟨vn, hvn, -⟩ := P.pairOf_exists hvaD hvgD
  obtain ⟨out, hout, -⟩ := P.pairOf_exists hp₀D (P.pairOf_D hvaD hvgD hvn)
  have h1 : A.app c₁ p p₀ :=
    (hc₁ hpD).mpr ⟨p₁, P.fst_pair hp₁D hvgD hp, P.fst_pair hp₀D hvaD hp₁'⟩
  have h3 : A.app c₃ p vn :=
    (hc₃ hpD).mpr ⟨va, vg, (hc₂ hpD).mpr ⟨p₁, P.fst_pair hp₁D hvgD hp,
      P.snd_pair hp₀D hvaD hp₁'⟩, P.snd_pair hp₁D hvgD hp, hvn⟩
  exact ⟨out, (hc hpD).mpr ⟨p₀, vn, h1, h3, hout⟩, p₀, vn, hp₀,
    treeRealizes_node I Ah Bt src h z hva hvg hvn, hout⟩

/-- **The generic constructor.** -/
def supHom : TrackedMap ((assemblyCwF P).argCtx (pi P) I Ah Bt src h (inductiveTy I Ah Bt src h))
    ((assemblyCwF P).ext ((assemblyCwF P).ext Γ I) (inductiveTy I Ah Bt src h)) :=
  ⟨supFun I Ah Bt src h, supFun_tracked I Ah Bt src h⟩

section Node

variable {γ : Γ.X} {i : (I.1 γ).X} {a : (Ah.1 ⟨γ, i⟩).X}
  {f : (b : (Bt.1 ⟨⟨γ, i⟩, a⟩).X) → Tree (fun i => Ah.1 ⟨γ, i⟩) (fun i a => Bt.1 ⟨⟨γ, i⟩, a⟩)
    (childIndexAt I Ah Bt src h γ) (childIndexAt I Ah Bt src h γ i a b)}

/-- The children of a realised node, as elements of the family. -/
def nodeChildren (ht : ∃ v, TreeRealizes (fun i => Ah.1 ⟨γ, i⟩) (fun i a => Bt.1 ⟨⟨γ, i⟩, a⟩)
      (childIndexAt I Ah Bt src h γ) i (.sup a f) v) (b : (Bt.1 ⟨⟨γ, i⟩, a⟩).X) :
    (childFamily I Ah Bt src h ⟨⟨γ, i⟩, a⟩ b).X :=
  ⟨f b, by
    obtain ⟨-, vk, -, -, hch⟩ := children_realised I Ah Bt src h ht
    obtain ⟨vb, hvb⟩ := (Bt.1 ⟨⟨γ, i⟩, a⟩).total b
    obtain ⟨w, -, hw⟩ := hch b vb hvb
    exact ⟨w, hw⟩⟩

theorem nodeChildren_tracked (ht : ∃ v, TreeRealizes (fun i => Ah.1 ⟨γ, i⟩) (fun i a => Bt.1 ⟨⟨γ, i⟩, a⟩)
      (childIndexAt I Ah Bt src h γ) i (.sup a f) v) :
    Tracked (Bt.1 ⟨⟨γ, i⟩, a⟩) (childFamily I Ah Bt src h ⟨⟨γ, i⟩, a⟩)
      (nodeChildren I Ah Bt src h ht) := by
  obtain ⟨-, vk, -, hk, hch⟩ := children_realised I Ah Bt src h ht
  exact ⟨vk, hk, fun b vb hb => hch b vb hb⟩

/-- The argument of the generic constructor that builds a realised node. -/
def nodeArg (ht : ∃ v, TreeRealizes (fun i => Ah.1 ⟨γ, i⟩) (fun i a => Bt.1 ⟨⟨γ, i⟩, a⟩)
      (childIndexAt I Ah Bt src h γ) i (.sup a f) v) :
    ((assemblyCwF P).argCtx (pi P) I Ah Bt src h (inductiveTy I Ah Bt src h)).X :=
  ⟨⟨⟨γ, i⟩, a⟩, piMk (max 1 (max ℓA ℓB)) (Nat.ne_of_gt (Nat.le_max_left 1 _)) (X := Bt.1 ⟨⟨γ, i⟩, a⟩)
    (Y := childFamily I Ah Bt src h ⟨⟨γ, i⟩, a⟩) _ (nodeChildren_tracked I Ah Bt src h ht)⟩

theorem supFun_nodeArg (ht : ∃ v, TreeRealizes (fun i => Ah.1 ⟨γ, i⟩) (fun i a => Bt.1 ⟨⟨γ, i⟩, a⟩)
      (childIndexAt I Ah Bt src h γ) i (.sup a f) v) :
    supFun I Ah Bt src h (nodeArg I Ah Bt src h ht) = ⟨⟨γ, i⟩, ⟨.sup a f, ht⟩⟩ := by
  simp only [supFun, nodeArg, piFun_piMk]
  rfl

theorem childHom_nodeArg (ht : ∃ v, TreeRealizes (fun i => Ah.1 ⟨γ, i⟩) (fun i a => Bt.1 ⟨⟨γ, i⟩, a⟩)
      (childIndexAt I Ah Bt src h γ) i (.sup a f) v) (b : (Bt.1 ⟨⟨γ, i⟩, a⟩).X) :
    ((assemblyCwF P).childHom (pi P) I Ah Bt src h (inductiveTy I Ah Bt src h)).f
        ⟨nodeArg I Ah Bt src h ht, b⟩ =
      ⟨⟨γ, childIndexAt I Ah Bt src h γ i a b⟩, nodeChildren I Ah Bt src h ht b⟩ :=
  (childHom_f I Ah Bt src h (k := max 1 (max ℓA ℓB)) (Nat.ne_of_gt (Nat.le_max_left 1 _)) (inductiveTy I Ah Bt src h)
    (nodeArg I Ah Bt src h ht) b).trans
    (Sigma.ext rfl (heq_of_eq (congrFun (piFun_piMk (max 1 (max ℓA ℓB)) _ _ _
      (nodeChildren_tracked I Ah Bt src h ht)) b)))

end Node

/-! ## Induction -/

section Ind

variable (Q : Ty 0 (extAssembly (extAssembly Γ I) (inductiveTy I Ah Bt src h)))
  (m : (assemblyCwF P).Tm 0 ((assemblyCwF P).ext ((assemblyCwF P).argCtx (pi P) I Ah Bt src h (inductiveTy I Ah Bt src h))
    ((pi P).piProp ((assemblyCwF P).positionTy (pi P) I Ah Bt src h (inductiveTy I Ah Bt src h))
      ((assemblyCwF P).subTy ((assemblyCwF P).childHom (pi P) I Ah Bt src h (inductiveTy I Ah Bt src h)) Q))))
  (hm : (assemblyCwF P).tp m = (assemblyCwF P).subTy ((assemblyCat P).comp ((assemblyCwF P).p _) (supHom I Ah Bt src h)) Q)

include m hm in
/-- **Induction**: every realised tree satisfies `Q`. -/
theorem ind_nonempty (γ : Γ.X) : ∀ (i : (I.1 γ).X) (t : Tree (fun i => Ah.1 ⟨γ, i⟩)
    (fun i a => Bt.1 ⟨⟨γ, i⟩, a⟩) (childIndexAt I Ah Bt src h γ) i)
    (ht : ∃ v, TreeRealizes (fun i => Ah.1 ⟨γ, i⟩) (fun i a => Bt.1 ⟨⟨γ, i⟩, a⟩)
      (childIndexAt I Ah Bt src h γ) i t v),
    Nonempty (Q.1 ⟨⟨γ, i⟩, ⟨t, ht⟩⟩).X := by
  intro i t
  induction t with
  | sup a f ih =>
    intro ht
    let z := nodeArg I Ah Bt src h ht
    have hch : ∀ b, Nonempty (Q.1 (((assemblyCwF P).childHom (pi P) I Ah Bt src h
        (inductiveTy I Ah Bt src h)).f ⟨z, b⟩)).X := fun b => by
      rw [childHom_nodeArg I Ah Bt src h ht b]
      exact ih b _
    let w : (((pi P).piProp ((assemblyCwF P).positionTy (pi P) I Ah Bt src h (inductiveTy I Ah Bt src h))
      ((assemblyCwF P).subTy ((assemblyCwF P).childHom (pi P) I Ah Bt src h (inductiveTy I Ah Bt src h)) Q)).1 z).X :=
      ⟨⟨hch⟩⟩
    have e := supFun_nodeArg I Ah Bt src h ht
    have x := castCarrier hm ⟨z, w⟩ (m.sec ⟨z, w⟩)
    change (Q.1 (supFun I Ah Bt src h z)).X at x
    rw [e] at x
    exact ⟨x⟩

/-- The sections of induction. -/
def inductionTm : (assemblyCwF P).Tm 0 ((assemblyCwF P).ext ((assemblyCwF P).ext Γ I) (inductiveTy I Ah Bt src h)) :=
  ⟨Q, fun y => nablaElem (Q.2 rfl y) (ind_nonempty I Ah Bt src h Q m hm y.1.1 y.1.2 y.2.1 y.2.2),
    Tracked.toNablaLike (fun y q a ha => nabla_R (Q.2 rfl y) q a ha) _⟩

end Ind

end Sup

end Realizability
