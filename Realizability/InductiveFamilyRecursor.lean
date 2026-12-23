/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Realizability.InductiveFamily

/-!
# The recursor of inductive families of assemblies

The recursor into a family of positive level is defined by recursion on the tree. A value `r` that realizes it is found from the
realizer of the algebra by a fixed point in the partial combinatory algebra (`IsRecRealizer`, `isRecRealizer_exists`): applied to
a realizer of a node, `r` returns what the algebra returns at the shape and at the function that applies `r` to the children.
That `r` sends every realizer of a tree to a realizer of the value at the tree is shown by induction on the realizers
(`node_step`).
-/

namespace Realizability

open Cwf ApplicativeStructure

universe u w

variable {A : ApplicativeStructure.{u}} {P : A.PCA}

/-! ## The fold functional -/

variable (P)

/-- The realizer of the child at position `vb` (variable `0`) of the node realised by `p`
(variable `1`), applied to `self` (variable `2`). -/
def recChildBody (rs : A.V) : PCA.Exp A 3 :=
  .app (.var 2) (P.pairExp (P.pairExp (P.fstExp (P.fstExp (.var 1)))
      (.app (.const rs) (P.pairExp (P.pairExp (P.fstExp (.var 1)) (P.fstExp (P.sndExp (.var 1)))) (.var 0))))
    (.app (P.sndExp (P.sndExp (.var 1))) (.var 0)))

/-- The algebra applied to the shape and the folded children of the node `p` (variable `0`),
with `self` (variable `1`). -/
def recBody (ra rs : A.V) : PCA.Exp A 2 :=
  .app (.const ra) (P.pairExp (P.pairExp (P.fstExp (.var 0)) (P.fstExp (P.sndExp (.var 0))))
    (P.abs (recChildBody P rs)))

theorem recChildBody_consts {rs : A.V} (hrs : P.D rs) : (recChildBody P rs).ConstsIn P.D := by
  simp [recChildBody, PCA.Exp.ConstsIn, P.pr_D, P.fst_D, P.snd_D, hrs]

theorem recBody_consts {ra rs : A.V} (hra : P.D ra) (hrs : P.D rs) :
    (recBody P ra rs).ConstsIn P.D := by
  refine ⟨hra, ?_, P.abs_consts _ (recChildBody_consts P hrs)⟩
  simp [PCA.Exp.ConstsIn, P.pr_D, P.fst_D, P.snd_D]

variable {P}

/-- `r` is a fixed point of the fold functional for the trackers `ra`, `rs`. -/
def IsRecRealizer (P : A.PCA) (ra rs r : A.V) : Prop :=
  ∃ F, (P.abs (P.abs (recBody P ra rs))).Ev Fin.elim0 F ∧ P.D F ∧ P.D r ∧
    ∀ {p v : A.V}, P.D p → (A.app r p v ↔ ∃ G, A.app F r G ∧ A.app G p v)

theorem isRecRealizer_exists {ra rs : A.V} (hra : P.D ra) (hrs : P.D rs) : ∃ r, IsRecRealizer P ra rs r := by
  have hρ : ∀ i : Fin 0, P.D (Fin.elim0 i) := fun i => i.elim0
  obtain ⟨F, hF, hFD, -⟩ := P.abs_spec (n := 0) (P.abs (recBody P ra rs))
    (P.abs_consts _ (recBody_consts P hra hrs)) Fin.elim0 hρ
  obtain ⟨r, hrD, hr⟩ := P.fixpoint hFD
  exact ⟨r, F, hF, hFD, hrD, fun hp => hr hp⟩

/-- **The step of a fold tracker**: `r · p ≃ (body of `recBody` at `p`, `r`)`. -/
theorem isRecRealizer_app {ra rs r : A.V} (hra : P.D ra) (hrs : P.D rs) (hr : IsRecRealizer P ra rs r)
    {p v : A.V} (hp : P.D p) :
    A.app r p v ↔ (recBody P ra rs).Ev (PCA.cons p (PCA.cons r Fin.elim0)) v := by
  have hρ : ∀ i : Fin 0, P.D (Fin.elim0 i) := fun i => i.elim0
  obtain ⟨F, hF, hFD, hrD, hfix⟩ := hr
  obtain ⟨F', hF', -, hF'spec⟩ := P.abs_spec (n := 0) (P.abs (recBody P ra rs))
    (P.abs_consts _ (recBody_consts P hra hrs)) Fin.elim0 hρ
  cases P.ev_det _ hF hF'
  obtain ⟨G, hG, -, hGspec⟩ := P.abs_spec (n := 1) (recBody P ra rs) (recBody_consts P hra hrs)
    (PCA.cons r Fin.elim0) (P.cons_D hrD hρ)
  rw [hfix hp]
  constructor
  · rintro ⟨G', hG', hv⟩
    cases P.ev_det _ ((hF'spec hrD).mp hG') hG
    exact (hGspec hp).mp hv
  · intro hv
    exact ⟨G, (hF'spec hrD).mpr hG, (hGspec hp).mpr hv⟩

/-! ## The recursor at a positive level -/

section FoldS

variable {ℓI ℓA ℓB : Nat} {Γ : Assembly.{u, w} P} (I : Ty ℓI Γ) (Ah : Ty ℓA (extAssembly Γ I))
  (Bt : Ty ℓB (extAssembly (extAssembly Γ I) Ah)) (src : Tm ℓI (extAssembly (extAssembly (extAssembly Γ I) Ah) Bt))
  (h : (assemblyCwF P).tp src = (assemblyCwF P).subTy ((assemblyCwF P).positionProj I Ah Bt) I)
  {n : Nat} (X : Ty (n + 1) (extAssembly Γ I))
  (alg : (assemblyCwF P).Tm (n + 1) ((assemblyCwF P).argCtx (pi P) I Ah Bt src h X))
  (ha : (assemblyCwF P).tp alg =
    (assemblyCwF P).subTy ((assemblyCat P).comp ((assemblyCwF P).p ((assemblyCwF P).childrenTy (pi P) I Ah Bt src h X))
      ((assemblyCwF P).p Ah)) X)

/-- `r` is a fold tracker: a fixed point of the fold functional for trackers of the algebra and
of `src`. -/
def IsFold (r : A.V) : Prop :=
  ∃ ra rs, P.D ra ∧ P.D rs ∧
    (∀ z e, ((assemblyCwF P).argCtx (pi P) I Ah Bt src h X).R z e →
      ∃ b, A.app ra e b ∧ (alg.ty.1 z).R (alg.sec z) b) ∧
    (∀ y e, ((assemblyCwF P).ext ((assemblyCwF P).ext ((assemblyCwF P).ext Γ I) Ah) Bt).R y e →
      ∃ b, A.app rs e b ∧ (src.ty.1 y).R (src.sec y) b) ∧
    IsRecRealizer P ra rs r

theorem isFold_exists : ∃ r, IsFold I Ah Bt src h X alg r := by
  obtain ⟨ra, hraD, hra⟩ := alg.tracked
  obtain ⟨rs, hrsD, hrs⟩ := src.tracked
  obtain ⟨r, hr⟩ := isRecRealizer_exists hraD hrsD
  exact ⟨r, ra, rs, hraD, hrsD, hra, hrs, hr⟩

/-- The invariant of the recursion: every fold tracker applied to every realizer of the tree
returns a realizer of the value. -/
def FoldInvariant (γ : Γ.X) (i : (I.1 γ).X)
    (t : Tree (fun i => Ah.1 ⟨γ, i⟩) (fun i a => Bt.1 ⟨⟨γ, i⟩, a⟩) (childIndexAt I Ah Bt src h γ) i)
    (ht : ∃ v, TreeRealizes (fun i => Ah.1 ⟨γ, i⟩) (fun i a => Bt.1 ⟨⟨γ, i⟩, a⟩)
      (childIndexAt I Ah Bt src h γ) i t v) (x : (X.1 ⟨γ, i⟩).X) : Prop :=
  ∀ r, IsFold I Ah Bt src h X alg r → ∀ p,
    ((assemblyCwF P).ext ((assemblyCwF P).ext Γ I) (inductiveTy I Ah Bt src h)).R ⟨⟨γ, i⟩, ⟨t, ht⟩⟩ p →
      ∃ v, A.app r p v ∧ (X.1 ⟨γ, i⟩).R x v

/-- **The step at a node**: the children are tracked, and a fold tracker computes the value of
the algebra at the node. -/
theorem node_step {r : A.V} (hr : IsFold I Ah Bt src h X alg r) {γ : Γ.X} {i : (I.1 γ).X}
    {a : (Ah.1 ⟨γ, i⟩).X}
    {f : (b : (Bt.1 ⟨⟨γ, i⟩, a⟩).X) → Tree (fun i => Ah.1 ⟨γ, i⟩) (fun i a => Bt.1 ⟨⟨γ, i⟩, a⟩)
      (childIndexAt I Ah Bt src h γ) (childIndexAt I Ah Bt src h γ i a b)}
    (ht : ∃ v, TreeRealizes (fun i => Ah.1 ⟨γ, i⟩) (fun i a => Bt.1 ⟨⟨γ, i⟩, a⟩)
      (childIndexAt I Ah Bt src h γ) i (.sup a f) v)
    (res : (b : (Bt.1 ⟨⟨γ, i⟩, a⟩).X) → (X.1 ⟨γ, childIndexAt I Ah Bt src h γ i a b⟩).X)
    (hres : ∀ b hb, FoldInvariant I Ah Bt src h X alg γ (childIndexAt I Ah Bt src h γ i a b) (f b) hb (res b))
    {p : A.V}
    (hp : ((assemblyCwF P).ext ((assemblyCwF P).ext Γ I) (inductiveTy I Ah Bt src h)).R ⟨⟨γ, i⟩, ⟨.sup a f, ht⟩⟩ p) :
    (∃ cval, P.D cval ∧ ∀ b vb, (Bt.1 ⟨⟨γ, i⟩, a⟩).R b vb →
      ∃ w, A.app cval vb w ∧ (X.1 ⟨γ, childIndexAt I Ah Bt src h γ i a b⟩).R (res b) w) ∧
    ∀ (tracked : Tracked (Bt.1 ⟨⟨γ, i⟩, a⟩) (fun b => X.1 ⟨γ, childIndexAt I Ah Bt src h γ i a b⟩) res),
      ∃ v, A.app r p v ∧ (X.1 ⟨γ, i⟩).R
        (castCarrier ha ⟨⟨⟨γ, i⟩, a⟩, ⟨res, tracked⟩⟩ (alg.sec ⟨⟨⟨γ, i⟩, a⟩, ⟨res, tracked⟩⟩)) v := by
  obtain ⟨ra, rs, hraD, hrsD, hra, hrs, hFT⟩ := hr
  have hFT2 := hFT
  obtain ⟨-, -, -, hrD, -⟩ := hFT2
  obtain ⟨d, vt, hd, hvt, hdvt⟩ := hp
  obtain ⟨dγ, di, hdγ, hdi, hdd⟩ := hd
  cases hvt with
  | sup ha1 hk hex hch hvavk =>
  rename_i va vk
  have hdγD := Γ.val _ _ hdγ
  have hdiD := (I.1 γ).val _ _ hdi
  have hdD := P.pairOf_D hdγD hdiD hdd
  have hvaD := (Ah.1 ⟨γ, i⟩).val _ _ ha1
  have hvtD := P.pairOf_D hvaD hk hvavk
  have hpD := P.pairOf_D hdD hvtD hdvt
  have hρ : ∀ j : Fin 0, P.D (Fin.elim0 j) := fun j => j.elim0
  have hρ2 := P.cons_D hpD (P.cons_D hrD hρ)
  obtain ⟨cval, hcvalEv, hcvalD, hcval⟩ := P.abs_spec (n := 2) (recChildBody P rs)
    (recChildBody_consts P hrsD) (PCA.cons p (PCA.cons r Fin.elim0)) hρ2
  have hpd : A.app P.fst p d := P.fst_pair hdD hvtD hdvt
  have hpvt : A.app P.snd p vt := P.snd_pair hdD hvtD hdvt
  have hvtva : A.app P.fst vt va := P.fst_pair hvaD hk hvavk
  have hvtvk : A.app P.snd vt vk := P.snd_pair hvaD hk hvavk
  have hddγ : A.app P.fst d dγ := P.fst_pair hdγD hdiD hdd
  obtain ⟨dva, hdva, -⟩ := P.pairOf_exists hdD hvaD
  have hdvaD := P.pairOf_D hdD hvaD hdva
  have hchR : ∀ b vb, (Bt.1 ⟨⟨γ, i⟩, a⟩).R b vb →
      ∃ w, A.app cval vb w ∧ (X.1 ⟨γ, childIndexAt I Ah Bt src h γ i a b⟩).R (res b) w := by
    intro b vb hb
    have hvbD := (Bt.1 ⟨⟨γ, i⟩, a⟩).val _ _ hb
    obtain ⟨posR, hposR, -⟩ := P.pairOf_exists hdvaD hvbD
    obtain ⟨diA, hdiA, hdiB⟩ := hrs ⟨⟨⟨γ, i⟩, a⟩, b⟩ posR ⟨dva, vb, ⟨d, va,
      ⟨dγ, di, hdγ, hdi, hdd⟩, ha1, hdva⟩, hb, hposR⟩
    have hdiC := (castCarrier_R h _ _ diA).mpr hdiB
    have hdiAD := (I.1 γ).val _ _ hdiC
    obtain ⟨ctx, hctx, -⟩ := P.pairOf_exists hdγD hdiAD
    obtain ⟨wb, hwb⟩ := hex b vb hb
    have hwbR := hch b vb hb wb hwb
    obtain ⟨childR, hchildR, -⟩ :=
      P.pairOf_exists (P.pairOf_D hdγD hdiAD hctx) (TreeRealizes.val _ _ _ hwbR)
    obtain ⟨w, hw, hwR⟩ := hres b ⟨wb, hwbR⟩ r ⟨ra, rs, hraD, hrsD, hra, hrs, hFT⟩ childR
      ⟨ctx, wb, ⟨dγ, diA, hdγ, hdiC, hctx⟩, hwbR, hchildR⟩
    refine ⟨w, (hcval hvbD).mpr ?_, hwR⟩
    exact PCA.ev_app (PCA.ev_var (ρ := PCA.cons vb (PCA.cons p (PCA.cons r Fin.elim0))) 2)
      (P.ev_pr (P.ev_pr (P.ev_fst (P.ev_fst (PCA.ev_var 1) hpd) hddγ)
        (PCA.ev_app (PCA.ev_const rs) (P.ev_pr (P.ev_pr (P.ev_fst (PCA.ev_var 1) hpd)
          (P.ev_fst (P.ev_snd (PCA.ev_var 1) hpvt) hvtva) hdva) (PCA.ev_var 0) hposR) hdiA) hctx)
        (PCA.ev_app (P.ev_snd (P.ev_snd (PCA.ev_var 1) hpvt) hvtvk) (PCA.ev_var 0) hwb) hchildR) hw
  refine ⟨⟨cval, hcvalD, hchR⟩, fun tracked => ?_⟩
  obtain ⟨arg, harg, -⟩ := P.pairOf_exists hdvaD hcvalD
  obtain ⟨v, hv, hvR⟩ := hra ⟨⟨⟨γ, i⟩, a⟩, ⟨res, tracked⟩⟩ arg
    ⟨dva, cval, ⟨d, va, ⟨dγ, di, hdγ, hdi, hdd⟩, ha1, hdva⟩, ⟨hcvalD, hchR⟩, harg⟩
  refine ⟨v, (isRecRealizer_app hraD hrsD hFT hpD).mpr ?_, (castCarrier_R ha _ _ v).mpr hvR⟩
  exact PCA.ev_app (PCA.ev_const ra) (P.ev_pr (P.ev_pr (P.ev_fst (PCA.ev_var 0) hpd)
    (P.ev_fst (P.ev_snd (PCA.ev_var 0) hpvt) hvtva) hdva) hcvalEv harg) hv

/-- **The recursion on trees**, with the invariant. -/
def foldRec (γ : Γ.X) : (i : (I.1 γ).X) →
    (t : Tree (fun i => Ah.1 ⟨γ, i⟩) (fun i a => Bt.1 ⟨⟨γ, i⟩, a⟩) (childIndexAt I Ah Bt src h γ) i) →
    (ht : ∃ v, TreeRealizes (fun i => Ah.1 ⟨γ, i⟩) (fun i a => Bt.1 ⟨⟨γ, i⟩, a⟩)
      (childIndexAt I Ah Bt src h γ) i t v) →
    {x : (X.1 ⟨γ, i⟩).X // FoldInvariant I Ah Bt src h X alg γ i t ht x}
  | i, .sup a f, ht =>
    let ch := fun b => foldRec γ (childIndexAt I Ah Bt src h γ i a b) (f b)
      (nodeChildren I Ah Bt src h ht b).2
    have tracked : Tracked (Bt.1 ⟨⟨γ, i⟩, a⟩) (fun b => X.1 ⟨γ, childIndexAt I Ah Bt src h γ i a b⟩)
        (fun b => (ch b).1) := by
      obtain ⟨r, hr⟩ := isFold_exists I Ah Bt src h X alg
      obtain ⟨p, hp⟩ := ((assemblyCwF P).ext ((assemblyCwF P).ext Γ I) (inductiveTy I Ah Bt src h)).total
        ⟨⟨γ, i⟩, ⟨.sup a f, ht⟩⟩
      obtain ⟨cval, hD, hc⟩ := (node_step I Ah Bt src h X alg ha hr ht (fun b => (ch b).1)
        (fun b _ => (ch b).2) hp).1
      exact ⟨cval, hD, hc⟩
    ⟨castCarrier ha ⟨⟨⟨γ, i⟩, a⟩, ⟨fun b => (ch b).1, tracked⟩⟩ (alg.sec ⟨⟨⟨γ, i⟩, a⟩, ⟨fun b => (ch b).1, tracked⟩⟩),
      fun r hr p hp => (node_step I Ah Bt src h X alg ha hr ht (fun b => (ch b).1)
        (fun b _ => (ch b).2) hp).2 tracked⟩

/-- **The recursor at a positive level.** -/
def foldPositive : (assemblyCwF P).Tm (n + 1) ((assemblyCwF P).ext ((assemblyCwF P).ext Γ I) (inductiveTy I Ah Bt src h)) :=
  ⟨(assemblyCwF P).subTy ((assemblyCwF P).p (inductiveTy I Ah Bt src h)) X,
    fun y => (foldRec I Ah Bt src h X alg ha y.1.1 y.1.2 y.2.1 y.2.2).1, by
    obtain ⟨r, hr⟩ := isFold_exists I Ah Bt src h X alg
    have hr2 := hr
    obtain ⟨_, _, _, _, _, _, _, _, _, hrD, _⟩ := hr2
    exact ⟨r, hrD, fun y p hp => (foldRec I Ah Bt src h X alg ha y.1.1 y.1.2 y.2.1 y.2.2).2 r hr p hp⟩⟩

end FoldS

/-! ## The recursor at level `0` -/

section Fold0

variable {ℓI ℓA ℓB : Nat} {Γ : Assembly.{u, w} P} (I : Ty ℓI Γ) (Ah : Ty ℓA (extAssembly Γ I))
  (Bt : Ty ℓB (extAssembly (extAssembly Γ I) Ah)) (src : Tm ℓI (extAssembly (extAssembly (extAssembly Γ I) Ah) Bt))
  (h : (assemblyCwF P).tp src = (assemblyCwF P).subTy ((assemblyCwF P).positionProj I Ah Bt) I)
  (X : Ty 0 (extAssembly Γ I))
  (alg : (assemblyCwF P).Tm 0 ((assemblyCwF P).argCtx (pi P) I Ah Bt src h X))
  (ha : (assemblyCwF P).tp alg =
    (assemblyCwF P).subTy ((assemblyCat P).comp ((assemblyCwF P).p ((assemblyCwF P).childrenTy (pi P) I Ah Bt src h X))
      ((assemblyCwF P).p Ah)) X)

include alg ha in
/-- At level `0` the recursor is induction: every realised tree has a value. -/
theorem foldProposition_nonempty (γ : Γ.X) : ∀ (i : (I.1 γ).X) (t : Tree (fun i => Ah.1 ⟨γ, i⟩)
    (fun i a => Bt.1 ⟨⟨γ, i⟩, a⟩) (childIndexAt I Ah Bt src h γ) i)
    (_ : ∃ v, TreeRealizes (fun i => Ah.1 ⟨γ, i⟩) (fun i a => Bt.1 ⟨⟨γ, i⟩, a⟩)
      (childIndexAt I Ah Bt src h γ) i t v),
    Nonempty (X.1 ⟨γ, i⟩).X := by
  intro i t
  induction t with
  | @sup i a f ih =>
    intro ht
    have hch : ∀ b, Nonempty (((assemblyCwF P).subTy ((assemblyCwF P).childIndexHom I Ah Bt src h) X).1
        ⟨⟨⟨γ, i⟩, a⟩, b⟩).X := fun b => ih b (nodeChildren I Ah Bt src h ht b).2
    let z : ((assemblyCwF P).argCtx (pi P) I Ah Bt src h X).X := ⟨⟨⟨γ, i⟩, a⟩, ⟨⟨hch⟩⟩⟩
    exact ⟨castCarrier ha z (alg.sec z)⟩

/-- **The recursor at level `0`.** -/
def foldProposition : (assemblyCwF P).Tm 0 ((assemblyCwF P).ext ((assemblyCwF P).ext Γ I) (inductiveTy I Ah Bt src h)) :=
  ⟨(assemblyCwF P).subTy ((assemblyCwF P).p (inductiveTy I Ah Bt src h)) X,
    fun (y : ((assemblyCwF P).ext ((assemblyCwF P).ext Γ I) (inductiveTy I Ah Bt src h)).X) => nablaElem (X.2 rfl y.1)
      (foldProposition_nonempty I Ah Bt src h X alg ha y.1.1 y.1.2 y.2.1 y.2.2),
    Tracked.toNablaLike (fun (y : ((assemblyCwF P).ext ((assemblyCwF P).ext Γ I) (inductiveTy I Ah Bt src h)).X) x a hD =>
      nabla_R (X.2 rfl y.1) x a hD) _⟩

end Fold0

end Realizability
