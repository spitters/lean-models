/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Sheaf.PresheafUniverseIdentity

/-!
# The universe of presheaves is closed under dependent products

Let the preorder be small: `K = BasePreorder.lift K₀`, so that the stages below a stage form a small setoid, with a code
(`stageCode`). The code `Tm.codePi a b` has at `(p, γ)` and `q ≤ p` the code of the natural functions at `q`: a `sigma` code
of a `pi` code over the stages `s ≤ q` and the elements of `a` at `s` (`fnCode`), and of a `pi` code of identity codes that
states naturality (`natCode`). A function is restricted by evaluating it at the corresponding arguments of the larger stage
(`fnRes`), and this preserves naturality (`fnRes_nat`).

* `ElCode.codePiIso`: the decoding of `Tm.codePi a b` is isomorphic to the dependent product `Ty.pi (ElCode a) (ElCode b)`.

The stages must be small: a `pi` code quantifies over a code, and the stages below `q` have a code only when they form a type
of the level of the codes.
-/

set_option autoImplicit false

universe u

namespace Sheaf

open Sheaf.Setoid (Proof SmallSetoid CodedSetoid CodedSetoid.carrier CodedSetoid.code)
open Sheaf.Code

/-- A preorder of `Type u` lifted to `Type (u + 1)`. -/
def BasePreorder.lift (K₀ : BasePreorder.{u}) : BasePreorder.{u + 1} where
  P := ULift.{u + 1} K₀.P
  le := fun q p => K₀.le q.down p.down
  refl := fun p => K₀.refl p.down
  trans := fun h h' => K₀.trans h h'

variable {K₀ : BasePreorder.{u}}

/-- The stages below a stage, as a small setoid with equality. -/
abbrev below (q : (BasePreorder.lift K₀).P) : SmallSetoid.{u} := SmallSetoid.ofEq {s : K₀.P // K₀.le s q.down}

/-- The code of the stages below a stage. -/
abbrev stageCode (q : (BasePreorder.lift K₀).P) : Code (below q).carrier := Code.embed (below q)

/-- A stage below `q`, as a stage. -/
abbrev up {q : (BasePreorder.lift K₀).P} (s : (below q).carrier) : (BasePreorder.lift K₀).P := ⟨s.1⟩

/-- Its arrow. -/
abbrev upLe {q : (BasePreorder.lift K₀).P} (s : (below q).carrier) : (BasePreorder.lift K₀).le (up s) q := s.2

/-- The relation of the stage code is equality. -/
theorem stageCode_rel {q : (BasePreorder.lift K₀).P} {s t : (below q).carrier} :
    (stageCode q).rel (stageCode q) s t ↔ s = t :=
  ⟨fun ⟨_, e⟩ => e, fun e => ⟨rfl, e⟩⟩

/-- Pairs of stages `t ≤ s ≤ q`, as a small setoid with equality. -/
abbrev below2 (q : (BasePreorder.lift K₀).P) : SmallSetoid.{u} :=
  SmallSetoid.ofEq {stable : K₀.P × K₀.P // K₀.le stable.2 stable.1 ∧ K₀.le stable.1 q.down}

/-- The code of the pairs of stages. -/
abbrev stagePairCode (q : (BasePreorder.lift K₀).P) : Code (below2 q).carrier := Code.embed (below2 q)

/-- The larger stage of a pair. -/
abbrev fstStage {q : (BasePreorder.lift K₀).P} (n : (below2 q).carrier) : (below q).carrier :=
  ⟨n.1.1, n.2.2⟩

/-- The smaller stage of a pair. -/
abbrev sndStage {q : (BasePreorder.lift K₀).P} (n : (below2 q).carrier) : (below q).carrier :=
  ⟨n.1.2, K₀.trans n.2.1 n.2.2⟩

theorem stagePairCode_rel {q : (BasePreorder.lift K₀).P} {s t : (below2 q).carrier} :
    (stagePairCode q).rel (stagePairCode q) s t ↔ s = t :=
  ⟨fun ⟨_, e⟩ => e, fun e => ⟨rfl, e⟩⟩

variable {Γ : Ctx (BasePreorder.lift K₀)}

/-- The restriction of `γ` to a stage below its own. -/
abbrev Ctx.at (Γ : Ctx (BasePreorder.lift K₀)) {q : (BasePreorder.lift K₀).P} (γ : Γ.V q) (s : (below q).carrier) :
    Γ.V (up s) :=
  Γ.res (upLe s) γ

/-- Restrictions to the same stage of related elements are related. -/
theorem Ctx.at_R {q : (BasePreorder.lift K₀).P} {γ₁ γ₂ : Γ.V q} (e : Γ.R ((BasePreorder.lift K₀).refl q) γ₁ γ₂)
    (s : (below q).carrier) : Γ.R ((BasePreorder.lift K₀).refl (up s)) (Γ.at γ₁ s) (Γ.at γ₂ s) :=
  Γ.R_func (Γ.res_R (upLe s) γ₁) (Γ.R_trans e (Γ.res_R (upLe s) γ₂))

/-- The arrow between the two stages of a pair. -/
abbrev le2 {q : (BasePreorder.lift K₀).P} (n : (below2 q).carrier) :
    (BasePreorder.lift K₀).le (up (sndStage n)) (up (fstStage n)) :=
  n.2.1

/-- The edge between the restrictions of `γ` to the two stages of a pair. -/
theorem Ctx.at2 {q : (BasePreorder.lift K₀).P} (γ : Γ.V q) (n : (below2 q).carrier) :
    Γ.R (le2 n) (Γ.at γ (fstStage n)) (Γ.at γ (sndStage n)) :=
  resEdge (upLe (fstStage n)) (le2 n) γ

section Codes

variable (a : Tm Γ (Ty.U Γ)) (b : Tm (ext Γ (ElCode a)) (Ty.U (ext Γ (ElCode a))))

/-- The carrier of the domain code. -/
abbrev DomCar {q : (BasePreorder.lift K₀).P} (γ : Γ.V q) : Type u :=
  (s : (below q).carrier) × (_ : PLift ((stageCode q).rel (stageCode q) s s)) ×
    (a.cd (up s) (Γ.at γ s)).carrier

/-- The domain of the Kripke functions at `(q, γ)`: a stage `s ≤ q` and an element of `a` at
`(s, γ_s)`. -/
noncomputable def domCode {q : (BasePreorder.lift K₀).P} (γ : Γ.V q) : Code (DomCar a γ) :=
  Code.sigma (fun s => (stageCode q).rel (stageCode q) s s) (stageCode q)
    (fun s _ => (a.cd (up s) (Γ.at γ s)).code)

/-- The element of the decoding of `a` named by an element of the domain. -/
abbrev domEl {q : (BasePreorder.lift K₀).P} {γ : Γ.V q} (t : DomCar a γ)
    (dt : (domCode a γ).rel (domCode a γ) t t) : (ElCode a).V (up t.1) (Γ.at γ t.1) :=
  ⟨⟨t.2.2, dt.2⟩⟩

/-- Domain codes at related elements of the context are equal. -/
theorem domCode_eq {q : (BasePreorder.lift K₀).P} {γ₁ γ₂ : Γ.V q}
    (e : Γ.R ((BasePreorder.lift K₀).refl q) γ₁ γ₂) : (domCode a γ₁).eq (domCode a γ₂) :=
  ⟨rfl, fun _ => Iff.rfl, fun _ => Iff.rfl,
    fun s s' _ _ hs => by
      cases (stageCode_rel.mp hs)
      exact (a.R (Γ.at_R e s)).1 (up s) ((BasePreorder.lift K₀).refl _),
    fun s d => ⟨s, d, ⟨rfl, rfl⟩⟩, fun s d => ⟨s, d, ⟨rfl, rfl⟩⟩⟩

/-- The domain predicate of the domain code. -/
abbrev Dd {q : (BasePreorder.lift K₀).P} (γ : Γ.V q) (t : DomCar a γ) : Prop := (domCode a γ).rel (domCode a γ) t t

/-- The carrier of the function code. -/
abbrev FnCar {q : (BasePreorder.lift K₀).P} (γ : Γ.V q) : Type u :=
  (t : DomCar a γ) → (dt : Dd a γ t) → (b.cd (up t.1) ⟨Γ.at γ t.1, domEl a t dt⟩).carrier

/-- The Kripke functions at `(q, γ)`, without naturality: a `pi` code over the domain. -/
noncomputable def fnCode {q : (BasePreorder.lift K₀).P} (γ : Γ.V q) : Code (FnCar a b γ) :=
  Code.pi (Dd a γ) (domCode a γ) (fun t dt => (b.cd (up t.1) ⟨Γ.at γ t.1, domEl a t dt⟩).code)

/-- Totality of the domain codes along an edge. -/
theorem dom_total {q : (BasePreorder.lift K₀).P} {γ₁ γ₂ : Γ.V q} (e : Γ.R ((BasePreorder.lift K₀).refl q) γ₁ γ₂)
    (t : DomCar a γ₁) (dt : Dd a γ₁ t) :
    ∃ t', Dd a γ₂ t' ∧ (domCode a γ₁).rel (domCode a γ₂) t t' :=
  ⟨⟨t.1, t.2.1, a.rawRes (Γ.at_R e t.1) t.2.2⟩, ⟨⟨rfl, rfl⟩, a.rawRes_dom (Γ.at_R e t.1) dt.2⟩,
    ⟨⟨rfl, rfl⟩, a.rawRes_self (Γ.at_R e t.1) dt.2⟩⟩

theorem fnCode_eq {q : (BasePreorder.lift K₀).P} {γ₁ γ₂ : Γ.V q}
    (e : Γ.R ((BasePreorder.lift K₀).refl q) γ₁ γ₂) : (fnCode a b γ₁).eq (fnCode a b γ₂) :=
  ⟨domCode_eq a e, fun _ => Iff.rfl, fun _ => Iff.rfl,
    fun t t' dt dt' H => by
      obtain ⟨s, d, x⟩ := t
      obtain ⟨s', d', x'⟩ := t'
      cases (stageCode_rel.mp H.1)
      exact (b.R (edge (A := ElCode a) (a := domEl a ⟨s, d, x⟩ dt) (a' := domEl a ⟨s, d', x'⟩ dt')
        (Γ.at_R e s) (ElCode.R_of_rel a _ H.2))).1 (up s) ((BasePreorder.lift K₀).refl _),
    fun t dt => dom_total a e t dt,
    fun t' dt' => by
      obtain ⟨t, dt, r⟩ := dom_total a (Γ.R_symm e) t' dt'
      exact ⟨t, dt, rel_symm (eq_symm (domCode_eq a e)) r⟩⟩

/-- The carrier of the naturality domain. -/
abbrev NCar {q : (BasePreorder.lift K₀).P} (γ : Γ.V q) : Type u :=
  (n : (below2 q).carrier) × (_ : PLift ((stagePairCode q).rel (stagePairCode q) n n)) ×
    (a.cd (up (fstStage n)) (Γ.at γ (fstStage n))).carrier

/-- The domain of the naturality condition: a pair of stages `t ≤ s ≤ q` and an element of `a`
at `(s, γ_s)`. -/
noncomputable def nCode {q : (BasePreorder.lift K₀).P} (γ : Γ.V q) : Code (NCar a γ) :=
  Code.sigma (fun n => (stagePairCode q).rel (stagePairCode q) n n) (stagePairCode q)
    (fun n _ => (a.cd (up (fstStage n)) (Γ.at γ (fstStage n))).code)

/-- The domain predicate of `nCode`. -/
abbrev Dn {q : (BasePreorder.lift K₀).P} (γ : Γ.V q) (m : NCar a γ) : Prop := (nCode a γ).rel (nCode a γ) m m

theorem nCode_eq {q : (BasePreorder.lift K₀).P} {γ₁ γ₂ : Γ.V q}
    (e : Γ.R ((BasePreorder.lift K₀).refl q) γ₁ γ₂) : (nCode a γ₁).eq (nCode a γ₂) :=
  ⟨rfl, fun _ => Iff.rfl, fun _ => Iff.rfl,
    fun n n' _ _ hn => by
      cases (stagePairCode_rel.mp hn)
      exact (a.R (Γ.at_R e (fstStage n))).1 (up (fstStage n)) ((BasePreorder.lift K₀).refl _),
    fun n d => ⟨n, d, ⟨rfl, rfl⟩⟩, fun n d => ⟨n, d, ⟨rfl, rfl⟩⟩⟩

theorem n_total {q : (BasePreorder.lift K₀).P} {γ₁ γ₂ : Γ.V q} (e : Γ.R ((BasePreorder.lift K₀).refl q) γ₁ γ₂)
    (m : NCar a γ₁) (dm : Dn a γ₁ m) :
    ∃ m', Dn a γ₂ m' ∧ (nCode a γ₁).rel (nCode a γ₂) m m' :=
  ⟨⟨m.1, m.2.1, a.rawRes (Γ.at_R e (fstStage m.1)) m.2.2⟩,
    ⟨⟨rfl, rfl⟩, a.rawRes_dom (Γ.at_R e (fstStage m.1)) dm.2⟩,
    ⟨⟨rfl, rfl⟩, a.rawRes_self (Γ.at_R e (fstStage m.1)) dm.2⟩⟩

/-- The element of the domain at the larger stage of a pair. -/
abbrev tS {q : (BasePreorder.lift K₀).P} {γ : Γ.V q} (m : NCar a γ) (_dm : Dn a γ m) : DomCar a γ :=
  ⟨fstStage m.1, ⟨⟨rfl, rfl⟩⟩, m.2.2⟩

theorem tS_dom {q : (BasePreorder.lift K₀).P} {γ : Γ.V q} (m : NCar a γ) (dm : Dn a γ m) : Dd a γ (tS a m dm) :=
  ⟨⟨rfl, rfl⟩, dm.2⟩

/-- The element of the domain at the smaller stage of a pair: the restriction. -/
noncomputable abbrev tT {q : (BasePreorder.lift K₀).P} {γ : Γ.V q} (m : NCar a γ) (_dm : Dn a γ m) :
    DomCar a γ :=
  ⟨sndStage m.1, ⟨⟨rfl, rfl⟩⟩, a.rawRes (Γ.at2 γ m.1) m.2.2⟩

theorem tT_dom {q : (BasePreorder.lift K₀).P} {γ : Γ.V q} (m : NCar a γ) (dm : Dn a γ m) :
    Dd a γ (tT a m dm) :=
  ⟨⟨rfl, rfl⟩, a.rawRes_dom (Γ.at2 γ m.1) dm.2⟩

/-- The edge of the extension from the larger to the smaller stage of a pair. -/
theorem nEdge {q : (BasePreorder.lift K₀).P} {γ : Γ.V q} (m : NCar a γ) (dm : Dn a γ m) :
    (ext Γ (ElCode a)).R (le2 m.1) ⟨Γ.at γ (fstStage m.1), domEl a (tS a m dm) (tS_dom a m dm)⟩
      ⟨Γ.at γ (sndStage m.1), domEl a (tT a m dm) (tT_dom a m dm)⟩ :=
  ⟨Γ.at2 γ m.1, a.rawRes_R (Γ.at2 γ m.1) dm.2⟩

/-- The naturality condition of a Kripke function at a pair, as an `id` code. -/
noncomputable def natFam {q : (BasePreorder.lift K₀).P} {γ : Γ.V q} (f : FnCar a b γ) (m : NCar a γ)
    (dm : Dn a γ m) :
    Code PUnit.{u + 1} :=
  Code.id (b.cd (up (sndStage m.1)) ⟨Γ.at γ (sndStage m.1), domEl a (tT a m dm) (tT_dom a m dm)⟩).code
    (b.rawRes (nEdge a m dm) (f (tS a m dm) (tS_dom a m dm))) (f (tT a m dm) (tT_dom a m dm))

/-- The naturality of a Kripke function, as a `pi` code of `id` codes. -/
noncomputable def natCode {q : (BasePreorder.lift K₀).P} {γ : Γ.V q} (f : FnCar a b γ) :
    Code ((m : NCar a γ) → Dn a γ m → PUnit.{u + 1}) :=
  Code.pi (Dn a γ) (nCode a γ) (fun m dm => natFam a b (γ := γ) f m dm)

/-- The code of the natural Kripke functions at `(q, γ)`. -/
noncomputable def piCode {q : (BasePreorder.lift K₀).P} (γ : Γ.V q) :
    Code ((f : FnCar a b γ) × (_ : PLift ((fnCode a b γ).rel (fnCode a b γ) f f)) ×
      ((m : NCar a γ) → Dn a γ m → PUnit.{u + 1})) :=
  Code.sigma (fun f => (fnCode a b γ).rel (fnCode a b γ) f f) (fnCode a b γ)
    (fun f _ => natCode a b (γ := γ) f)

theorem natCode_eq {q : (BasePreorder.lift K₀).P} {γ₁ γ₂ : Γ.V q}
    (e : Γ.R ((BasePreorder.lift K₀).refl q) γ₁ γ₂) (f₁ : FnCar a b γ₁) (f₂ : FnCar a b γ₂)
    (H : (fnCode a b γ₁).rel (fnCode a b γ₂) f₁ f₂) :
    (natCode a b f₁).eq (natCode a b f₂) :=
  ⟨nCode_eq a e, fun _ => Iff.rfl, fun _ => Iff.rfl,
    fun m m' dm dm' hm => by
      obtain ⟨n, d, x⟩ := m
      obtain ⟨n', d', x'⟩ := m'
      cases (stagePairCode_rel.mp hm.1)
      have hx := hm.2
      have hxt := a.rawRes_rel (Γ.at2 γ₁ n) (Γ.at2 γ₂ n) (Γ.at_R e (fstStage n)) hx
      have bEq := (b.R (edge (A := ElCode a) (a := domEl a (tT a ⟨n, d, x⟩ dm) (tT_dom a _ dm))
        (a' := domEl a (tT a ⟨n, d', x'⟩ dm') (tT_dom a _ dm'))
        (Γ.at_R e (sndStage n)) (ElCode.R_of_rel a _ hxt))).1 (up (sndStage n)) ((BasePreorder.lift K₀).refl _)
      have H₁ := H (tS a ⟨n, d, x⟩ dm) (tS a ⟨n, d', x'⟩ dm') (tS_dom a _ dm) (tS_dom a _ dm')
        ⟨⟨rfl, rfl⟩, hx⟩
      have e₁ := b.rawRes_rel (nEdge a ⟨n, d, x⟩ dm) (nEdge a ⟨n, d', x'⟩ dm')
        (edge (A := ElCode a) (a := domEl a (tS a ⟨n, d, x⟩ dm) (tS_dom a _ dm))
          (a' := domEl a (tS a ⟨n, d', x'⟩ dm') (tS_dom a _ dm'))
          (Γ.at_R e (fstStage n)) (ElCode.R_of_rel a _ hx)) H₁
      have H₂ := H (tT a ⟨n, d, x⟩ dm) (tT a ⟨n, d', x'⟩ dm') (tT_dom a _ dm) (tT_dom a _ dm')
        ⟨⟨rfl, rfl⟩, hxt⟩
      exact ⟨bEq, e₁, H₂⟩,
    fun m dm => n_total a e m dm,
    fun m' dm' => by
      obtain ⟨m, dm, r⟩ := n_total a (Γ.R_symm e) m' dm'
      exact ⟨m, dm, rel_symm (eq_symm (nCode_eq a e)) r⟩⟩

theorem piCode_eq {q : (BasePreorder.lift K₀).P} {γ₁ γ₂ : Γ.V q}
    (e : Γ.R ((BasePreorder.lift K₀).refl q) γ₁ γ₂) : (piCode a b γ₁).eq (piCode a b γ₂) :=
  ⟨fnCode_eq a b e, fun _ => Iff.rfl, fun _ => Iff.rfl,
    fun f f' _ _ H => natCode_eq a b e f f' H,
    fun f df => ⟨coe _ _ (fnCode_eq a b e) f, rel_right (fnCode_eq a b e) (coe_rel _ _ _ df),
      coe_rel _ _ _ df⟩,
    fun f' df' => ⟨coeBack _ _ (fnCode_eq a b e) f',
      rel_left (fnCode_eq a b e) (coeBack_rel _ _ _ df'), coeBack_rel _ _ _ df'⟩⟩

/-- The code of the natural Kripke functions, with its self-equality. -/
noncomputable def piU {q : (BasePreorder.lift K₀).P} (γ : Γ.V q) : CodedSetoid.{u} :=
  ⟨_, ⟨piCode a b γ, piCode_eq a b (Γ.R_refl q γ)⟩⟩

/-! ## Restriction of Kripke functions along an edge -/

/-- A stage below `q'` as a stage below `q`, for `q' ≤ q`. -/
abbrev liftStage {q q' : (BasePreorder.lift K₀).P} (h' : (BasePreorder.lift K₀).le q' q) (s : (below q').carrier) :
    (below q).carrier :=
  ⟨s.1, K₀.trans s.2 h'⟩

/-- The identity edge between the restrictions to a stage `s ≤ q' ≤ q` of the two ends of an
edge over `q' ≤ q`. -/
theorem atEdge {q q' : (BasePreorder.lift K₀).P} {h' : (BasePreorder.lift K₀).le q' q} {γ₁ : Γ.V q} {γ₂ : Γ.V q'}
    (r : Γ.R h' γ₁ γ₂) (s : (below q').carrier) :
    Γ.R ((BasePreorder.lift K₀).refl (up s)) (Γ.at γ₁ (liftStage h' s)) (Γ.at γ₂ s) :=
  Γ.R_func (Γ.res_R (upLe (liftStage h' s)) γ₁) (Γ.R_trans r (Γ.res_R (upLe s) γ₂))

variable {q q' : (BasePreorder.lift K₀).P} {h' : (BasePreorder.lift K₀).le q' q} {γ₁ : Γ.V q} {γ₂ : Γ.V q'}

/-- The argument at the larger stage corresponding to an argument at the smaller one. -/
noncomputable abbrev backArg (r : Γ.R h' γ₁ γ₂) (t : DomCar a γ₂) : DomCar a γ₁ :=
  ⟨liftStage h' t.1, ⟨⟨rfl, rfl⟩⟩, a.rawRes (Γ.R_symm (atEdge r t.1)) t.2.2⟩

theorem backArg_dom (r : Γ.R h' γ₁ γ₂) (t : DomCar a γ₂) (dt : Dd a γ₂ t) :
    Dd a γ₁ (backArg a r t) :=
  ⟨⟨rfl, rfl⟩, a.rawRes_dom (Γ.R_symm (atEdge r t.1)) dt.2⟩

/-- The edge of the extension from the argument at the larger stage to the argument. -/
theorem backEdge (r : Γ.R h' γ₁ γ₂) (t : DomCar a γ₂) (dt : Dd a γ₂ t) :
    (ext Γ (ElCode a)).R ((BasePreorder.lift K₀).refl (up t.1))
      ⟨Γ.at γ₁ (liftStage h' t.1), domEl a (backArg a r t) (backArg_dom a r t dt)⟩
      ⟨Γ.at γ₂ t.1, domEl a t dt⟩ :=
  ⟨atEdge r t.1, ElCode.R_of_rel a _ (rel_symm (a.cd_eq (Γ.R_symm (atEdge r t.1)))
    (a.rawRes_self (Γ.R_symm (atEdge r t.1)) dt.2))⟩

/-- The restriction of a Kripke function along an edge: evaluate at the corresponding argument
at the larger stage and restrict the value. -/
noncomputable def fnRes (r : Γ.R h' γ₁ γ₂) (f : FnCar a b γ₁) : FnCar a b γ₂ :=
  fun t dt => b.rawRes (backEdge a r t dt) (f (backArg a r t) (backArg_dom a r t dt))

/-- Restriction of functions respects the relation. -/
theorem fnRes_rel {γ₁' : Γ.V q} {γ₂' : Γ.V q'} (r₁ : Γ.R h' γ₁ γ₂) (r₂ : Γ.R h' γ₁' γ₂')
    (e : Γ.R ((BasePreorder.lift K₀).refl q) γ₁ γ₁') {f₁ : FnCar a b γ₁} {f₂ : FnCar a b γ₁'}
    (H : (fnCode a b γ₁).rel (fnCode a b γ₁') f₁ f₂) :
    (fnCode a b γ₂).rel (fnCode a b γ₂') (fnRes a b r₁ f₁) (fnRes a b r₂ f₂) := by
  intro t t' dt dt' ht
  obtain ⟨s, d, x⟩ := t
  obtain ⟨s', d', x'⟩ := t'
  cases (stageCode_rel.mp ht.1)
  have e' : Γ.R ((BasePreorder.lift K₀).refl q') γ₂ γ₂' := Γ.R_func r₁ (Γ.R_trans e r₂)
  have hA := a.rawRes_rel (Γ.R_symm (atEdge r₁ s)) (Γ.R_symm (atEdge r₂ s)) (Γ.at_R e' s) ht.2
  have Hf := H (backArg a r₁ ⟨s, d, x⟩) (backArg a r₂ ⟨s, d', x'⟩)
    (backArg_dom a r₁ _ dt) (backArg_dom a r₂ _ dt') ⟨⟨rfl, rfl⟩, hA⟩
  exact b.rawRes_rel (backEdge a r₁ _ dt) (backEdge a r₂ _ dt')
    (edge (A := ElCode a) (a := domEl a _ (backArg_dom a r₁ _ dt))
      (a' := domEl a _ (backArg_dom a r₂ _ dt')) (Γ.at_R e (liftStage h' s)) (ElCode.R_of_rel a _ hA)) Hf

end Codes

section Codes2

variable (a : Tm Γ (Ty.U Γ)) (b : Tm (ext Γ (ElCode a)) (Ty.U (ext Γ (ElCode a))))

/-- A function is related to its restriction along an edge over the identity arrow. -/
theorem fnRes_self {q : (BasePreorder.lift K₀).P} {γ₁ γ₂ : Γ.V q} (r : Γ.R ((BasePreorder.lift K₀).refl q) γ₁ γ₂)
    {f : FnCar a b γ₁} (df : (fnCode a b γ₁).rel (fnCode a b γ₁) f f) :
    (fnCode a b γ₁).rel (fnCode a b γ₂) f (fnRes a b r f) := by
  intro t t' dt dt' ht
  obtain ⟨s, d, x⟩ := t
  obtain ⟨s', d', x'⟩ := t'
  cases (stageCode_rel.mp ht.1)
  have hA : CodeRel _ _ x (a.rawRes (Γ.R_symm (atEdge r s)) x') :=
    rel_trans (a.cd_eq (atEdge r s)) (a.cd_eq (Γ.R_symm (atEdge r s))) ht.2
      (a.rawRes_self (Γ.R_symm (atEdge r s)) dt'.2)
  have Hf := df ⟨s, d, x⟩ (backArg a r ⟨s, d', x'⟩) dt (backArg_dom a r _ dt') ⟨⟨rfl, rfl⟩, hA⟩
  have E : (ext Γ (ElCode a)).R ((BasePreorder.lift K₀).refl (up s)) ⟨Γ.at γ₁ s, domEl a ⟨s, d, x⟩ dt⟩
      ⟨Γ.at γ₁ s, domEl a _ (backArg_dom a r _ dt')⟩ :=
    ⟨Γ.R_refl _ _, ElCode.R_of_rel a _ hA⟩
  exact rel_trans (b.cd_eq E) (b.cd_eq (backEdge a r _ dt')) Hf
    (b.rawRes_self (backEdge a r _ dt') (rel_right (b.cd_eq E) Hf))

/-- Restriction of functions composes, up to the relation. -/
theorem fnRes_trans {q₁ q₂ q₃ : (BasePreorder.lift K₀).P} {h₁ : (BasePreorder.lift K₀).le q₂ q₁}
    {h₂ : (BasePreorder.lift K₀).le q₃ q₂} {γ₁ : Γ.V q₁} {γ₂ : Γ.V q₂} {γ₃ : Γ.V q₃}
    (r₁ : Γ.R h₁ γ₁ γ₂) (r₂ : Γ.R h₂ γ₂ γ₃) (r₃ : Γ.R ((BasePreorder.lift K₀).trans h₂ h₁) γ₁ γ₃)
    {f : FnCar a b γ₁} (df : (fnCode a b γ₁).rel (fnCode a b γ₁) f f) :
    (fnCode a b γ₃).rel (fnCode a b γ₃) (fnRes a b r₂ (fnRes a b r₁ f)) (fnRes a b r₃ f) := by
  intro t t' dt dt' ht
  obtain ⟨s, d, x⟩ := t
  obtain ⟨s', d', x'⟩ := t'
  cases (stageCode_rel.mp ht.1)
  -- the arguments at the top stage
  have e₂ := atEdge r₂ s
  have e₁ := atEdge r₁ (liftStage h₂ s)
  have e₃ := atEdge r₃ s
  have k₁ := a.rawRes_trans (Γ.R_symm e₂) (Γ.R_symm e₁) (Γ.R_symm e₃) dt.2
  have k₂ := a.rawRes_rel (Γ.R_symm e₃) (Γ.R_symm e₃) (Γ.R_refl _ _) ht.2
  have hA : CodeRel _ _ (a.rawRes (Γ.R_symm e₁) (a.rawRes (Γ.R_symm e₂) x))
      (a.rawRes (Γ.R_symm e₃) x') :=
    rel_trans (a.cd_eq (Γ.R_refl _ _)) (a.cd_eq (Γ.R_refl _ _)) k₁ k₂
  have A₁ := backArg_dom a r₁ _ (backArg_dom a r₂ ⟨s, d, x⟩ dt)
  have A₃ := backArg_dom a r₃ ⟨s, d', x'⟩ dt'
  have Hf := df _ _ A₁ A₃ ⟨⟨rfl, rfl⟩, hA⟩
  -- the edges of the extension
  have B₁ := backEdge a r₁ _ (backArg_dom a r₂ ⟨s, d, x⟩ dt)
  have B₂ := backEdge a r₂ ⟨s, d, x⟩ dt
  have B₃ := backEdge a r₃ ⟨s, d', x'⟩ dt'
  have Et : (ext Γ (ElCode a)).R ((BasePreorder.lift K₀).refl (up s)) ⟨Γ.at γ₃ s, domEl a ⟨s, d, x⟩ dt⟩
      ⟨Γ.at γ₃ s, domEl a ⟨s, d', x'⟩ dt'⟩ :=
    ⟨Γ.R_refl _ _, ElCode.R_of_rel a _ ht.2⟩
  have E : (ext Γ (ElCode a)).R ((BasePreorder.lift K₀).refl (up s))
      ⟨Γ.at γ₁ (liftStage h₁ (liftStage h₂ s)), domEl a _ A₁⟩ ⟨Γ.at γ₃ s, domEl a ⟨s, d', x'⟩ dt'⟩ :=
    (ext Γ (ElCode a)).R_trans ((ext Γ (ElCode a)).R_trans B₁ B₂) Et
  have dY := df _ _ A₁ A₁ A₁
  have t₁ := b.rawRes_trans B₁ B₂ E dY
  have E' : (ext Γ (ElCode a)).R ((BasePreorder.lift K₀).refl (up (liftStage h₁ (liftStage h₂ s))))
      ⟨Γ.at γ₁ (liftStage h₁ (liftStage h₂ s)), domEl a _ A₁⟩
      ⟨Γ.at γ₁ (liftStage h₁ (liftStage h₂ s)), domEl a _ A₃⟩ :=
    ⟨Γ.R_refl _ _, ElCode.R_of_rel a _ hA⟩
  have t₂ := b.rawRes_rel E B₃ E' Hf
  exact rel_trans (b.cd_eq Et) (b.cd_eq ((ext Γ (ElCode a)).R_refl _ _)) t₁ t₂

/-- The naturality of a Kripke function. -/
abbrev FnNat {q : (BasePreorder.lift K₀).P} (γ : Γ.V q) (f : FnCar a b γ) : Prop :=
  ∀ m (dm : Dn a γ m),
    CodeRel (b.cd (up (sndStage m.1)) ⟨Γ.at γ (sndStage m.1), domEl a (tT a m dm) (tT_dom a m dm)⟩)
      (b.cd (up (sndStage m.1)) ⟨Γ.at γ (sndStage m.1), domEl a (tT a m dm) (tT_dom a m dm)⟩)
      (b.rawRes (nEdge a m dm) (f (tS a m dm) (tS_dom a m dm))) (f (tT a m dm) (tT_dom a m dm))

/-- A pair of stages and an argument at the smaller stage lifted along an edge. -/
noncomputable abbrev liftN {q q' : (BasePreorder.lift K₀).P} {h' : (BasePreorder.lift K₀).le q' q} {γ₁ : Γ.V q}
    {γ₂ : Γ.V q'} (r : Γ.R h' γ₁ γ₂) (m : NCar a γ₂) : NCar a γ₁ :=
  ⟨⟨m.1.1, ⟨m.1.2.1, K₀.trans m.1.2.2 h'⟩⟩, ⟨⟨rfl, rfl⟩⟩,
    a.rawRes (Γ.R_symm (atEdge r (fstStage m.1))) m.2.2⟩

theorem liftN_dom {q q' : (BasePreorder.lift K₀).P} {h' : (BasePreorder.lift K₀).le q' q} {γ₁ : Γ.V q}
    {γ₂ : Γ.V q'} (r : Γ.R h' γ₁ γ₂) (m : NCar a γ₂) (dm : Dn a γ₂ m) :
    Dn a γ₁ (liftN a r m) :=
  ⟨⟨rfl, rfl⟩, a.rawRes_dom (Γ.R_symm (atEdge r (fstStage m.1))) dm.2⟩

/-- Restriction preserves naturality. -/
theorem fnRes_nat {q q' : (BasePreorder.lift K₀).P} {h' : (BasePreorder.lift K₀).le q' q} {γ₁ : Γ.V q}
    {γ₂ : Γ.V q'} (r : Γ.R h' γ₁ γ₂) {f : FnCar a b γ₁}
    (df : (fnCode a b γ₁).rel (fnCode a b γ₁) f f) (nf : FnNat a b γ₁ f) :
    FnNat a b γ₂ (fnRes a b r f) := by
  intro m dm
  obtain ⟨n, dn, x'⟩ := m
  have mL := liftN a r ⟨n, dn, x'⟩
  have dmL := liftN_dom a r ⟨n, dn, x'⟩ dm
  -- elements of the decoding of `b`
  let dS := tS_dom a (liftN a r ⟨n, dn, x'⟩) dmL
  let dT := tT_dom a (liftN a r ⟨n, dn, x'⟩) dmL
  let Y₀ : (ElCode b).V _ _ := ⟨⟨f _ dS, df _ _ dS dS dS⟩⟩
  let Z₀ : (ElCode b).V _ _ := ⟨⟨f _ dT, df _ _ dT dT dT⟩⟩
  -- the argument at the smaller lifted stage, two ways
  have dTb := backArg_dom a r _ (tT_dom a ⟨n, dn, x'⟩ dm)
  have eS := atEdge r (fstStage n)
  have eT := atEdge r (sndStage n)
  have k₁ := a.rawRes_trans (Γ.R_symm eS) (Γ.at2 γ₁ (liftN a r ⟨n, dn, x'⟩).1)
    (Γ.R_trans (Γ.at2 γ₂ n) (Γ.R_symm eT)) dm.2
  have k₂ := a.rawRes_trans (Γ.at2 γ₂ n) (Γ.R_symm eT)
    (Γ.R_trans (Γ.at2 γ₂ n) (Γ.R_symm eT)) dm.2
  have hA := rel_trans (a.cd_eq (Γ.R_refl _ _)) (a.cd_eq (Γ.R_refl _ _)) k₁
    (rel_symm (a.cd_eq (Γ.R_refl _ _)) k₂)
  let Z₁ : (ElCode b).V _ _ := ⟨⟨f _ dTb, df _ _ dTb dTb dTb⟩⟩
  have r₂ : (ElCode b).R (nEdge a _ dmL) Y₀ Z₀ :=
    ElCode.R_of_rawRes b (nEdge a _ dmL) (nEdge a _ dmL) (nf _ dmL)
  have E₃ : (ext Γ (ElCode a)).R ((BasePreorder.lift K₀).refl _)
      ⟨Γ.at γ₁ (sndStage (liftN a r ⟨n, dn, x'⟩).1), domEl a (tT a (liftN a r ⟨n, dn, x'⟩) dmL) dT⟩
      ⟨Γ.at γ₁ (liftStage h' (sndStage n)), domEl a (backArg a r (tT a ⟨n, dn, x'⟩ dm)) dTb⟩ :=
    ⟨Γ.R_refl _ _, ElCode.R_of_rel a _ hA⟩
  have r₃ : (ElCode b).R E₃ Z₀ Z₁ := ElCode.R_of_rel b E₃ (df _ _ dT dTb ⟨⟨rfl, rfl⟩, hA⟩)
  have r₁ := (ElCode b).res_R (backEdge a r _ (tS_dom a ⟨n, dn, x'⟩ dm)) Y₀
  have r₄ := (ElCode b).res_R (backEdge a r _ (tT_dom a ⟨n, dn, x'⟩ dm)) Z₁
  have Y₁ := (ElCode b).res (backEdge a r _ (tS_dom a ⟨n, dn, x'⟩ dm)) Y₀
  have r₅ := (ElCode b).res_R (nEdge a _ dm) ((ElCode b).res (backEdge a r _ (tS_dom a ⟨n, dn, x'⟩ dm)) Y₀)
  have c := (ElCode b).R_trans (ElCode b |>.R_trans ((ElCode b).R_trans ((ElCode b).R_symm r₁) r₂) r₃) r₄
  exact ElCode.rel_of_R b _ ((ElCode b).R_func r₅ c)

theorem natrel_of_nat {q : (BasePreorder.lift K₀).P} {γ₁ γ₂ : Γ.V q} {f : FnCar a b γ₁}
    {g : FnCar a b γ₂} (nf : FnNat a b γ₁ f) (N N' : _) :
    (natCode a b f).rel (natCode a b g) N N' :=
  fun m _ dm _ _ => nf m dm

theorem nat_of_natrel {q : (BasePreorder.lift K₀).P} {γ₁ γ₂ : Γ.V q}
    (e : Γ.R ((BasePreorder.lift K₀).refl q) γ₁ γ₂) {f : FnCar a b γ₁} {g : FnCar a b γ₂} {N N' : _}
    (H : (natCode a b f).rel (natCode a b g) N N') : FnNat a b γ₁ f := by
  intro m dm
  obtain ⟨m', dm', hm⟩ := n_total a e m dm
  exact H m m' dm dm' hm

/-- The restriction of an element of a `pi` code along an edge. -/
noncomputable def piRes {q q' : (BasePreorder.lift K₀).P} {h' : (BasePreorder.lift K₀).le q' q} {γ₁ : Γ.V q}
    {γ₂ : Γ.V q'} (r : Γ.R h' γ₁ γ₂) (F : (piU a b γ₁).carrier) : (piU a b γ₂).carrier :=
  ⟨fnRes a b r F.1, ⟨fnRes_rel a b r r (Γ.R_refl _ _) F.2.1.down⟩, fun _ _ => ⟨⟩⟩

theorem piRes_rel {q q' : (BasePreorder.lift K₀).P} {h' : (BasePreorder.lift K₀).le q' q} {γ₁ γ₁' : Γ.V q}
    {γ₂ γ₂' : Γ.V q'} (r₁ : Γ.R h' γ₁ γ₂) (r₂ : Γ.R h' γ₁' γ₂')
    (e : Γ.R ((BasePreorder.lift K₀).refl q) γ₁ γ₁') {F : (piU a b γ₁).carrier} {G : (piU a b γ₁').carrier}
    (H : CodeRel (piU a b γ₁) (piU a b γ₁') F G) :
    CodeRel (piU a b γ₂) (piU a b γ₂') (piRes a b r₁ F) (piRes a b r₂ G) :=
  ⟨fnRes_rel a b r₁ r₂ e H.1,
    natrel_of_nat a b (g := fnRes a b r₂ G.1)
      (fnRes_nat a b r₁ F.2.1.down
        (nat_of_natrel a b e (g := G.1) (N := F.2.2) (N' := G.2.2) H.2))
      (fun _ _ => ⟨⟩) (fun _ _ => ⟨⟩)⟩

theorem piRes_self {q : (BasePreorder.lift K₀).P} {γ₁ γ₂ : Γ.V q} (r : Γ.R ((BasePreorder.lift K₀).refl q) γ₁ γ₂)
    {F : (piU a b γ₁).carrier} (H : CodeRel (piU a b γ₁) (piU a b γ₁) F F) :
    CodeRel (piU a b γ₁) (piU a b γ₂) F (piRes a b r F) :=
  ⟨fnRes_self a b r F.2.1.down, natrel_of_nat a b (g := fnRes a b r F.1)
    (nat_of_natrel a b (Γ.R_refl _ _) (g := F.1) (N := F.2.2) (N' := F.2.2) H.2) F.2.2
    (fun _ _ => ⟨⟩)⟩

theorem piRes_trans {q₁ q₂ q₃ : (BasePreorder.lift K₀).P} {h₁ : (BasePreorder.lift K₀).le q₂ q₁}
    {h₂ : (BasePreorder.lift K₀).le q₃ q₂} {γ₁ : Γ.V q₁} {γ₂ : Γ.V q₂} {γ₃ : Γ.V q₃}
    (r₁ : Γ.R h₁ γ₁ γ₂) (r₂ : Γ.R h₂ γ₂ γ₃) (r₃ : Γ.R ((BasePreorder.lift K₀).trans h₂ h₁) γ₁ γ₃)
    {F : (piU a b γ₁).carrier} (H : CodeRel (piU a b γ₁) (piU a b γ₁) F F) :
    CodeRel (piU a b γ₃) (piU a b γ₃) (piRes a b r₂ (piRes a b r₁ F)) (piRes a b r₃ F) :=
  ⟨fnRes_trans a b r₁ r₂ r₃ F.2.1.down,
    natrel_of_nat a b (fnRes_nat a b r₂ (fnRes_rel a b r₁ r₁ (Γ.R_refl _ _) F.2.1.down)
      (fnRes_nat a b r₁ F.2.1.down
        (nat_of_natrel a b (Γ.R_refl _ _) (g := F.1) (N := F.2.2) (N' := F.2.2) H.2)))
      (g := fnRes a b r₃ F.1) (fun _ _ => ⟨⟩) (fun _ _ => ⟨⟩)⟩

/-- The presheaf of `pi` codes at a stage and an element of the context. -/
noncomputable def piPresheaf {p : (BasePreorder.lift K₀).P} (γ : Γ.V p) : CodePresheaf (BasePreorder.lift K₀) p where
  c := fun _ h => piU a b (Γ.res h γ)
  ρ := fun _ _ h h' => piRes a b (resEdge h h' γ)
  ρ_rel := fun _ _ _ _ {_ _} H => piRes_rel a b _ _ (Γ.R_refl _ _) H
  ρ_refl := fun _ h {_} H => rel_symm (piU a b (Γ.res h γ)).2.2
    (piRes_self a b (resEdge h ((BasePreorder.lift K₀).refl _) γ) H)
  ρ_trans := fun _ _ _ h h' h'' {_} H =>
    piRes_trans a b (resEdge h h' γ) (resEdge ((BasePreorder.lift K₀).trans h' h) h'' γ)
      (resEdge h ((BasePreorder.lift K₀).trans h'' h') γ) H

/-- The code of the dependent product, as a term of the universe. -/
noncomputable def Tm.codePi : Tm Γ (Ty.U Γ) where
  V := fun _ γ => piPresheaf a b γ
  R := fun {_ _ h γ γ'} r =>
    ⟨fun _ h' => piCode_eq a b (Γ.R_func (Γ.res_R ((BasePreorder.lift K₀).trans h' h) γ)
        (Γ.R_trans r (Γ.res_R h' γ'))),
      fun _ _ h' h'' _ _ H => piRes_rel a b (resEdge ((BasePreorder.lift K₀).trans h' h) h'' γ)
        (resEdge h' h'' γ')
        (Γ.R_func (Γ.res_R ((BasePreorder.lift K₀).trans h' h) γ) (Γ.R_trans r (Γ.res_R h' γ'))) H⟩

/-! ## The decoding of the `pi` code -/

/-- A stage below `p` given by an arrow. -/
abbrev stageOf {p s : (BasePreorder.lift K₀).P} (h : (BasePreorder.lift K₀).le s p) : (below p).carrier := ⟨s.down, h⟩

/-- The identity edge from the canonical restriction of the chosen restriction of `γ` along the
identity to a restriction `γ''` of `γ`. -/
theorem kEdge {p s : (BasePreorder.lift K₀).P} {h : (BasePreorder.lift K₀).le s p} {γ : Γ.V p} {γ'' : Γ.V s}
    (r : Γ.R h γ γ'') :
    Γ.R ((BasePreorder.lift K₀).refl s) (Γ.at (Γ.res ((BasePreorder.lift K₀).refl p) γ) (stageOf h)) γ'' :=
  Γ.R_func (Γ.res_R (upLe (stageOf h)) (Γ.res ((BasePreorder.lift K₀).refl p) γ))
    (Γ.R_trans (resReflEdge γ) r)

/-- The argument of the code corresponding to an element of `a` at a restriction of `γ`. -/
noncomputable abbrev kArg {p s : (BasePreorder.lift K₀).P} {h : (BasePreorder.lift K₀).le s p} {γ : Γ.V p}
    {γ'' : Γ.V s} (r : Γ.R h γ γ'') (x : (ElCode a).V s γ'') :
    DomCar a (Γ.res ((BasePreorder.lift K₀).refl p) γ) :=
  ⟨stageOf h, ⟨⟨rfl, rfl⟩⟩, a.rawRes (Γ.R_symm (kEdge r)) x.down.1⟩

theorem kArg_dom {p s : (BasePreorder.lift K₀).P} {h : (BasePreorder.lift K₀).le s p} {γ : Γ.V p}
    {γ'' : Γ.V s} (r : Γ.R h γ γ'') (x : (ElCode a).V s γ'') :
    Dd a (Γ.res ((BasePreorder.lift K₀).refl p) γ) (kArg a r x) :=
  ⟨⟨rfl, rfl⟩, a.rawRes_dom (Γ.R_symm (kEdge r)) x.down.2⟩

/-- The edge of the extension from the argument of the code to the element. -/
theorem kExt {p s : (BasePreorder.lift K₀).P} {h : (BasePreorder.lift K₀).le s p} {γ : Γ.V p}
    {γ'' : Γ.V s} (r : Γ.R h γ γ'') (x : (ElCode a).V s γ'') :
    (ext Γ (ElCode a)).R ((BasePreorder.lift K₀).refl s)
      ⟨Γ.at (Γ.res ((BasePreorder.lift K₀).refl p) γ) (stageOf h), domEl a (kArg a r x) (kArg_dom a r x)⟩
      ⟨γ'', x⟩ :=
  ⟨kEdge r, ElCode.R_of_rel a _ (rel_symm (a.cd_eq (Γ.R_symm (kEdge r)))
    (a.rawRes_self (Γ.R_symm (kEdge r)) x.down.2))⟩

/-- The Kripke function of an element of the `pi` code. -/
noncomputable def toF {p : (BasePreorder.lift K₀).P} {γ : Γ.V p}
    (F : (piU a b (Γ.res ((BasePreorder.lift K₀).refl p) γ)).carrier) :
    Ty.PiF (ElCode a) (ElCode b) p γ :=
  fun _ _ _ r x => (ElCode b).res (kExt a r x)
    ⟨⟨F.1 (kArg a r x) (kArg_dom a r x),
      F.2.1.down _ _ (kArg_dom a r x) (kArg_dom a r x) (kArg_dom a r x)⟩⟩

theorem toF_nat {p : (BasePreorder.lift K₀).P} {γ : Γ.V p}
    (F : (piU a b (Γ.res ((BasePreorder.lift K₀).refl p) γ)).carrier)
    (dF : CodeRel (piU a b (Γ.res ((BasePreorder.lift K₀).refl p) γ))
      (piU a b (Γ.res ((BasePreorder.lift K₀).refl p) γ)) F F) :
    Ty.PiNat (ElCode a) (ElCode b) (toF a b F) := by
  intro q s h h' γ' γ'' r r' x x' rx
  have nf := nat_of_natrel a b (Γ.R_refl _ _) (g := F.1) (N := F.2.2) (N' := F.2.2) dF.2
  let γ₀ := Γ.res ((BasePreorder.lift K₀).refl p) γ
  let n : (below2 p).carrier := ⟨(q.down, s.down), ⟨h', h⟩⟩
  let m : NCar a γ₀ := ⟨n, ⟨⟨rfl, rfl⟩⟩, (kArg a r x).2.2⟩
  have dm : Dn a γ₀ m := ⟨⟨rfl, rfl⟩, (kArg_dom a r x).2⟩
  let Y₁ : (ElCode b).V _ _ := ⟨⟨F.1 (kArg a r x) (kArg_dom a r x),
    F.2.1.down _ _ (kArg_dom a r x) (kArg_dom a r x) (kArg_dom a r x)⟩⟩
  have dT := tT_dom a m dm
  let W : (ElCode b).V _ _ := ⟨⟨F.1 _ dT, F.2.1.down _ _ dT dT dT⟩⟩
  have R₂ : (ElCode b).R (nEdge a m dm) Y₁ W :=
    ElCode.R_of_rawRes b (nEdge a m dm) (nEdge a m dm) (nf m dm)
  -- the arguments at the smaller stage are related
  have k₂ := kArg_dom a (Γ.R_trans r r') x'
  let A₁ : (ElCode a).V _ _ := domEl a (kArg a r x) (kArg_dom a r x)
  have a₁ : (ElCode a).R (Γ.R_symm (kEdge r)) x A₁ := (ElCode a).res_R (Γ.R_symm (kEdge r)) x
  have a₂ := (ElCode a).res_R (Γ.R_symm (kEdge (Γ.R_trans r r'))) x'
  have a₃ := (ElCode a).res_R (Γ.at2 γ₀ n) A₁
  have c := (ElCode a).R_trans ((ElCode a).R_trans ((ElCode a).R_symm a₁) rx) a₂
  have hA := ElCode.rel_of_R a _ ((ElCode a).R_func a₃ c)
  have E₃ : (ext Γ (ElCode a)).R ((BasePreorder.lift K₀).refl s)
      ⟨Γ.at γ₀ (sndStage n), domEl a (tT a m dm) dT⟩
      ⟨Γ.at γ₀ (stageOf ((BasePreorder.lift K₀).trans h' h)), domEl a (kArg a (Γ.R_trans r r') x') k₂⟩ :=
    ⟨Γ.R_refl _ _, ElCode.R_of_rel a _ hA⟩
  let Y₂ : (ElCode b).V _ _ := ⟨⟨F.1 _ k₂, F.2.1.down _ _ k₂ k₂ k₂⟩⟩
  have R₃ : (ElCode b).R E₃ W Y₂ := ElCode.R_of_rel b E₃ (F.2.1.down _ _ dT k₂ ⟨⟨rfl, rfl⟩, hA⟩)
  have R₁ := (ElCode b).res_R (kExt a r x) Y₁
  have R₄ := (ElCode b).res_R (kExt a (Γ.R_trans r r') x') Y₂
  exact (ElCode b).R_trans ((ElCode b).R_trans ((ElCode b).R_trans ((ElCode b).R_symm R₁) R₂) R₃) R₄

/-- The edge from `γ` to the canonical restriction of its chosen restriction along the
identity. -/
theorem iEdge {p : (BasePreorder.lift K₀).P} (γ : Γ.V p) (s : (below p).carrier) :
    Γ.R (upLe s) γ (Γ.at (Γ.res ((BasePreorder.lift K₀).refl p) γ) s) :=
  Γ.R_trans (Γ.R_symm (resReflEdge γ)) (Γ.res_R (upLe s) (Γ.res ((BasePreorder.lift K₀).refl p) γ))

/-- The function of the code of a natural Kripke function. -/
noncomputable def invF {p : (BasePreorder.lift K₀).P} {γ : Γ.V p} (G : Ty.PiV (ElCode a) (ElCode b) p γ) :
    FnCar a b (Γ.res ((BasePreorder.lift K₀).refl p) γ) :=
  fun t dt => (G.1 (up t.1) (upLe t.1) _ (iEdge γ t.1) (domEl a t dt)).down.1

theorem invF_df {p : (BasePreorder.lift K₀).P} {γ : Γ.V p} (G : Ty.PiV (ElCode a) (ElCode b) p γ) :
    (fnCode a b (Γ.res ((BasePreorder.lift K₀).refl p) γ)).rel
      (fnCode a b (Γ.res ((BasePreorder.lift K₀).refl p) γ)) (invF a b G) (invF a b G) := by
  intro t t' dt dt' ht
  obtain ⟨s, d, x⟩ := t
  obtain ⟨s', d', x'⟩ := t'
  cases (stageCode_rel.mp ht.1)
  have n := G.2 (up s) (up s) (upLe s) ((BasePreorder.lift K₀).refl _) _ _ (iEdge γ s) (Γ.R_refl _ _)
    (domEl a ⟨s, d, x⟩ dt) (domEl a ⟨s, d', x'⟩ dt') (ElCode.R_of_rel a _ ht.2)
  exact ElCode.rel_of_R b _ n

theorem invF_nat {p : (BasePreorder.lift K₀).P} {γ : Γ.V p} (G : Ty.PiV (ElCode a) (ElCode b) p γ) :
    FnNat a b (Γ.res ((BasePreorder.lift K₀).refl p) γ) (invF a b G) := by
  intro m dm
  have n := G.2 (up (fstStage m.1)) (up (sndStage m.1)) (upLe (fstStage m.1)) (le2 m.1) _ _
    (iEdge γ (fstStage m.1)) (Γ.at2 _ m.1) (domEl a (tS a m dm) (tS_dom a m dm))
    (domEl a (tT a m dm) (tT_dom a m dm))
    ((ElCode a).res_R (Γ.at2 _ m.1) (domEl a (tS a m dm) (tS_dom a m dm)))
  exact ElCode.rawRes_of_R b (nEdge a m dm) (nEdge a m dm) n

/-- The decoding of the `pi` code is the dependent product of the decodings. -/
noncomputable def ElCode.codePiIso : Ty.Iso (ElCode (Tm.codePi a b)) (Ty.pi (ElCode a) (ElCode b)) where
  to := fun _ _ X => ⟨toF a b X.down.1, toF_nat a b X.down.1 X.down.2⟩
  inv := fun _ _ G => ⟨⟨⟨invF a b G, ⟨invF_df a b G⟩, fun _ _ => ⟨⟩⟩,
    ⟨invF_df a b G, natrel_of_nat a b (g := invF a b G) (invF_nat a b G)
      (fun _ _ => ⟨⟩) (fun _ _ => ⟨⟩)⟩⟩⟩
  to_R := fun {p q h γ γ'} r {X Y} H s h' γ'' r' x => by
    have eC : Γ.R ((BasePreorder.lift K₀).refl q) (Γ.res h γ) (Γ.res ((BasePreorder.lift K₀).refl q) γ') :=
      Γ.R_func (Γ.res_R h γ) (Γ.R_trans r (Γ.R_symm (resReflEdge γ')))
    have E₁ := Γ.at_R eC (stageOf h')
    have dG := kArg_dom a r' x
    let t : DomCar a (Γ.res h γ) :=
      ⟨stageOf h', ⟨⟨rfl, rfl⟩⟩, a.rawRes (Γ.R_symm E₁) (kArg a r' x).2.2⟩
    have dt : Dd a (Γ.res h γ) t := ⟨⟨rfl, rfl⟩, a.rawRes_dom (Γ.R_symm E₁) dG.2⟩
    have rt : CodeRel _ _ t.2.2 (kArg a r' x).2.2 :=
      rel_symm (a.cd_eq (Γ.R_symm E₁)) (a.rawRes_self (Γ.R_symm E₁) dG.2)
    have H₁ := H.1 t (kArg a r' x) dt dG ⟨⟨rfl, rfl⟩, rt⟩
    have re := resEdge ((BasePreorder.lift K₀).refl p) h γ
    have dB := backArg_dom a re t dt
    have dF := kArg_dom a (Γ.R_trans r r') x
    -- the arguments of `F` are related
    have c₁ := (ElCode a).res_R (Γ.R_symm (kEdge (Γ.R_trans r r'))) x
    have c₂ := (ElCode a).res_R (Γ.R_symm (kEdge r')) x
    have c₃ := (ElCode a).res_R (Γ.R_symm E₁) (domEl a (kArg a r' x) dG)
    have c₄ := (ElCode a).res_R (Γ.R_symm (atEdge re (stageOf h'))) (domEl a t dt)
    have hA := ElCode.rel_of_R a _ ((ElCode a).R_func c₁ ((ElCode a).R_trans ((ElCode a).R_trans c₂ c₃) c₄))
    have d₁ := X.down.1.2.1.down _ _ dF dB ⟨⟨rfl, rfl⟩, hA⟩
    have E₂ : (ext Γ (ElCode a)).R ((BasePreorder.lift K₀).refl s)
        ⟨_, domEl a (kArg a (Γ.R_trans r r') x) dF⟩ ⟨_, domEl a (backArg a re t) dB⟩ :=
      ⟨Γ.R_refl _ _, ElCode.R_of_rel a _ hA⟩
    let ZF : (ElCode b).V _ _ := ⟨⟨X.down.1.1 _ dF, X.down.1.2.1.down _ _ dF dF dF⟩⟩
    let ZB : (ElCode b).V _ _ := ⟨⟨X.down.1.1 _ dB, X.down.1.2.1.down _ _ dB dB dB⟩⟩
    let ZG : (ElCode b).V _ _ := ⟨⟨Y.down.1.1 _ dG, Y.down.1.2.1.down _ _ dG dG dG⟩⟩
    have R₁ := (ElCode b).R_symm ((ElCode b).res_R (kExt a (Γ.R_trans r r') x) ZF)
    have R₂ : (ElCode b).R E₂ ZF ZB := ElCode.R_of_rel b E₂ d₁
    have R₃ := (ElCode b).res_R (backEdge a re t dt) ZB
    have E₄ : (ext Γ (ElCode a)).R ((BasePreorder.lift K₀).refl s) ⟨_, domEl a t dt⟩
        ⟨_, domEl a (kArg a r' x) dG⟩ :=
      ⟨E₁, ElCode.R_of_rel a _ rt⟩
    have R₄ := ElCode.R_of_rel b E₄ (x := (ElCode b).res (backEdge a re t dt) ZB) (y := ZG) H₁
    have R₅ := (ElCode b).res_R (kExt a r' x) ZG
    exact (ElCode b).R_trans ((ElCode b).R_trans ((ElCode b).R_trans ((ElCode b).R_trans R₁ R₂) R₃) R₄) R₅
  inv_R := fun {p q h γ γ'} r {G G'} H => by
    refine ⟨?_, natrel_of_nat a b (g := invF a b G')
      (fnRes_nat a b _ (invF_df a b G) (invF_nat a b G)) (fun _ _ => ⟨⟩) (fun _ _ => ⟨⟩)⟩
    intro t t' dt dt' ht
    obtain ⟨s, d, x⟩ := t
    obtain ⟨s', d', x'⟩ := t'
    cases (stageCode_rel.mp ht.1)
    have eC : Γ.R ((BasePreorder.lift K₀).refl q) (Γ.res h γ) (Γ.res ((BasePreorder.lift K₀).refl q) γ') :=
      Γ.R_func (Γ.res_R h γ) (Γ.R_trans r (Γ.R_symm (resReflEdge γ')))
    have eT := Γ.at_R eC s
    have re := resEdge ((BasePreorder.lift K₀).refl p) h γ
    have dB := backArg_dom a re ⟨s, d, x⟩ dt
    have eE : Γ.R ((BasePreorder.lift K₀).refl (up s))
        (Γ.at (Γ.res ((BasePreorder.lift K₀).refl p) γ) (liftStage h s))
        (Γ.at (Γ.res ((BasePreorder.lift K₀).refl q) γ') s) :=
      Γ.R_func (iEdge γ (liftStage h s)) (Γ.R_trans r (iEdge γ' s))
    have c₁ := (ElCode a).R_symm ((ElCode a).res_R (Γ.R_symm (atEdge re s)) (domEl a ⟨s, d, x⟩ dt))
    have c₂ : (ElCode a).R eT (domEl a ⟨s, d, x⟩ dt) (domEl a ⟨s, d', x'⟩ dt') :=
      ElCode.R_of_rel a eT ht.2
    have ra := (ElCode a).R_trans c₁ c₂
    have n := G.2 (up s) (up s) (upLe (liftStage h s)) ((BasePreorder.lift K₀).refl _) _ _
      (iEdge γ (liftStage h s)) eE (domEl a (backArg a re ⟨s, d, x⟩) dB)
      (domEl a ⟨s, d', x'⟩ dt') ra
    have k := H (up s) (upLe s) _ (iEdge γ' s) (domEl a ⟨s, d', x'⟩ dt')
    have R₁ := (ElCode b).R_symm ((ElCode b).res_R (backEdge a re ⟨s, d, x⟩ dt)
      (G.1 (up s) (upLe (liftStage h s)) _ (iEdge γ (liftStage h s))
        (domEl a (backArg a re ⟨s, d, x⟩) dB)))
    exact ElCode.rel_of_R b _ ((ElCode b).R_trans ((ElCode b).R_trans R₁ n) k)
  inv_to := fun p γ X => by
    refine ⟨?_, natrel_of_nat a b (g := X.down.1.1)
      (fnRes_nat a b _ (invF_df a b _) (invF_nat a b _)) (fun _ _ => ⟨⟩) X.down.1.2.2⟩
    intro t t' dt dt' ht
    obtain ⟨s, d, x⟩ := t
    obtain ⟨s', d', x'⟩ := t'
    cases (stageCode_rel.mp ht.1)
    have re := resEdge ((BasePreorder.lift K₀).refl p) ((BasePreorder.lift K₀).refl p) γ
    have dB := backArg_dom a re ⟨s, d, x⟩ dt
    have dK := kArg_dom a (iEdge γ s) (domEl a (backArg a re ⟨s, d, x⟩) dB)
    have c₁ := (ElCode a).res_R (Γ.R_symm (atEdge re s)) (domEl a ⟨s, d, x⟩ dt)
    have c₂ := (ElCode a).res_R (Γ.R_symm (kEdge (iEdge γ s)))
      (domEl a (backArg a re ⟨s, d, x⟩) dB)
    have c₃ : (ElCode a).R (Γ.R_refl _ _) (domEl a ⟨s, d, x⟩ dt) (domEl a ⟨s, d', x'⟩ dt') :=
      ElCode.R_of_rel a _ ht.2
    have hA := ElCode.rel_of_R a _
      ((ElCode a).R_trans ((ElCode a).R_symm ((ElCode a).R_trans c₁ c₂)) c₃)
    have d₁ := X.down.1.2.1.down _ _ dK dt' ⟨⟨rfl, rfl⟩, hA⟩
    let Z : (ElCode b).V _ _ := ⟨⟨X.down.1.1 _ dK, X.down.1.2.1.down _ _ dK dK dK⟩⟩
    have R₁ := (ElCode b).res_R (kExt a (iEdge γ s) (domEl a (backArg a re ⟨s, d, x⟩) dB)) Z
    have R₂ := (ElCode b).res_R (backEdge a re ⟨s, d, x⟩ dt)
      ((ElCode b).res (kExt a (iEdge γ s) (domEl a (backArg a re ⟨s, d, x⟩) dB)) Z)
    have E₃ : (ext Γ (ElCode a)).R ((BasePreorder.lift K₀).refl (up s)) ⟨_, domEl a _ dK⟩
        ⟨_, domEl a ⟨s, d', x'⟩ dt'⟩ :=
      ⟨Γ.R_refl _ _, ElCode.R_of_rel a _ hA⟩
    have R₃ : (ElCode b).R E₃ Z ⟨⟨X.down.1.1 _ dt', X.down.1.2.1.down _ _ dt' dt' dt'⟩⟩ :=
      ElCode.R_of_rel b E₃ d₁
    exact ElCode.rel_of_R b _ ((ElCode b).R_trans ((ElCode b).R_symm ((ElCode b).R_trans R₁ R₂)) R₃)
  to_inv := fun p γ G s h' γ'' r' x => by
    have n := G.2 s s h' ((BasePreorder.lift K₀).refl s) _ γ'' (iEdge γ (stageOf h')) (kEdge r')
      (domEl a (kArg a r' x) (kArg_dom a r' x)) x (kExt a r' x).snd
    exact (ElCode b).R_trans ((ElCode b).R_symm ((ElCode b).res_R (kExt a r' x) _)) n

end Codes2

end Sheaf
