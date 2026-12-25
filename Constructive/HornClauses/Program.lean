/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructive.HornClauses.CodeTree

/-!
# The program of the tables

One list `prog` of 88 rules over trees. A derivable tree is a **fact** `node (num tag) x`; the tags:

| tag | fact | meaning (`SemT`) |
|---|---|---|
| 0 | `Nat I` | `I` is a numeral |
| 1 | `Lt I K` | numerals, `i < k` |
| 2 | `Add A B C` | numerals, `c = a + b` |
| 3, 4, 5 | `ShTy S`, `CtxTy G`, `VarTy G S I` | the code of a shape, of a context, of a variable |
| 6 | `SkTy G S C` | `C` is the code of a skeleton of the shape `S` in the context `G` |
| 7 | `SkLt K C` | if `C` is the code of `c` then `c.Lt k` |
| 8 | `Shift K C C'` | if `C` is the code of `c` then `C'` is the code of `c.map (· + k)` |
| 9, 10 | `EnvTy G Θ`, `CloTy S Q` | the code of an environment, of a closure |
| 11 | `Lookup Θ I A` | if `Θ` is the code of `θ` and `I` of `x` then `A` is the code of `θ x` |
| 12 | `Itr S F Z R` | if `F`, `Z` are the codes of `f`, `z` then `R` is the code of an iterate `itr (app f) z k` |
| 13 | `Step Q Q'` | if `Q` is the code of `q` then `Q'` is the code of a `q'` with `Step q q'` |
| 14, 15, 16 | `Red Q Q'`, `Nx Q Q'`, `Bs Q I` | the tables `RED`, `NXT`, `BASE` |
| 17, 18, 19 | `CODE S N`, `LO N I`, `SH (N, I) J` | the tables of `CNames` |
| 20 to 23 | `TY`, `APP`, `FST`, `SND` | the tables of `CTables` |

The facts 7, 8, 11, 12, 13 are read as implications ("if the input is the code of a typed object, the output
is the code of the result"), so their rules have no typing premises. The facts of the tables are read as
existence statements, and their rules have typing premises (`SkTy`, `CloTy`).

`SemT t`: the meaning of a fact. `Constructive.HornClauses.Sound`: every rule preserves `SemT`.
`Constructive.HornClauses.Complete`: every true fact of the tables is derivable.
-/

namespace Constructive

open Constructible Constructible.Modal

/-- The length of the right spine: the number of a numeral. -/
def T.tag : T → Nat
  | .leaf => 0
  | .node _ b => b.tag + 1

/-- The name of the closed skeleton `s` with the bound `k` of its leaves. -/
def cnumT {σ : MSh} (k : Nat) (s : Sk Nat [] σ) : T := .node (T.num k) (encSk s)

/-! ## The meaning of the facts -/

def SemNat (I : T) : Prop := ∃ n, I = T.num n
def SemLt (I K : T) : Prop := ∃ i k, I = T.num i ∧ K = T.num k ∧ i < k
def SemAdd (A B C : T) : Prop := ∃ a b, A = T.num a ∧ B = T.num b ∧ C = T.num (a + b)
def SemSh (S : T) : Prop := ∃ σ, S = encSh σ
def SemCtx (G : T) : Prop := ∃ Γ, G = encCtx Γ
def SemVar (G S I : T) : Prop := ∃ Γ σ, ∃ x : Var Γ σ, G = encCtx Γ ∧ S = encSh σ ∧ I = T.num x.idx
def SemSk (G S C : T) : Prop := ∃ Γ σ, ∃ c : Sk Nat Γ σ, G = encCtx Γ ∧ S = encSh σ ∧ C = encSk c
def SemSkLt (K C : T) : Prop := ∀ Γ σ (c : Sk Nat Γ σ) k, K = T.num k → C = encSk c → c.Lt k
def SemShift (K C C' : T) : Prop :=
  ∀ Γ σ (c : Sk Nat Γ σ) k, K = T.num k → C = encSk c → C' = encSk (c.map fun i => i + k)
def SemEnv (G Θ : T) : Prop := ∃ Γ, ∃ θ : CEnv Nat Γ, G = encCtx Γ ∧ Θ = encEnv θ
def SemClo (S Q : T) : Prop := ∃ σ, ∃ q : Clo Nat σ, S = encSh σ ∧ Q = encClo q
def SemLook (Θ I A : T) : Prop :=
  ∀ Γ (θ : CEnv Nat Γ) σ (x : Var Γ σ), Θ = encEnv θ → I = T.num x.idx → A = encClo (θ σ x)
def SemItr (S F Z R : T) : Prop :=
  ∀ σ (f : Clo Nat (.arr σ σ)) (z : Clo Nat σ), S = encSh σ → F = encClo f → Z = encClo z →
    ∃ k, R = encClo (itr (Clo.app f) z k)
def SemStep (Q Q' : T) : Prop := ∀ σ (q : Clo Nat σ), Q = encClo q → ∃ q' : Clo Nat σ, Q' = encClo q' ∧ Step q q'
def SemRed (Q Q' : T) : Prop := ∃ q q' : Clo Nat .ty, Q = encClo q ∧ Q' = encClo q' ∧ Red q q'
def SemNx (Q Q' : T) : Prop := ∃ q q' : Clo Nat .ty, Q = encClo q ∧ Q' = encClo q' ∧ Nx q q'
def SemBs (Q I : T) : Prop := ∃ (q : Clo Nat .ty) (a : Nat), Q = encClo q ∧ I = T.num a ∧ Bs q a
def SemCODE (S N : T) : Prop := ∃ σ k, ∃ s : Sk Nat [] σ, s.Lt k ∧ S = encSh σ ∧ N = cnumT k s
def SemLO (N I : T) : Prop := ∃ σ k, ∃ s : Sk Nat [] σ, ∃ i, i < k ∧ N = cnumT k s ∧ I = T.num i
def SemSH (N I J : T) : Prop := ∃ σ k, ∃ s : Sk Nat [] σ, ∃ i, N = cnumT k s ∧ I = T.num i ∧ J = T.num (i + k)
def SemTY (N Q : T) : Prop := ∃ k, ∃ s : Sk Nat [] .ty, N = cnumT k s ∧ Q = encClo (.mk s CEnv.nil)
def SemAPP (S U N N' N'' : T) : Prop :=
  ∃ σ τ k, ∃ s : Sk Nat [] (.arr σ τ), ∃ k', ∃ s' : Sk Nat [] σ, S = encSh σ ∧ U = encSh τ ∧ N = cnumT k s ∧
    N' = cnumT k' s' ∧ N'' = cnumT (k + k') (.app s (s'.map fun i => i + k))
def SemFST (S U N N' : T) : Prop :=
  ∃ σ τ k, ∃ s : Sk Nat [] (.prod σ τ), S = encSh σ ∧ U = encSh τ ∧ N = cnumT k s ∧ N' = cnumT k (.fst s)
def SemSND (S U N N' : T) : Prop :=
  ∃ σ τ k, ∃ s : Sk Nat [] (.prod σ τ), S = encSh σ ∧ U = encSh τ ∧ N = cnumT k s ∧ N' = cnumT k (.snd s)

/-- The predicate on nodes given by a relation between the two children; it fails at a leaf. -/
def T.OnNode (R : T → T → Prop) : T → Prop
  | .leaf => False
  | .node a b => R a b

/-- The meanings of the facts, in the order of their tags. -/
def semTable : List (T → Prop) :=
  [SemNat,
   T.OnNode SemLt,
   T.OnNode fun A => T.OnNode (SemAdd A),
   SemSh,
   SemCtx,
   T.OnNode fun G => T.OnNode (SemVar G),
   T.OnNode fun G => T.OnNode (SemSk G),
   T.OnNode SemSkLt,
   T.OnNode fun K => T.OnNode (SemShift K),
   T.OnNode SemEnv,
   T.OnNode SemClo,
   T.OnNode fun Θ => T.OnNode (SemLook Θ),
   T.OnNode fun S => T.OnNode fun F => T.OnNode (SemItr S F),
   T.OnNode SemStep,
   T.OnNode SemRed,
   T.OnNode SemNx,
   T.OnNode SemBs,
   T.OnNode SemCODE,
   T.OnNode SemLO,
   T.OnNode fun NI J => T.OnNode (fun N I => SemSH N I J) NI,
   T.OnNode SemTY,
   T.OnNode fun SU M => T.OnNode (fun S U => T.OnNode (fun NN N'' => T.OnNode (fun N N' => SemAPP S U N N' N'') NN) M) SU,
   T.OnNode fun SU M => T.OnNode (fun S U => T.OnNode (SemFST S U) M) SU,
   T.OnNode fun SU M => T.OnNode (fun S U => T.OnNode (SemSND S U) M) SU]

/-- The meaning of the facts with a given tag. A number that is no tag has no true facts. -/
def SemAt (n : Nat) : T → Prop := semTable[n]?.getD fun _ => False

/-- **The meaning of a fact.** -/
def SemT : T → Prop
  | .leaf => False
  | .node tg x => SemAt tg.tag x

/-- The premises hold. -/
def AllSem (ts : List T) : List Pat → Prop
  | [] => True
  | p :: ps => SemT (p.inst ts) ∧ AllSem ts ps

/-- The rule preserves the meaning. -/
def RuleSound (r : Rule) : Prop := ∀ ts : List T, AllSem ts r.prem → SemT (r.concl.inst ts)

theorem allSem_of {ts : List T} : ∀ {ps : List Pat}, (∀ p ∈ ps, SemT (p.inst ts)) → AllSem ts ps
  | [], _ => trivial
  | p :: _, h => ⟨h p (List.mem_cons_self ..), allSem_of fun q hq => h q (List.mem_cons_of_mem _ hq)⟩

theorem Der.sem {rs : List Rule} (hs : ∀ r ∈ rs, RuleSound r) {t : T} (d : Der rs t) : SemT t := by
  induction d with
  | mk r ts hr _ _ ih => exact hs r hr ts (allSem_of ih)

/-! ## Patterns -/

namespace Pg

abbrev v (i : Nat) : Pat := .var i
abbrev nd (a b : Pat) : Pat := .node a b
abbrev fact (tag : Nat) (x : Pat) : Pat := .node (.num tag) x
abbrev sc (a : Pat) : Pat := .node .leaf a
abbrev lf : Pat := .leaf

abbrev pSmall : Pat := .node (.num 0) .leaf
abbrev pTy : Pat := .node (.num 1) .leaf
abbrev pArr (a b : Pat) : Pat := .node (.num 2) (.node a b)
abbrev pProd (a b : Pat) : Pat := .node (.num 3) (.node a b)

abbrev kVar (i : Pat) : Pat := .node (.num 0) i
abbrev kLam (b : Pat) : Pat := .node (.num 1) b
abbrev kApp (s f a : Pat) : Pat := .node (.num 2) (.node s (.node f a))
abbrev kWk (c : Pat) : Pat := .node (.num 3) c
abbrev kStar : Pat := .node (.num 4) .leaf
abbrev kBase (i : Pat) : Pat := .node (.num 5) i
abbrev kNxt (c : Pat) : Pat := .node (.num 6) c
abbrev kSup2 (a b : Pat) : Pat := .node (.num 7) (.node a b)
abbrev kIter (s z f : Pat) : Pat := .node (.num 8) (.node s (.node z f))
abbrev kPair (a b : Pat) : Pat := .node (.num 9) (.node a b)
abbrev kFst (t p : Pat) : Pat := .node (.num 10) (.node t p)
abbrev kSnd (s p : Pat) : Pat := .node (.num 11) (.node s p)
abbrev kBot (s : Pat) : Pat := .node (.num 12) s

abbrev cMk (g c th : Pat) : Pat := .node (.num 0) (.node g (.node c th))
abbrev cApp (s f a : Pat) : Pat := .node (.num 1) (.node s (.node f a))
abbrev cFst (t p : Pat) : Pat := .node (.num 2) (.node t p)
abbrev cSnd (s p : Pat) : Pat := .node (.num 3) (.node s p)

abbrev fNat (i : Pat) : Pat := fact 0 i
abbrev fLt (i k : Pat) : Pat := fact 1 (nd i k)
abbrev fAdd (a b c : Pat) : Pat := fact 2 (nd a (nd b c))
abbrev fSh (s : Pat) : Pat := fact 3 s
abbrev fCtx (g : Pat) : Pat := fact 4 g
abbrev fVar (g s i : Pat) : Pat := fact 5 (nd g (nd s i))
abbrev fSk (g s c : Pat) : Pat := fact 6 (nd g (nd s c))
abbrev fSkLt (k c : Pat) : Pat := fact 7 (nd k c)
abbrev fShift (k c c' : Pat) : Pat := fact 8 (nd k (nd c c'))
abbrev fEnv (g th : Pat) : Pat := fact 9 (nd g th)
abbrev fClo (s q : Pat) : Pat := fact 10 (nd s q)
abbrev fLook (th i a : Pat) : Pat := fact 11 (nd th (nd i a))
abbrev fItr (s f z r : Pat) : Pat := fact 12 (nd s (nd f (nd z r)))
abbrev fStep (q q' : Pat) : Pat := fact 13 (nd q q')
abbrev fRed (q q' : Pat) : Pat := fact 14 (nd q q')
abbrev fNx (q q' : Pat) : Pat := fact 15 (nd q q')
abbrev fBs (q i : Pat) : Pat := fact 16 (nd q i)
abbrev fCODE (s n : Pat) : Pat := fact 17 (nd s n)
abbrev fLO (n i : Pat) : Pat := fact 18 (nd n i)
abbrev fSH (n i j : Pat) : Pat := fact 19 (nd (nd n i) j)
abbrev fTY (n q : Pat) : Pat := fact 20 (nd n q)
abbrev fAPP (s u n n' n'' : Pat) : Pat := fact 21 (nd (nd s u) (nd (nd n n') n''))
abbrev fFST (s u n n' : Pat) : Pat := fact 22 (nd (nd s u) (nd n n'))
abbrev fSND (s u n n' : Pat) : Pat := fact 23 (nd (nd s u) (nd n n'))

/-! ## The rules -/

-- numerals
def nat0 : Rule := ⟨0, [], fNat lf⟩
def nat1 : Rule := ⟨1, [fNat (v 0)], fNat (sc (v 0))⟩
def lt0 : Rule := ⟨1, [fNat (v 0)], fLt lf (sc (v 0))⟩
def lt1 : Rule := ⟨2, [fLt (v 0) (v 1)], fLt (sc (v 0)) (sc (v 1))⟩
def add0 : Rule := ⟨1, [fNat (v 0)], fAdd (v 0) lf (v 0)⟩
def add1 : Rule := ⟨3, [fAdd (v 0) (v 1) (v 2)], fAdd (v 0) (sc (v 1)) (sc (v 2))⟩

-- shapes, contexts, variables
def shSmall : Rule := ⟨0, [], fSh pSmall⟩
def shTy : Rule := ⟨0, [], fSh pTy⟩
def shArr : Rule := ⟨2, [fSh (v 0), fSh (v 1)], fSh (pArr (v 0) (v 1))⟩
def shProd : Rule := ⟨2, [fSh (v 0), fSh (v 1)], fSh (pProd (v 0) (v 1))⟩
def ctx0 : Rule := ⟨0, [], fCtx lf⟩
def ctx1 : Rule := ⟨2, [fSh (v 0), fCtx (v 1)], fCtx (nd (v 0) (v 1))⟩
def var0 : Rule := ⟨2, [fSh (v 0), fCtx (v 1)], fVar (nd (v 0) (v 1)) (v 0) lf⟩
def var1 : Rule := ⟨4, [fVar (v 0) (v 1) (v 2), fSh (v 3)], fVar (nd (v 3) (v 0)) (v 1) (sc (v 2))⟩

-- skeletons: `G = v 0`
def skVar : Rule := ⟨3, [fVar (v 0) (v 1) (v 2)], fSk (v 0) (v 1) (kVar (v 2))⟩
def skLam : Rule := ⟨4, [fSk (nd (v 1) (v 0)) (v 2) (v 3)], fSk (v 0) (pArr (v 1) (v 2)) (kLam (v 3))⟩
def skApp : Rule :=
  ⟨5, [fSk (v 0) (pArr (v 1) (v 2)) (v 3), fSk (v 0) (v 1) (v 4)], fSk (v 0) (v 2) (kApp (v 1) (v 3) (v 4))⟩
def skWk : Rule := ⟨4, [fSk (v 0) (v 2) (v 3), fSh (v 1)], fSk (nd (v 1) (v 0)) (v 2) (kWk (v 3))⟩
def skStar : Rule := ⟨1, [fCtx (v 0)], fSk (v 0) pSmall kStar⟩
def skBase : Rule := ⟨2, [fCtx (v 0), fNat (v 1)], fSk (v 0) pTy (kBase (v 1))⟩
def skNxt : Rule := ⟨2, [fSk (v 0) pTy (v 1)], fSk (v 0) pTy (kNxt (v 1))⟩
def skSup2 : Rule :=
  ⟨4, [fSk (v 0) (v 1) (v 2), fSk (v 0) (v 1) (v 3)], fSk (v 0) (v 1) (kSup2 (v 2) (v 3))⟩
def skIter : Rule :=
  ⟨4, [fSk (v 0) (v 1) (v 2), fSk (v 0) (pArr (v 1) (v 1)) (v 3)], fSk (v 0) (v 1) (kIter (v 1) (v 2) (v 3))⟩
def skPair : Rule :=
  ⟨5, [fSk (v 0) (v 1) (v 3), fSk (v 0) (v 2) (v 4)], fSk (v 0) (pProd (v 1) (v 2)) (kPair (v 3) (v 4))⟩
def skFst : Rule := ⟨4, [fSk (v 0) (pProd (v 1) (v 2)) (v 3)], fSk (v 0) (v 1) (kFst (v 2) (v 3))⟩
def skSnd : Rule := ⟨4, [fSk (v 0) (pProd (v 1) (v 2)) (v 3)], fSk (v 0) (v 2) (kSnd (v 1) (v 3))⟩
def skBot : Rule := ⟨2, [fCtx (v 0), fSh (v 1)], fSk (v 0) (v 1) (kBot (v 1))⟩

-- the bound of the leaves: `K = v 0`
def ltVar : Rule := ⟨2, [], fSkLt (v 0) (kVar (v 1))⟩
def ltLam : Rule := ⟨2, [fSkLt (v 0) (v 1)], fSkLt (v 0) (kLam (v 1))⟩
def ltApp : Rule := ⟨4, [fSkLt (v 0) (v 2), fSkLt (v 0) (v 3)], fSkLt (v 0) (kApp (v 1) (v 2) (v 3))⟩
def ltWk : Rule := ⟨2, [fSkLt (v 0) (v 1)], fSkLt (v 0) (kWk (v 1))⟩
def ltStar : Rule := ⟨1, [], fSkLt (v 0) kStar⟩
def ltBase : Rule := ⟨2, [fLt (v 1) (v 0)], fSkLt (v 0) (kBase (v 1))⟩
def ltNxt : Rule := ⟨2, [fSkLt (v 0) (v 1)], fSkLt (v 0) (kNxt (v 1))⟩
def ltSup2 : Rule := ⟨3, [fSkLt (v 0) (v 1), fSkLt (v 0) (v 2)], fSkLt (v 0) (kSup2 (v 1) (v 2))⟩
def ltIter : Rule := ⟨4, [fSkLt (v 0) (v 2), fSkLt (v 0) (v 3)], fSkLt (v 0) (kIter (v 1) (v 2) (v 3))⟩
def ltPair : Rule := ⟨3, [fSkLt (v 0) (v 1), fSkLt (v 0) (v 2)], fSkLt (v 0) (kPair (v 1) (v 2))⟩
def ltFst : Rule := ⟨3, [fSkLt (v 0) (v 2)], fSkLt (v 0) (kFst (v 1) (v 2))⟩
def ltSnd : Rule := ⟨3, [fSkLt (v 0) (v 2)], fSkLt (v 0) (kSnd (v 1) (v 2))⟩
def ltBot : Rule := ⟨2, [], fSkLt (v 0) (kBot (v 1))⟩

-- the shift of the leaves: `K = v 0`
def shVar : Rule := ⟨2, [], fShift (v 0) (kVar (v 1)) (kVar (v 1))⟩
def shLam : Rule := ⟨3, [fShift (v 0) (v 1) (v 2)], fShift (v 0) (kLam (v 1)) (kLam (v 2))⟩
def shApp : Rule :=
  ⟨6, [fShift (v 0) (v 2) (v 3), fShift (v 0) (v 4) (v 5)],
    fShift (v 0) (kApp (v 1) (v 2) (v 4)) (kApp (v 1) (v 3) (v 5))⟩
def shWk : Rule := ⟨3, [fShift (v 0) (v 1) (v 2)], fShift (v 0) (kWk (v 1)) (kWk (v 2))⟩
def shStar : Rule := ⟨1, [], fShift (v 0) kStar kStar⟩
def shBase : Rule := ⟨3, [fAdd (v 1) (v 0) (v 2)], fShift (v 0) (kBase (v 1)) (kBase (v 2))⟩
def shNxt : Rule := ⟨3, [fShift (v 0) (v 1) (v 2)], fShift (v 0) (kNxt (v 1)) (kNxt (v 2))⟩
def shSup2 : Rule :=
  ⟨5, [fShift (v 0) (v 1) (v 2), fShift (v 0) (v 3) (v 4)],
    fShift (v 0) (kSup2 (v 1) (v 3)) (kSup2 (v 2) (v 4))⟩
def shIter : Rule :=
  ⟨6, [fShift (v 0) (v 2) (v 3), fShift (v 0) (v 4) (v 5)],
    fShift (v 0) (kIter (v 1) (v 2) (v 4)) (kIter (v 1) (v 3) (v 5))⟩
def shPair : Rule :=
  ⟨5, [fShift (v 0) (v 1) (v 2), fShift (v 0) (v 3) (v 4)],
    fShift (v 0) (kPair (v 1) (v 3)) (kPair (v 2) (v 4))⟩
def shFst : Rule := ⟨4, [fShift (v 0) (v 2) (v 3)], fShift (v 0) (kFst (v 1) (v 2)) (kFst (v 1) (v 3))⟩
def shSnd : Rule := ⟨4, [fShift (v 0) (v 2) (v 3)], fShift (v 0) (kSnd (v 1) (v 2)) (kSnd (v 1) (v 3))⟩
def shBot : Rule := ⟨2, [], fShift (v 0) (kBot (v 1)) (kBot (v 1))⟩

-- environments and closures
def env0 : Rule := ⟨0, [], fEnv lf lf⟩
def env1 : Rule := ⟨4, [fClo (v 0) (v 2), fEnv (v 1) (v 3)], fEnv (nd (v 0) (v 1)) (nd (v 2) (v 3))⟩
def cloMk : Rule := ⟨4, [fSk (v 0) (v 1) (v 2), fEnv (v 0) (v 3)], fClo (v 1) (cMk (v 0) (v 2) (v 3))⟩
def cloApp : Rule :=
  ⟨4, [fClo (pArr (v 0) (v 1)) (v 2), fClo (v 0) (v 3)], fClo (v 1) (cApp (v 0) (v 2) (v 3))⟩
def cloFst : Rule := ⟨3, [fClo (pProd (v 0) (v 1)) (v 2)], fClo (v 0) (cFst (v 1) (v 2))⟩
def cloSnd : Rule := ⟨3, [fClo (pProd (v 0) (v 1)) (v 2)], fClo (v 1) (cSnd (v 0) (v 2))⟩

-- the value of a variable, the iterates
def look0 : Rule := ⟨2, [], fLook (nd (v 0) (v 1)) lf (v 0)⟩
def look1 : Rule := ⟨4, [fLook (v 0) (v 1) (v 2)], fLook (nd (v 3) (v 0)) (sc (v 1)) (v 2)⟩
def itr0 : Rule := ⟨3, [], fItr (v 0) (v 1) (v 2) (v 2)⟩
def itr1 : Rule := ⟨4, [fItr (v 0) (v 1) (v 2) (v 3)], fItr (v 0) (v 1) (v 2) (cApp (v 0) (v 1) (v 3))⟩

-- the 14 head steps: `G = v 0`, `Θ = v 1`
def stVar : Rule := ⟨4, [fLook (v 1) (v 2) (v 3)], fStep (cMk (v 0) (kVar (v 2)) (v 1)) (v 3)⟩
def stApp : Rule :=
  ⟨5, [], fStep (cMk (v 0) (kApp (v 2) (v 3) (v 4)) (v 1)) (cApp (v 2) (cMk (v 0) (v 3) (v 1)) (cMk (v 0) (v 4) (v 1)))⟩
def stWk : Rule :=
  ⟨5, [], fStep (cMk (nd (v 2) (v 0)) (kWk (v 3)) (nd (v 4) (v 1))) (cMk (v 0) (v 3) (v 1))⟩
def stBeta : Rule :=
  ⟨5, [], fStep (cApp (v 2) (cMk (v 0) (kLam (v 3)) (v 1)) (v 4)) (cMk (nd (v 2) (v 0)) (v 3) (nd (v 4) (v 1)))⟩
def stSup2l : Rule := ⟨4, [], fStep (cMk (v 0) (kSup2 (v 2) (v 3)) (v 1)) (cMk (v 0) (v 2) (v 1))⟩
def stSup2r : Rule := ⟨4, [], fStep (cMk (v 0) (kSup2 (v 2) (v 3)) (v 1)) (cMk (v 0) (v 3) (v 1))⟩
def stIter : Rule :=
  ⟨6, [fItr (v 2) (cMk (v 0) (v 4) (v 1)) (cMk (v 0) (v 3) (v 1)) (v 5)],
    fStep (cMk (v 0) (kIter (v 2) (v 3) (v 4)) (v 1)) (v 5)⟩
def stFst : Rule := ⟨4, [], fStep (cMk (v 0) (kFst (v 2) (v 3)) (v 1)) (cFst (v 2) (cMk (v 0) (v 3) (v 1)))⟩
def stSnd : Rule := ⟨4, [], fStep (cMk (v 0) (kSnd (v 2) (v 3)) (v 1)) (cSnd (v 2) (cMk (v 0) (v 3) (v 1)))⟩
def stPairl : Rule :=
  ⟨5, [], fStep (cFst (v 2) (cMk (v 0) (kPair (v 3) (v 4)) (v 1))) (cMk (v 0) (v 3) (v 1))⟩
def stPairr : Rule :=
  ⟨5, [], fStep (cSnd (v 2) (cMk (v 0) (kPair (v 3) (v 4)) (v 1))) (cMk (v 0) (v 4) (v 1))⟩
def stAppc : Rule := ⟨4, [fStep (v 0) (v 1)], fStep (cApp (v 2) (v 0) (v 3)) (cApp (v 2) (v 1) (v 3))⟩
def stFstc : Rule := ⟨3, [fStep (v 0) (v 1)], fStep (cFst (v 2) (v 0)) (cFst (v 2) (v 1))⟩
def stSndc : Rule := ⟨3, [fStep (v 0) (v 1)], fStep (cSnd (v 2) (v 0)) (cSnd (v 2) (v 1))⟩

-- the tables of `Tables`
def red0 : Rule := ⟨1, [fClo pTy (v 0)], fRed (v 0) (v 0)⟩
def red1 : Rule := ⟨3, [fClo pTy (v 0), fStep (v 0) (v 1), fRed (v 1) (v 2)], fRed (v 0) (v 2)⟩
def nx : Rule :=
  ⟨3, [fClo pTy (cMk (v 0) (kNxt (v 1)) (v 2))], fNx (cMk (v 0) (kNxt (v 1)) (v 2)) (cMk (v 0) (v 1) (v 2))⟩
def bs : Rule :=
  ⟨3, [fClo pTy (cMk (v 0) (kBase (v 1)) (v 2))], fBs (cMk (v 0) (kBase (v 1)) (v 2)) (v 1)⟩

-- the tables of `CNames`: `S = v 0`, `K = v 1`, `C = v 2`
def code : Rule :=
  ⟨3, [fSk lf (v 0) (v 2), fSkLt (v 1) (v 2), fNat (v 1)], fCODE (v 0) (nd (v 1) (v 2))⟩
def lo : Rule := ⟨4, [fSk lf (v 0) (v 2), fLt (v 3) (v 1)], fLO (nd (v 1) (v 2)) (v 3)⟩
def sh : Rule := ⟨5, [fSk lf (v 0) (v 2), fAdd (v 3) (v 1) (v 4)], fSH (nd (v 1) (v 2)) (v 3) (v 4)⟩

-- the tables of `CTables`
def ty : Rule := ⟨2, [fSk lf pTy (v 1), fNat (v 0)], fTY (nd (v 0) (v 1)) (cMk lf (v 1) lf)⟩
def app : Rule :=
  ⟨8, [fSk lf (pArr (v 0) (v 1)) (v 3), fSk lf (v 0) (v 5), fShift (v 2) (v 5) (v 6), fAdd (v 2) (v 4) (v 7)],
    fAPP (v 0) (v 1) (nd (v 2) (v 3)) (nd (v 4) (v 5)) (nd (v 7) (kApp (v 0) (v 3) (v 6)))⟩
def fst : Rule :=
  ⟨4, [fSk lf (pProd (v 0) (v 1)) (v 3), fNat (v 2)],
    fFST (v 0) (v 1) (nd (v 2) (v 3)) (nd (v 2) (kFst (v 1) (v 3)))⟩
def snd : Rule :=
  ⟨4, [fSk lf (pProd (v 0) (v 1)) (v 3), fNat (v 2)],
    fSND (v 0) (v 1) (nd (v 2) (v 3)) (nd (v 2) (kSnd (v 0) (v 3)))⟩

end Pg

open Pg in
/-- **The program of the tables.** -/
def prog : List Rule :=
  [nat0, nat1, lt0, lt1, add0, add1, shSmall, shTy, shArr, shProd, ctx0, ctx1, var0, var1,
   skVar, skLam, skApp, skWk, skStar, skBase, skNxt, skSup2, skIter, skPair, skFst, skSnd, skBot,
   ltVar, ltLam, ltApp, ltWk, ltStar, ltBase, ltNxt, ltSup2, ltIter, ltPair, ltFst, ltSnd, ltBot,
   shVar, shLam, shApp, shWk, shStar, shBase, shNxt, shSup2, shIter, shPair, shFst, shSnd, shBot,
   env0, env1, cloMk, cloApp, cloFst, cloSnd, look0, look1, itr0, itr1,
   stVar, stApp, stWk, stBeta, stSup2l, stSup2r, stIter, stFst, stSnd, stPairl, stPairr, stAppc, stFstc,
   stSndc, red0, red1, nx, bs, code, lo, sh, ty, app, fst, snd]

theorem prog_ok : ∀ r ∈ prog, r.Ok := by decide

/-! ## Facts as trees -/

/-- The fact with the tag `n` and the arguments `x`. -/
abbrev T.fact (n : Nat) (x : T) : T := .node (T.num n) x

end Constructive
