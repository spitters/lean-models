# Sheaves of setoids, and a sheaf model of type theory

Let `K` be a preorder. A type is a setoid at every element of `K` (a *stage*), with a restriction relation between the setoids
of two stages. No theorem on this page uses an axiom: neither `propext`, nor `Quot.sound`, nor `Classical.choice`.

## Sheaves (`Sheaf`)

The presheaves of setoids on `K` form a [category with families](Presheaf.lean) in which the laws of substitution hold by
`rfl`; restriction is a relation, as in the work of [Pédrot][pedrot]. Let `j` be a [Lawvere–Tierney topology](Topology.lean)
([Mac Lane and Moerdijk][maclane]).

* The presheaves have indexed W-types, [`Ty.W`](W.lean), with a recursor whose motive depends on the tree and whose
  computation rule holds up to the equality of the motive: [`Tm.elim`, `Tm.elim_sup`](W.lean). They are stable under
  substitution up to isomorphism, [`Ty.W.subIso`](WSubstitution.lean); a mutual block is an index. Accessibility eliminates
  into types: [`Tm.accRec`, `Tm.accRec_step`](PresheafAcc.lean). Over a small preorder the universe of presheaves has a
  code for them, a code of indexed trees [`Code.iw`](Code.lean) that decodes to the W-type:
  [`ElCode.codeWIso`](PresheafUniverseWIso.lean).
* The recursor commutes with substitution, [`Tm.elim_sub`](WSubstitutionElim.lean), and the isomorphisms `Ty.W.subIso`
  are the identity at the identity and compose: [`Ty.W.subIso_id_to`, `Ty.W.subIso_comp_to`](WSubstitutionElim.lean).
  The codes of `Σ`, `Π` and W-types are stable under substitution:
  [`codeSigma_sub`, `codePi_sub`, `codeW_sub`](PresheafUniverseWSubstitution.lean).
* Sheaves are closed under `Π`, `Σ` and identity types: [`IsSheaf.pi`, `IsSheaf.sigma`, `IsSheaf.id`](Basic.lean).
  They are not closed under the W-type of presheaves: take one index, one shape and one position, all sheaves for the
  topology in which every sieve is dense; then `Ty.W` of these data is not a sheaf, [`W_not_sheaf`](WNotSheaf.lean).
  The W-types of sheaves have nodes that glue: [`Sheaf.Glue`](Glue/W.lean).
* Every type has a sheafification, [`IsSheaf.sheafify`](Sheafification.lean), with a dependent eliminator into sheaves:
  [`sheafInd`, `sheafInd_eta`, `sheafInd_unique`](Sheafification.lean). It is a modality in the sense of
  [Rijke, Shulman and Spitters][modalities].
* The closed sieves are a sheaf and classify the closed predicates:
  [`ClosedPred.ofChar_char`, `ClosedPred.char_ofChar`](Classifier.lean).
* There is a universe of sheaves that is itself a sheaf, [`IsSheaf.sheafUniverse`](Universe.lean): a compatible family
  of codes has an amalgamation, unique up to the equality of the universe ([`glueCode_amalg`, `glueCode_unique`](Universe.lean)).
  It has codes for `Σ`, for identity types and, over a small preorder, for `Π`, of codes that carry their sheaf structure:
  [`ElSheaf.sigmaIso`, `ElSheaf.idIso`, `ElSheaf.piIso`](Universe.lean). Such codes are used by
  [Coquand, Ruch and Sattler][sheafmodels]; the equality of codes is that of [observational type theory][ott].
* The sieves that are stable under double negation form a sheaf with classical logic:
  [`IsSheaf.omegaStable`, `stable_dne`, `stable_em`](Classical.lean). That *all* propositions of the sheaves for the dense
  topology have this property follows from excluded middle in Lean, [`doubleNegElim_of_em`](Classical.lean), and implies it,
  [`dne_of_doubleNegElim`](Classical.lean).

## A model with `propext` and double-negation elimination (`SheafModel`)

Let `F` be the following fragment of the type theory [`TypeTheory.Der`](../Constructive/TypeTheory/Syntax.lean),
[`Der.InFragment 5`](../SheafModel/Fragment.lean): sorts, `Π`-types into `Prop` with `β` and `η`, definitional proof irrelevance,
equality with its recursor, the natural numbers with their recursor, and binary sums and the unit type in `Type`. Let `A` be a
proposition of Lean. The topology [`Topology.friedman A`](../SheafModel/FriedmanTopology.lean) is `j_A(S) = (S ⇒ A) ⇒ A`; for
`A = False` it is double negation.

* The sheaves for `Topology.friedman A` form a model of `F`:
  [`friedmanFragmentModel`](../SheafModel/Transfer.lean). `Prop` is interpreted by the closed sieves, and the five levels above
  it by the small sheaves in five universes of Lean. Every level is an element of the next one, and every type of a level is a
  type of the next one: [`sheafTowerUniv`](../SheafModel/UniverseCode.lean), [`sheafTowerLift`](../SheafModel/Cumulativity.lean).
* A natural number of the model is locally a numeral, and an element of a sum is locally an injection. The recursors are
  defined on a cover and glued: [`localNatRec`, `localSumRec`](../SheafModel/Recursor.lean).
* The two sides of an equation derivable in `F` have equal values: [`soundness`](../SheafModel/Soundness.lean).
* The propositions of the model satisfy `((P → A) → A) → P`: [`friedmanFragmentModel_boolean`](../SheafModel/Transfer.lean).
  So `propext` and double-negation elimination have proofs in it: [`valid_propext_dne`](../SheafModel/ClassicalAxioms.lean).

Take for `A` the statement `∃ j, f k j = g k j`. An element of the interpretation of falsity is then a proof of this statement.
This gives a form of [Friedman's theorem][friedman] for `F`.

* If `F` derives `∀ x : ℕ, ∃ y : ℕ, a x y = b x y` from `propext` and double-negation elimination, and `a` and `b` compute `f`
  and `g` at all numerals in `F`, then for every `k` there is a `j` with `f k j = g k j`:
  [`pi02_of_propext_dne`](../SheafModel/ClassicalTransfer.lean). For one existential statement this is
  [`sigma01_of_propext_dne`](../SheafModel/ClassicalTransfer.lean).
* `F` does not derive `∀ P : Prop, P` from these axioms: [`consistent_propext_dne`](../SheafModel/ClassicalTransfer.lean).

## Full models, and the presheaf model as one

[`FullModel Goal K n`](../SheafModel/FullModel.lean) is a class of models over a preorder `K` with `n` universes of
types above the propositions: `Π`, `Σ`, sums, a unit, equality, natural numbers, quotients, indexed W-types with a
recursor into every level, accessibility with a recursor into every level, and a code in each universe for the levels
below it. Every operation has one clause for its restriction along the order, and the computation rules hold up to the
relation of the model. The class contains no proof of a theorem of the type theory; soundness is the next section.

* Derived facts: [`FullPi.pi_eta`, `FullPi.lam_along`, `FullAcc.toAccProp`](../SheafModel/FullModelLemmas.lean).
* The presheaves of setoids over a preorder form a full model with one universe:
  [`presheafFull`](../SheafModel/PresheafFull.lean). Its parts are in the files `SheafModel/Presheaf*.lean`. The code of
  a `Π`-type records the restriction maps of the codomain, [`piT`](../SheafModel/PresheafPi.lean), so that equal codes
  have related applications.
* Over the preorder with one point this is the model of setoids: [`setoidFull`](../SheafModel/PresheafFull.lean). Two
  different numerals are not related: [`presheafFull_num_inj`](../SheafModel/PresheafFull.lean).
* The values of the operations at closed examples are checked in [`PresheafTests`](../SheafModel/PresheafTests.lean).

All of these are proved without axioms.

## Soundness of the type theory in every full model

The type theory is the judgement [`Der`](../Constructive/TypeTheory/Syntax.lean) (`Π`, `Σ`, equality, natural numbers,
quotients, sums, a unit, a sort for every level; it has no rule for W-types). Let `M` be a full model with `n`
universes, over any preorder.

* A term has a value at a stage and a valuation, an element of a code or a code:
  [`Canon`, `Denotes`, `DenotesTy`](../SheafModel/FullDenotation.lean). The value is defined by recursion on the term, as
  a relation. Terms with the same skeleton have related values
  ([`canon_coh`](../SheafModel/FullCanonCoherence.lean)), and the values are stable under restriction, renaming and
  substitution ([`canon_res`](../SheafModel/FullCanonRestriction.lean),
  [`canon_ren`](../SheafModel/FullCanonRenaming.lean),
  [`denotes_subst_both`](../SheafModel/FullCanonSubstitution.lean)).
* A derivation `d` of `Γ ⊢ a ≡ b : A` that is within `n` universes has an interpretation in `M`:
  [`interp`](../SheafModel/FullSoundness.lean). At every stage and every valid valuation of `Γ`, the terms `a` and `b`
  denote related elements of a code that `A` denotes, or, when `A` is a sort, equal codes:
  [`soundness`](../SheafModel/FullSoundness.lean). A judgement `Γ ⊢ A : Sort l` is interpreted as a judgement of types
  at every level `l`, also when the model has no universe of level `l`.
* [`Der.Within n`](../SheafModel/FullWithin.lean) says what a derivation asks of `n`: a sort `Sort l` that occurs as a
  term has `l < n`; the rules of quotients need `0 < n`; a variable of a
  type `Sort l` is substituted only when `l < n`. It is decidable, and a derivation within `n` universes is within
  every larger number: [`Der.decWithin`, `Der.Within.mono`](../SheafModel/FullWithinLemmas.lean). Every derivation `d` has
  a least such number, `d.universes`: [`Der.within_iff`, `Der.within_some`](../SheafModel/FullWithinSome.lean).
* A derivation whose levels are bounded by `N` (`Der.Bounded N`) is within `N - 1` universes:
  [`Der.Bounded.within`](../SheafModel/FullBounded.lean). So a model with `n` universes interprets the derivations
  bounded by `n + 1`: [`interpBounded`, `soundness_bounded`,
  `consistency_bounded`](../SheafModel/FullSoundnessBounded.lean).
* The theory has the natural numbers, sums and the unit type as inductive types. The class has indexed W-types
  (`FullW`); soundness concerns the syntax, which has no rule for them.
* If `M` has a stage, then no closed term of `0 = 1` is derivable within `n`, up to the proposition `Goal` of the
  model, and derivably equal numerals are equal up to `Goal`:
  [`consistency`, `numerals_sound`](../SheafModel/FullConsistency.lean).
* For the presheaf model over a preorder and for the model of setoids, which have one universe:
  [`presheaf_soundness`, `presheaf_consistency`, `consistency_one`,
  `numerals_one`](../SheafModel/FullSoundnessInstances.lean).
* The rules of sums and of the unit type have the premise that the level is at least `1`. Without this premise the rules
  derive `0 = 1`: [`LevelZero.falseProof`](../Constructive/TypeTheory/LevelZero.lean).

All of these are proved without axioms ([`FullAxiomsCheck`](../SheafModel/FullAxiomsCheck.lean)).

## Full models with more universes: the step from `n` to `n + 1`

* [`Tower K n`](../SheafModel/TowerStep.lean) is a full model with `n ≥ 1` universes over `K` given by its formers
  without recursors ([`FullFormers`](../SheafModel/FullFormers.lean)), the inversions of its inductive formers
  (`NatInv`, `SumInv`, `QuotInv`, `WInv`, accessibility at the stages), and the fact that its propositions are the
  sieves (`PropSieve`). The recursors follow from the inversions, for `Goal = False`:
  [`FullFormers.toModel`](../SheafModel/FullFormersModel.lean), from `fullNatOf`, `fullSumOf`, `fullQuotOf`, `fullWOf`
  in the files `SheafModel/FullOfInv*.lean`. For a general `Goal` the natural numbers have no recursor from an
  inversion: [`no_fullNat`](../SheafModel/FullOfInvNatCounterexample.lean).
* **The step**: [`Tower.step : Tower K n → Tower (BasePreorder.lift K) (n + 1)`](../SheafModel/TowerStep.lean), one
  universe of Lean higher. A code of the model below is a presheaf of codes one universe higher
  ([`Fibre.fib`](../SheafModel/TowerFibre.lean)). The codes of the step are those of the presheaf model over the
  lifted preorder with a name ([`Tower.core`](../SheafModel/TowerCore.lean)): at a level from `1` to `n` the name is a
  code of the model below, and above `n` there is no condition. A former at a level from `1` to `n` is the former of
  the model below, and the other formers are those of the presheaf model; the universe of level `n` is new, and its
  elements are the codes of level `n` of the model below
  ([`towerUniv`, `towerUniv_top_el`](../SheafModel/TowerUniv.lean)). The parts are in the files
  `SheafModel/Tower*.lean`.
* The presheaf model is a tower with one universe, [`presheafTower`](../SheafModel/TowerStep.lean). For the numerals:
  [`presheafFull2`, `presheafFull3`, `presheafFull4`](../SheafModel/TowerInstances.lean), and over the preorder with one
  point `setoidFull2`, `setoidFull3`, `setoidFull4`. There is no definition for a variable `n`: each step raises the
  universe of Lean.
* The W-types of the step at a level from `1` to `n` are those of the model below, and this uses that the levels of
  the indices, shapes and positions are at most the level of the W-type (`WLevel`):
  [`towerW`](../SheafModel/TowerW.lean).
* Soundness, consistency and the numerals for every tower with a stage, and for two, three and four universes:
  [`Tower.soundness`, `Tower.consistency`, `Tower.numerals`, `consistency_four`,
  `numerals_four`](../SheafModel/TowerInstances.lean).
* A model with a stage and at least `d.universes` universes interprets the derivation `d`:
  [`interpOf`, `soundness_of_le`](../SheafModel/FullUniverses.lean). So a closed derivation of `0 = 1` needs at least five
  universes: [`four_lt_universes_of_false`](../SheafModel/TowerInstances.lean). If for every `N` one universe of Lean has
  a full model with at least `N` universes and a stage, then there is no closed term of `0 = 1`:
  [`consistency_of_models`](../SheafModel/FullUniverses.lean). This hypothesis is not proved here.

All of these are proved without axioms.

## Full models in sheaves, for every topology

Let `K` have a topology, and let `Goal` hold as soon as the empty sieve covers some stage.

* The sheaves are a `FullModelCore Goal K n`, a full model without accessibility, for `n = 1, 2, 3, 4`:
  [`sheafFullCore`](../SheafModel/GlueFullW.lean) and
  [`sheafModel2`, `sheafModel3`, `sheafModel4`](../SheafModel/GlueTowerInstances.lean).
* A [`SheafTower`](../SheafModel/GlueTower.lean) with `m + 1` universes is a sheaf model with names for its codes. It gives one
  with `m + 2` universes over the same preorder, one universe of Lean higher:
  [`SheafTower.step`](../SheafModel/GlueTowerInstances.lean).
* Accessibility on a cover has a recursor into every level: [`SheafTower.accRec`](../SheafModel/GlueTowerAcc.lean). Its
  introduction rule is equivalent to a condition on the topology and the level of the model,
  [`Shift`](../SheafModel/GlueAccLoc.lean): [`SheafTower.shift_iff_former`](../SheafModel/GlueTowerAcc.lean). The condition holds
  for the trivial topology, [`shift_triv`](../SheafModel/GlueAccLoc.lean), so the presheaves over `K` itself are full models:
  [`trivFull2`, `trivFull3`, `trivFull4`](../SheafModel/GlueTowerInstances.lean).
* For the double-negation topology `Goal` is `False`, and for `Topology.friedman A` it is `A`. In both models
  `∀ P Q : Prop, (P → Q) → (¬P → Q) → Q` holds:
  [`nnModel4_em`, `friedmanModel4_em`](../SheafModel/GlueTowerInstances.lean).

All of these are proved without axioms.

[pedrot]: https://doi.org/10.1145/3373718.3394740
[maclane]: https://doi.org/10.1007/978-1-4612-0927-0
[modalities]: https://doi.org/10.23638/LMCS-16(1:2)2020
[sheafmodels]: https://doi.org/10.1017/S0960129521000359
[ott]: https://doi.org/10.1145/1292597.1292608
[friedman]: https://doi.org/10.1007/BFb0103100
