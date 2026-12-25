# Models of type theory in Lean

The main theorem is `Π⁰₂`-conservativity: a statement `∀ x : ℕ, ∃ y : ℕ, a x y = b x y` that a type theory like Lean's proves from
`propext`, and from `choice` for the types in `Type`, is true. The proof is a model in Gödel's constructible hierarchy, and it uses
neither `Classical.choice` nor excluded middle. The package also has models in sheaves of setoids over any preorder with any topology,
and shows that the models of type theory in the form of categories with families are closed under products and filter quotients, and
that natural models with `Π` and `Σ` can be glued.

## Conservativity of `propext` and `choice` (`Constructive`)

The terms and the judgement of the type theory are [`TypeTheory.Tm` and `TypeTheory.Der`](Constructive/TypeTheory/Syntax.lean). It has
`Π`, `Σ`, equality, quotients with `Quot.sound`, the natural numbers with their recursor into every sort, binary sums and unit types of
level at least `1`, definitional proof irrelevance, and `η` for functions, pairs and units. Terms carry the levels and types that Lean
leaves implicit ([Streicher][streicher]); coherence rules identify terms of one type that differ in the type annotations only. The
rules follow [Carneiro][carneiro], and many of them the judgement `Defeq` of Metalean, by J. Chen. The quantifier `∃` and `Nonempty`
are written impredicatively, as in `Nonempty A := ∀ P : Prop, (A → P) → P`.

The condition `Der.Bounded (k + 2)` says that a derivation uses the sorts `Sort 0, …, Sort (k - 1)`, where `Sort (k - 1)` occurs as a
type and not as the domain or codomain of a product. So `choice` at `Sort u` can be used only for `u + 1 < k`. An axiom is a variable
of the context. Let `e` be a term of type `∀ x : ℕ, ∃ y : ℕ, a x y = b x y`, and let `a` and `b` be definitionally equal to the values
of functions `f` and `g` at all numerals, all by derivations with the same bound and context.

* In the context of `propext` and of `choice : ∀ A : Type, Nonempty A → A`, with the sorts `Prop`, `Type` and `Type 1`, there is for
  every `n` a `j` with `f n j = g n j`: this is [`pi02_of_propext_choice`](Constructive/Conservativity/Propext.lean). The same holds
  with `choice` alone, by [`pi02_of_choice`](Constructive/Conservativity/Choice.lean).
* For `k = 2, 3` the theorem holds with `propext` and with `choice` at every level below `k` in the context, by
  [`two_without_collection`, `three_without_collection`](Constructive/Conservativity/Usable.lean); a derivation can use `choice` at
  `Sort u` only if `u + 1 < k`, by [`choice_top_not_derivable`](Constructive/Conservativity/Levels.lean).
* With these sorts and in this context there is no term of type `∀ P : Prop, P`, by
  [`consistent_propext_choice`](Constructive/Conservativity/Consistency.lean).
* For `k = 4, 5` the theorem holds with the sorts `Sort 0, …, Sort (k - 1)`, `propext`, and `choice` at every `Sort u` with
  `u + 1 < k`, if *Collection for sets* holds in `k` consecutive universes of Lean:
  [`pi02_of_collection_four`](Constructive/Conservativity/Collection.lean) and
  [`pi02_of_collection_five`](Constructive/Conservativity/AnyNumber.lean). For `k = 4` this adds `choice` at `Type 1`. With
  [`pi02_of_stages`](Constructive/Conservativity/Collection.lean), the command
  [`friedman_stages%`](Constructive/Conservativity/AnyNumber.lean) gives the theorem for each numeral `k ≥ 2`.
* [Collection for sets](Constructible/Collection/Forms.lean) says that for every relation, invariant under bisimulation, between a type
  in `Type i` and well-founded trees with branching in `Type i`, a family indexed by a type in `Type i` contains a witness for every
  element that has one. It follows from the axiom of choice, by
  [`collection_of_choice` and `setCollection_of_treeCollection`](Constructible/Collection/Forms.lean); see [Barras][barras], and
  Theorem 7.4 of [van den Berg and Moerdijk][bergmoerdijk]. It is equivalent to a bound on ranks, by
  [`setCollection_iff_rankBound`](Constructible/Collection/Forms.lean).

The proof reads the logic of the hierarchy through the modality `J P := (P → A) → A`
([`Truth.friedman`](Constructible/Modal/Instances.lean)), under which excluded middle holds, and takes for `A`, at each `n`, the
statement `∃ j, f n j = g n j`, as in [Friedman's translation][friedman]. The
[steps of the interpretation](Constructive/README.md) are described separately. By [Diaconescu's theorem][diaconescu] `propext` and
`choice` give excluded middle, so the theorem gives a constructive meaning to `Π⁰₂` statements proved in a classical theory.

## The constructible hierarchy (`Constructible`)

The hierarchy is defined along any well-order, with names for its sets; the [overview](Constructible/README.md) states all results.

* Every elementary substructure of a limit stage is isomorphic to a stage, if the stages are unbounded ([Gödel][goedel],
  [Devlin][devlin]). This condensation lemma is [`L.condensation`](Constructible/Condensation/Main.lean) with excluded middle and
  unique choice as hypotheses, and [`UnivC.condensation`](Constructible/Condensation/Main.lean) relative to a modality, for a universe
  with unique choice.
* Over the ordinals of a universe of Lean, reflection, separation, replacement, power sets and a definable well-order of every set
  hold, and `κ⁺ ≤ 2^κ` whenever `κ⁺` exists, by the axiom of choice of Lean:
  [`L.reflection_ordinal`, `L.separation_ordinal`, `L.replacement_ordinal`, `L.powerSet_ordinal`, `L.exists_wellOrder_ordinal`,
  `L.cardSucc_le_power_ordinal`](Constructible/OrdinalStages.lean).

## Presheaves and sheaves of setoids (`Sheaf`, `SheafModel`)

Let `K` be a preorder with a [Lawvere–Tierney topology](Sheaf/Topology.lean) ([Mac Lane and Moerdijk][maclane]; in algebraic set
theory, [Awodey, Gambino, Lumsdaine and Warren][aglw]). The theorems of this section use no axiom, not even `propext` or
`Quot.sound`; the [details](Sheaf/README.md) are described separately.

* Sheaves are closed under `Π`, `Σ` and identity types, by [`IsSheaf.pi`, `IsSheaf.sigma`, `IsSheaf.id`](Sheaf/Basic.lean), and there
  is a universe of sheaves that is itself a sheaf, [`IsSheaf.sheafUniverse`](Sheaf/Universe.lean); see
  [Coquand, Ruch and Sattler][sheafmodels]. The W-type of presheaves need not be a sheaf when its data are sheaves, by
  [`W_not_sheaf`](Sheaf/WNotSheaf.lean); the W-types of sheaves have [nodes that glue](Sheaf/Glue/W.lean).
* Sheafification has a dependent eliminator into sheaves, [`sheafInd`](Sheaf/Sheafification.lean), so it is a modality in the sense of
  [Rijke, Shulman and Spitters][modalities].
* A [`FullModelCore Goal K n`](SheafModel/FullModel.lean) is a model over `K` with `n` universes `Sort 0, …, Sort (n - 1)`, and with
  extensionality of propositions, `Π`, `Σ`, sums, a unit type, equality, natural numbers, quotients and indexed W-types with a recursor
  into every level. Related numerals are equal unless the proposition `Goal` holds; the model is degenerate if `Goal` holds or `K` is
  empty. A `FullModel` has in addition Lean's accessibility predicate with a recursor into every level.
* Every derivation `d` of `Der` is interpreted in every such model with at least [`d.universes`](SheafModel/FullWithinSome.lean)
  universes: this is [`soundness_of_le`](SheafModel/FullUniverses.lean).
* The presheaves of setoids over a preorder are a `FullModel False` with one, two, three and four universes, over the copy of the
  preorder in a higher universe of Lean: [`presheafFull`](SheafModel/PresheafFull.lean) and
  [`presheafFull2`, `presheafFull3`, `presheafFull4`](SheafModel/TowerInstances.lean).
* Let `Goal` hold as soon as the empty sieve covers some stage. The sheaves over `K` are a `FullModelCore Goal K n` for
  `n = 1, 2, 3, 4`: [`sheafFullCore`](SheafModel/GlueFullW.lean) and
  [`sheafModel2`, `sheafModel3`, `sheafModel4`](SheafModel/GlueTowerInstances.lean). A [`SheafTower`](SheafModel/GlueTower.lean), a
  sheaf model with `m + 1` universes and with names for its codes, gives one with `m + 2`, one universe of Lean higher, by
  [`SheafTower.step`](SheafModel/GlueTowerInstances.lean).
* The accessibility predicate of these sheaf models has a recursor into every level for every topology, by
  [`SheafTower.accRec`](SheafModel/GlueTowerAcc.lean). Its introduction rule is equivalent to a condition on the topology and the level
  of the model, [`Shift`](SheafModel/GlueAccLoc.lean), by [`SheafTower.shift_iff_former`](SheafModel/GlueTowerAcc.lean); the condition
  holds for the trivial topology, by [`shift_triv`](SheafModel/GlueAccLoc.lean).
* For the double-negation topology `Goal` is `False`, and for the topology `j(S) = (S ⇒ A) ⇒ A` it is `A`. In both models excluded
  middle holds in the form `∀ P Q : Prop, (P → Q) → (¬P → Q) → Q`:
  [`nnModel4_em`, `friedmanModel4_em`](SheafModel/GlueTowerInstances.lean) for four universes.
* A closed term of `0 = 1` in `Der` needs a derivation with at least five universes, by
  [`four_lt_universes_of_false`](SheafModel/TowerInstances.lean).
* Let `F` be the [fragment](SheafModel/Fragment.lean) of `Der` with the sorts `Sort 0`, `Sort 1`, `Sort 2`, products into `Prop`,
  `let`, equality, natural numbers, and sums and unit types of level `1`; it has no `Σ`, no quotients and no function types in `Type`.
  The theorem on `Π⁰₂` statements holds for `F` with `propext` and double-negation elimination:
  [`pi02_of_propext_dne`](SheafModel/ClassicalTransfer.lean). Its models are sheaves for `j(S) = (S ⇒ A) ⇒ A`.

## Models of Lean's type theory as categories with families (`Cwf`, `Accessibility`)

A [`Cwf.CwF`](Cwf/Basic.lean) is a category with families ([Dybjer][dybjer]) in the form of a natural model ([Awodey][awodey]), with
types and terms indexed by a level; level `0` stands for `Prop`. A [`Cwf.Model`](Cwf/Model.lean) has a universe for every level, `Π`
with the levels of Lean, `Σ`, identity types with reflection, the empty type, booleans, quotients, and proof-irrelevant extensional
propositions. These classify the types with at most one element and [no computational content](Cwf/Formers.lean), where the model
says which types have none.

* The product of any family of models is a model, [`Model.familyModel`](Cwf/FamilyProduct.lean).
* Every natural model can be glued along its global sections, [`glueCwF`](Cwf/Glue.lean), after
  [Kaposi, Huber and Sattler][gluing]. The glued model has the [`Π`-types](Cwf/GluePi.lean) of the given model, if a product of level
  `0` has a codomain of level `0`, and its [dependent sums](Cwf/GlueSigma.lean) with `β` and `η`. The gluing of a product of two models
  is the relational model of parametricity, [`relCwF`](Cwf/Glue.lean) ([Atkey, Ghani and Johann][atkey]).
* Let every type with at most one element be classified by a proposition, in a model with inductive families in the form of indexed
  W-types ([Gambino and Hyland][gambino]). Then the model has Lean's `Acc`, with its constructor and a recursor into every `Sort u`,
  by the axiom of choice of Lean: [`Accessibility.ofTotalClassifier`](Accessibility/Model.lean).
* [Sets](Cwf/Instances/Set.lean), [families of sets over groupoids](Cwf/Instances/GroupoidFormers.lean) and
  [containers](Cwf/Instances/Cont.lean) ([Abbott, Altenkirch and Ghani][containers]) are natural models with `Π`, `Σ`, a classifier of
  propositions, the empty type, booleans and quotients, without universes.

## Filter quotients (`FilterQuotient`) and realizability (`Realizability`)

* The quotient of a family of models by a filter on its index type is a model with all formers,
  [`Model.filterModel`](FilterQuotient/Model.lean); for toposes see [Johnstone][johnstone], A2.1. The map from the product to the
  quotient preserves universes, `Π`, `Σ`, identity types, the empty type and quotients on the nose,
  [`Model.quotientMapModel`](FilterQuotient/QuotientMapModel.lean), and inductive families pass to the quotient,
  [`CwF.filterInductive`](FilterQuotient/InductiveFamilyNatural.lean). The proofs do not use `Classical.choice`.
* The assemblies over a partial combinatory algebra ([van Oosten][vanoosten]) are a natural model with `Π`, `Σ`, identity types, the
  empty type, booleans, quotients and proof-irrelevant extensional propositions, [`assemblyModel`](Realizability/Model.lean), and with
  inductive families, [`inductiveF`](Realizability/InductiveFamilyFormer.lean), whose recursor is realized by a fixed point.

[`EndTheorems.lean`](EndTheorems.lean) states the axioms of the main theorems, and the build checks them.

[streicher]: https://doi.org/10.1007/978-1-4612-0433-6
[carneiro]: https://github.com/digama0/lean-type-theory
[barras]: https://doi.org/10.6092/issn.1972-5787/1695
[bergmoerdijk]: https://arxiv.org/abs/0710.3077
[friedman]: https://doi.org/10.1007/BFb0103100
[diaconescu]: https://doi.org/10.1090/S0002-9939-1975-0373893-X
[goedel]: https://doi.org/10.1515/9781400881635
[devlin]: https://doi.org/10.1017/9781316717219
[maclane]: https://doi.org/10.1007/978-1-4612-0927-0
[aglw]: https://arxiv.org/abs/0711.1529
[sheafmodels]: https://doi.org/10.1017/S0960129521000359
[modalities]: https://doi.org/10.23638/LMCS-16(1:2)2020
[dybjer]: https://doi.org/10.1007/3-540-61780-9_66
[awodey]: https://doi.org/10.1017/S0960129516000268
[gluing]: https://doi.org/10.4230/LIPIcs.FSCD.2019.25
[atkey]: https://doi.org/10.1145/2535838.2535852
[gambino]: https://doi.org/10.1007/978-3-540-24849-1_14
[containers]: https://doi.org/10.1016/j.tcs.2005.06.002
[johnstone]: https://doi.org/10.1093/oso/9780198534259.001.0001
[vanoosten]: https://doi.org/10.1016/S0049-237X(08)X8001-2
