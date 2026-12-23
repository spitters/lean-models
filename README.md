# Models of type theory in Lean

We generalise the set model of Lean's type theory to standard constructions of topos theory: products, gluing, filter
quotients, realizability and sheaves. We give a constructive model of the axioms `propext` and `choice`, following Gödel's
construction of the constructible universe, with logic read through a modality under which excluded middle holds; the axioms
are not assumed in its construction. The relational model of parametricity is the gluing of a product.

The libraries are `Cwf` (models, products, gluing), `Accessibility` (the predicate `Acc`), `FilterQuotient`,
`Realizability`, `Sheaf`, `SheafModel` (sheaf models of a type theory), `Constructible` (the constructible hierarchy) and
`Constructive` (the type theory with `propext` and `choice`).

## Models of Lean's type theory (`Cwf`)

[`Cwf.CwF`](Cwf/Basic.lean) is a category with families ([Dybjer][dybjer]) in the form of a natural model
([Awodey][awodey]), with types and terms indexed by a level `ℓ : ℕ`; level `0` stands for `Prop` and level `ℓ + 1` for
`Type ℓ`. A [`Cwf.Model`](Cwf/Model.lean) has in addition a universe for every level, `Π` with the levels of Lean, `Σ`,
identity types with reflection, the empty type, booleans, quotients, and propositions with proof irrelevance that classify
the types with at most one element. A strict morphism of models is a [`Cwf.Model.Hom`](Cwf/ModelHom.lean). Inductive families
are given by indexed W-types, [`CwF.InductiveF`](Cwf/InductiveFamily.lean) ([Gambino and Hyland][gambino]).

* The propositions over a context are the terms of the universe of level `0`:
  [`Model.omegaEquiv`](Cwf/Model.lean). In a product of two models they are pairs of propositions.
* The product of two natural models is a natural model, [`CwF.prod`](Cwf/Product.lean), and the product of any family of
  models is a model, [`Model.familyModel`](Cwf/FamilyProduct.lean).
* Three natural models have `Π`, `Σ`, the classifier of propositions, the empty type, booleans and quotients:
  [sets](Cwf/Instances/Set.lean), [families of sets over groupoids](Cwf/Instances/Groupoid.lean), and
  [containers](Cwf/Instances/Cont.lean) ([Abbott, Altenkirch and Ghani][containers]).
* The model of containers has an identity type in `Prop` with `J`, and none in `Prop` with reflection:
  [`intId_not_from_reflection`](Cwf/Instances/IdJ.lean).

### Gluing and the relational model

* Every natural model can be glued along its global sections: [`glueCwF`](Cwf/Glue.lean), a construction of
  [Kaposi, Huber and Sattler][gluing]. If the model has `Π`-types for a rule on levels that sends a codomain in `Prop` only to
  `Prop`, so has the glued model: [`gluePi`](Cwf/GluePi.lean).
* If the model has `Σ`-types, the glued model has dependent sums, stable under substitution
  ([`gsubTy_glueSigTy`](Cwf/GlueSigma.lean)), with the `β` and `η` rules:
  [`glueFst_gluePair`, `glueSnd_gluePair`, `gluePair_fst_snd`](Cwf/GlueSigma.lean).
* The gluing of a product of two models is the binary relational model: [`relCwF`](Cwf/Glue.lean). Its `Π` and `Σ` are those
  of [Atkey, Ghani and Johann][atkey].
* The families of the glued model are not bounded by the level of the type. So it has no universes, as soon as the given
  model has a closed term at level `1`: [`glue_univ_false`](Cwf/GlueUniverse.lean).

### Inductive families and Lean's `Acc` (`Accessibility`)

* The indexed W-types of a model have a dependent recursor with its computation rule:
  [`CwF.dependentRec`, `CwF.dependentRec_ι`](Accessibility/DependentRecursor.lean).
* An inductive family with at most one shape at every index has at most one element at every index:
  [`Model.isSubsingleton_inductive`](Accessibility/Subsingleton.lean).
* Let every type with at most one element be classified by a proposition in a model with inductive families. Then the
  model has Lean's predicate `Acc : (α → α → Prop) → α → Prop`, with a constructor and with a recursor into every `Sort u`
  of the types that they have in Lean: [`Accessibility.ofTotalClassifier`](Accessibility/Model.lean).

## Filter quotients (`FilterQuotient`)

Let `M i` be a family of models over an index type `I`, and `F` a filter on `I`. The filter quotient of a topos is a
standard construction ([Johnstone][johnstone], A2.1).

* The filter quotient of the family by `F` is again a model, with all formers:
  [`Model.filterModel`](FilterQuotient/Model.lean). It is built from germs of families of partial values, so that no
  representatives are chosen, and the construction does not use `Classical.choice`.
* The quotient map from the product of the family to the filter quotient is a strict morphism of models; it preserves
  universes, `Π`, `Σ`, identity types, the empty type and quotients on the nose:
  [`Model.quotientMapModel`](FilterQuotient/QuotientMapModel.lean).
* If every model of the family has inductive families, so has the filter quotient, with the computation rule of the
  recursor and naturality in the context: [`CwF.filterInductive`](FilterQuotient/InductiveFamilyNatural.lean). This too is
  proved without `Classical.choice`.

## Realizability (`Realizability`)

Let `P` be a partial combinatory algebra, [`PCA`](Realizability/CombinatoryAlgebra.lean). The category of
assemblies is described by [van Oosten][vanoosten], Chapter 1.

* `P` is combinatorially complete: an expression with a free variable is represented by a value:
  [`PCA.abs_spec`](Realizability/CombinatoryAlgebra.lean).
* The assemblies over `P` form a natural model with `Π`, `Σ`, identity types, the empty type, booleans and quotients, in which
  proofs are irrelevant and equivalent propositions are equal: [`assemblyModel`](Realizability/Model.lean). A term is a
  function computed by a value of `P`; a proposition has no computational content.
* This model has inductive families: [`inductiveF`](Realizability/InductiveFamilyFormer.lean). Their elements are the
  well-founded trees that have a realizer, and the recursor is realized by a fixed point in `P`,
  [`PCA.fixpoint`](Realizability/CombinatoryAlgebra.lean).
* By excluded middle in Lean, excluded middle holds for the propositions of this model:
  [`excludedMiddle`](Realizability/ExcludedMiddle.lean). Its proofs are realized by every value, so they decide nothing.
* If `P` has two distinct values, the propositions of this model do not classify the types with at most one element:
  [`no_omegaF`](Realizability/Model.lean). As in the gluing, the families are not bounded by the level, and the model has no
  universes: [`no_model`](Realizability/Model.lean).

## Sheaves of setoids (`Sheaf`, `SheafModel`)

Let `K` be a preorder with a [Lawvere–Tierney topology](Sheaf/Topology.lean) ([Mac Lane and Moerdijk][maclane]). No theorem of
this section uses an axiom, not even `propext` or `Quot.sound`. The [details](Sheaf/README.md) are described separately.

* The presheaves of setoids on `K` form a [category with families](Sheaf/Presheaf.lean). Sheaves are closed under `Π`, `Σ` and
  identity types: [`IsSheaf.pi`, `IsSheaf.sigma`, `IsSheaf.id`](Sheaf/Basic.lean).
* Sheafification is a modality ([Rijke, Shulman and Spitters][modalities]), with a dependent eliminator into sheaves:
  [`sheafInd`, `sheafInd_eta`, `sheafInd_unique`](Sheaf/Sheafification.lean).
* There is a universe of sheaves that is itself a sheaf: [`IsSheaf.sheafUniverse`](Sheaf/Universe.lean),
  [`glueCode_amalg`, `glueCode_unique`](Sheaf/Universe.lean).
* Let `F` be the [fragment](SheafModel/Fragment.lean) of the type theory of the next section without `Σ`, quotients and `Π`-types
  above `Prop`, and with sums and the unit type in `Type`. For every proposition `A` the sheaves for the topology `j(S) = (S ⇒ A) ⇒ A` are a model of `F`, with a
  universe of small sheaves for every sort, in which `propext` and `((P → A) → A) → P` hold:
  [`friedmanFragmentModel`, `friedmanFragmentModel_boolean`](SheafModel/Transfer.lean). For `A = False` this is double negation.
* If `F` proves `∀ x : ℕ, ∃ y : ℕ, a x y = b x y` from `propext` and double-negation elimination, and `a` and `b` compute the
  functions `f` and `g` at all numerals, then for every `k` there is a `j` with `f k j = g k j`:
  [`pi02_of_propext_dne`](SheafModel/ClassicalTransfer.lean). `F` does not prove `∀ P : Prop, P` from these axioms:
  [`consistent_propext_dne`](SheafModel/ClassicalTransfer.lean).

## The type theory with `propext` and `choice` (`Constructive`)

Let `T` be the type theory with the sorts `Prop`, `Type` and `Type 1`, with `Π`, `Σ`, the natural numbers with
their recursor into every sort, equality, quotients, binary sums and unit types, definitional proof irrelevance and
`η`, and with the axioms `propext` and `choice : ∀ A : Type, Nonempty A → A`. Terms carry the levels and types that Lean
leaves implicit, and by three coherence rules terms that differ only in these annotations are equal. The judgement is
[`TypeTheory.Der`](Constructive/TypeTheory/Syntax.lean). The levels of the rules of a derivation are bounded by the
condition `Der.Bounded 5`: `Type 1` is a type but not the domain of a `Π`, and sums and unit types are not in `Prop`. The
axioms are the context [`TypeTheory.ctxPropextChoice`](Constructive/TypeTheory/Axioms.lean).

* If `T` proves `∀ x : ℕ, ∃ y : ℕ, a x y = b x y`, and the terms `a` and `b` are definitionally equal in `T` to the
  values of the functions `f` and `g` at all numerals, then for every `k` there is a `j` with `f k j = g k j`:
  [`pi02_of_propext_choice`](Constructive/Conservativity/Propext.lean).
* `T` does not derive `∀ P : Prop, P`: [`consistent_propext_choice`](Constructive/Conservativity/Consistency.lean).
* The first statement for `choice` without `propext`: [`pi02_of_choice`](Constructive/Conservativity/Choice.lean).

The Lean proofs of these theorems use neither `Classical.choice` nor excluded middle. By [Diaconescu's theorem][diaconescu]
excluded middle holds in the presence of `propext` and `choice`, so the first statement gives a constructive meaning to the
`Π⁰₂` statements proved in a classical theory. The proof interprets `T` in the
[constructible hierarchy](Constructible/README.md) ([Gödel][goedel], [Devlin][devlin]), with logic read through the modality
`J P := (P → A) → A` ([`Truth.friedman`](Constructible/Modal/Instances.lean)), and takes the `Π⁰₂` statement itself for `A`, as
in [Friedman's translation][friedman]. [Its steps](Constructive/README.md) are described separately.

The rules of `T` follow the definitional equality of [Carneiro][carneiro], and the names and premises of many of them the
judgement `Defeq` of Metalean, by J. Chen. The interpretation of annotated terms is that of [Streicher][streicher].

[`EndTheorems.lean`](EndTheorems.lean) lists the axioms of the main theorems.

[goedel]: https://doi.org/10.1515/9781400881635
[devlin]: https://doi.org/10.1017/9781316717219
[friedman]: https://doi.org/10.1007/BFb0103100
[diaconescu]: https://doi.org/10.1090/S0002-9939-1975-0373893-X
[carneiro]: https://github.com/digama0/lean-type-theory
[streicher]: https://doi.org/10.1007/978-1-4612-0433-6
[dybjer]: https://doi.org/10.1007/3-540-61780-9_66
[awodey]: https://doi.org/10.1017/S0960129516000268
[gluing]: https://doi.org/10.4230/LIPIcs.FSCD.2019.25
[atkey]: https://doi.org/10.1145/2535838.2535852
[containers]: https://doi.org/10.1016/j.tcs.2005.06.002
[gambino]: https://doi.org/10.1007/978-3-540-24849-1_14
[johnstone]: https://doi.org/10.1093/oso/9780198534259.001.0001
[vanoosten]: https://doi.org/10.1016/S0049-237X(08)X8001-2
[maclane]: https://doi.org/10.1007/978-1-4612-0927-0
[modalities]: https://doi.org/10.23638/LMCS-16(1:2)2020
