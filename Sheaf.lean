/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Sheaf.Basic
import Sheaf.Classical
import Sheaf.Classifier
import Sheaf.Code
import Sheaf.CodeCast
import Sheaf.CodeUniverse
import Sheaf.DoubleNegation
import Sheaf.Glue.BaseFamilies
import Sheaf.Glue.Basic
import Sheaf.Glue.Cast
import Sheaf.Glue.Checks
import Sheaf.Glue.Code
import Sheaf.Glue.Constant
import Sheaf.Glue.Extras
import Sheaf.Glue.Formers
import Sheaf.Glue.IndexedW
import Sheaf.Glue.IndexedWElim
import Sheaf.Glue.Local
import Sheaf.Glue.PiOps
import Sheaf.Glue.Quot
import Sheaf.Glue.Quotient
import Sheaf.Glue.SheafBase
import Sheaf.Glue.SigmaOps
import Sheaf.Glue.Tree
import Sheaf.Glue.TreeFold
import Sheaf.Glue.Universe
import Sheaf.Glue.UniverseLaws
import Sheaf.Glue.W
import Sheaf.Glue.WElim
import Sheaf.Glue.WRec
import Sheaf.Imports
import Sheaf.IndexedTree
import Sheaf.Isomorphism
import Sheaf.Plus
import Sheaf.Presheaf
import Sheaf.PresheafAcc
import Sheaf.PresheafNat
import Sheaf.PresheafProposition
import Sheaf.PresheafUniverse
import Sheaf.PresheafUniverseIdentity
import Sheaf.PresheafUniversePi
import Sheaf.PresheafUniverseSigma
import Sheaf.PresheafUniverseW
import Sheaf.PresheafUniverseWIso
import Sheaf.PresheafUniverseWPresheaf
import Sheaf.PresheafUniverseWSubstitution
import Sheaf.PresheafUniverseWTree
import Sheaf.Setoid
import Sheaf.Sheafification
import Sheaf.SheafificationFamily
import Sheaf.Topology
import Sheaf.Universe
import Sheaf.UniverseDescent
import Sheaf.W
import Sheaf.WInstances
import Sheaf.WNotSheaf
import Sheaf.WSubstitution
import Sheaf.WSubstitutionElim

/-!
# Presheaves and sheaves of setoids

The presheaves of setoids over a preorder as a category with families, topologies, sheaves and sheafification, W-types,
universes of presheaves and of sheaves, and the universe of sheaves with gluing (`Sheaf.Glue`).
-/
