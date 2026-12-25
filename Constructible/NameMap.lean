/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.Names

/-!
# Names along a map of the stages

* `Name.map f`: the name with its stages mapped along `f`;
* `Name.exists_map`: if every stage below `w` is in the range of `f`, every well-formed name of
  stage below `w` is in the range of `Name.map f`. So the names below `w` are as many as the names
  over any type that covers the stages below `w`.
-/

namespace Constructible.Hierarchy.Name

universe u v

variable {V : Type u} {W : Type v} (f : V → W)

mutual
/-- The name with its stages mapped along `f`. -/
def map : Name V → Name W
  | node w φ ps => node (f w) φ (mapL ps)
/-- The names of a list with their stages mapped along `f`. -/
def mapL : List (Name V) → List (Name W)
  | [] => []
  | p :: ps => map p :: mapL ps
end

mutual
/-- A well-formed name of stage below `w` comes from the stages below `w`. -/
theorem exists_map (o : WO W) (w : W) (hf : ∀ v, o.lt v w → ∃ x, f x = v) :
    ∀ n : Name W, WF o n → o.lt n.stage w → ∃ m, map f m = n
  | node v φ ps, h, hv => by
    obtain ⟨x, hx⟩ := hf v hv
    obtain ⟨qs, hq⟩ := exists_mapL o w hf ps v hv ((WF_node o).1 h)
    exact ⟨node x φ qs, by rw [map, hx, hq]⟩
/-- The same for the parameters of a name of stage below `w`. -/
theorem exists_mapL (o : WO W) (w : W) (hf : ∀ v, o.lt v w → ∃ x, f x = v) :
    ∀ (ps : List (Name W)) (v : W), o.lt v w → (∀ p ∈ ps, o.lt p.stage v ∧ WF o p) → ∃ qs, mapL f qs = ps
  | [], _, _, _ => ⟨[], by rw [mapL]⟩
  | p :: ps, v, hv, h => by
    have hp := h p List.mem_cons_self
    obtain ⟨m, hm⟩ := exists_map o w hf p hp.2 (o.trans hp.1 hv)
    obtain ⟨qs, hq⟩ := exists_mapL o w hf ps v hv fun q hq => h q (List.mem_cons_of_mem _ hq)
    exact ⟨m :: qs, by rw [mapL, hm, hq]⟩
end

end Constructible.Hierarchy.Name
