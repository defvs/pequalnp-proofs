import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80506
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit := ⟨[
  ⟨.or, [6, 11]⟩,
  ⟨.or, [10, 12]⟩,
  ⟨.or, [8, 9]⟩,
  ⟨.or, [7, 13]⟩,
  ⟨.or, [12, 14]⟩,
  ⟨.or, [7, 8]⟩,
  ⟨.or, [8, 11]⟩,
  ⟨.and, [0, 14]⟩,
  ⟨.and, [1, 17]⟩,
  ⟨.and, [2, 15]⟩,
  ⟨.and, [3, 18]⟩,
  ⟨.and, [4, 13]⟩,
  ⟨.and, [5, 16]⟩,
  ⟨.or, [19, 20]⟩,
  ⟨.or, [21, 25]⟩,
  ⟨.or, [22, 26]⟩,
  ⟨.or, [23, 27]⟩,
  ⟨.or, [24, 28]⟩], 29⟩

theorem monotone : Monotone2 circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem readsEarlier : NestedCover.ReadsBack 12 circuit := by
  intro i hi
  change i < 18 at hi
  interval_cases i <;> decide

theorem size : circuit.size = 18 := rfl

theorem represents : PEqualNP.Represents.Represents
    (fun (i j : Fin 6) => Nat.testBit 49150112140 (6 * i.val + j.val)) circuit := by
  decide +kernel

end PEqualNP.Outside.L_meta_80506

theorem PEqualNP.Outside.L_meta_80506 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 49150112140 (6 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_80506.circuit, PEqualNP.Outside.L_meta_80506.monotone,
    PEqualNP.Outside.L_meta_80506.readsEarlier, by decide, PEqualNP.Outside.L_meta_80506.represents⟩
