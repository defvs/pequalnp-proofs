import Mathlib
import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_71048_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness : Circuit := ⟨[
  ⟨.or,[6,8]⟩,
  ⟨.and,[0,12]⟩,
  ⟨.and,[1,10]⟩,
  ⟨.or,[10,12]⟩,
  ⟨.or,[11,15]⟩,
  ⟨.and,[2,16]⟩,
  ⟨.or,[6,9]⟩,
  ⟨.and,[3,18]⟩,
  ⟨.or,[9,11]⟩,
  ⟨.and,[4,20]⟩,
  ⟨.or,[7,12]⟩,
  ⟨.or,[9,22]⟩,
  ⟨.and,[5,23]⟩,
  ⟨.or,[13,14]⟩,
  ⟨.or,[17,25]⟩,
  ⟨.or,[19,26]⟩,
  ⟨.or,[21,27]⟩,
  ⟨.or,[24,28]⟩],29⟩
theorem allowed : Monotone2 witness := by
  intro g hg
  simp only [witness,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
theorem ordered : NestedCover.ReadsBack 12 witness := by
  intro j hj
  change j<18 at hj
  interval_cases j <;> decide
end PEqualNP.Outside.L_meta_71048_aux
theorem PEqualNP.Outside.L_meta_71048 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 16779793413 (6 * i.val + j.val)) C) := by
  exact ⟨L_meta_71048_aux.witness,L_meta_71048_aux.allowed,L_meta_71048_aux.ordered,
    by decide,by decide +kernel⟩
