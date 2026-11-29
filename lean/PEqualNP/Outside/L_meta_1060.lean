import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_1060_aux

open PEqualNP.CircuitLowerBounds

def c : Circuit := ⟨[⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [7, 3]⟩, ⟨GateOp.or, [8, 4]⟩, ⟨GateOp.or, [9, 5]⟩, ⟨GateOp.or, [10, 6]⟩, ⟨GateOp.and, [0, 11]⟩, ⟨GateOp.and, [1, 2]⟩, ⟨GateOp.and, [3, 4]⟩, ⟨GateOp.or, [12, 13]⟩, ⟨GateOp.or, [15, 14]⟩], 16⟩

theorem k : ∀ a b c' d e f g : Bool, c.eval [a, b, c', d, e, f, g] = ((a && b) || (a && c') || (a && d) || (a && e) || (a && f) || (a && g) || (b && c') || (d && e)) := by
  decide

end PEqualNP.Outside.L_meta_1060_aux

open PEqualNP.Outside.L_meta_1060_aux in
theorem PEqualNP.Outside.L_meta_1060 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 10 ∧ ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = (fun x : Fin 7 → Bool => (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 0 && x 4) || (x 0 && x 5) || (x 0 && x 6) || (x 1 && x 2) || (x 3 && x 4)) x := by
  refine ⟨c, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, c]
  · decide
  · intro x
    have h : List.ofFn x = [x 0, x 1, x 2, x 3, x 4, x 5, x 6] := by
      simp [List.ofFn_succ]
    rw [h]
    exact k (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6)
