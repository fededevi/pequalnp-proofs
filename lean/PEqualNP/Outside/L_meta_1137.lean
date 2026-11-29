import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_1137_aux

open PEqualNP.CircuitLowerBounds

theorem k1 : ∀ a b c d e f : Bool, (⟨[{ op := GateOp.or, inputs := [0, 1] }, { op := GateOp.or, inputs := [3, 5] }, { op := GateOp.or, inputs := [2, 6] }, { op := GateOp.or, inputs := [2, 4] }, { op := GateOp.and, inputs := [7, 8] }, { op := GateOp.or, inputs := [3, 6] }, { op := GateOp.and, inputs := [9, 11] }, { op := GateOp.or, inputs := [10, 12] }, { op := GateOp.and, inputs := [0, 1] }, { op := GateOp.or, inputs := [13, 14] }], 15⟩ : Circuit).eval [a, b, c, d, e, f] = ((a && b) || (a && c) || (a && d) || (a && e) || (a && f) || (b && c) || (b && d) || (b && e) || (b && f) || (c && d) || (c && f) || (d && e)) := by
  decide

end PEqualNP.Outside.L_meta_1137_aux

theorem PEqualNP.Outside.L_meta_1137 : ∀ x : Fin 6 → Bool, (⟨[{ op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [0, 1] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [3, 5] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [2, 6] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [2, 4] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [7, 8] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [3, 6] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [9, 11] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [10, 12] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [0, 1] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [13, 14] }], 15⟩ : PEqualNP.CircuitLowerBounds.Circuit).eval (List.ofFn x) = ((fun y : Fin 6 → Bool => (y 0 && y 1) || (y 0 && y 2) || (y 0 && y 3) || (y 0 && y 4) || (y 0 && y 5) || (y 1 && y 2) || (y 1 && y 3) || (y 1 && y 4) || (y 1 && y 5) || (y 2 && y 3) || (y 2 && y 5) || (y 3 && y 4)) x) := by
  intro x
  have h : List.ofFn x = [x 0, x 1, x 2, x 3, x 4, x 5] := by
    simp [List.ofFn_succ]
  rw [h]
  exact PEqualNP.Outside.L_meta_1137_aux.k1 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
