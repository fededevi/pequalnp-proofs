import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_1121_aux

open PEqualNP.CircuitLowerBounds

theorem k1 : ∀ a b c d e f : Bool, (⟨[{ op := GateOp.or, inputs := [0, 1] }, { op := GateOp.or, inputs := [3, 4] }, { op := GateOp.or, inputs := [5, 7] }, { op := GateOp.or, inputs := [0, 7] }, { op := GateOp.and, inputs := [6, 8] }, { op := GateOp.or, inputs := [1, 2] }, { op := GateOp.and, inputs := [9, 11] }, { op := GateOp.or, inputs := [10, 12] }], 13⟩ : Circuit).eval [a, b, c, d, e, f] = ((a && b) || (a && c) || (a && d) || (a && e) || (a && f) || (b && d) || (b && e) || (b && f) || (c && d) || (c && e)) := by
  decide

end PEqualNP.Outside.L_meta_1121_aux

open PEqualNP.Outside.L_meta_1121_aux in
theorem PEqualNP.Outside.L_meta_1121 : ∀ x : Fin 6 → Bool, (⟨[{ op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [0, 1] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [3, 4] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [5, 7] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [0, 7] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [6, 8] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [1, 2] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [9, 11] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [10, 12] }], 13⟩ : PEqualNP.CircuitLowerBounds.Circuit).eval (List.ofFn x) = ((fun y : Fin 6 → Bool => (y 0 && y 1) || (y 0 && y 2) || (y 0 && y 3) || (y 0 && y 4) || (y 0 && y 5) || (y 1 && y 3) || (y 1 && y 4) || (y 1 && y 5) || (y 2 && y 3) || (y 2 && y 4)) x) := by
  intro x
  have h : List.ofFn x = [x 0, x 1, x 2, x 3, x 4, x 5] := by
    simp [List.ofFn_succ]
  rw [h]
  exact k1 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
