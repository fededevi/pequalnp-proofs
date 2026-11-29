import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_210 : PEqualNP.EdgeOwnership.HasStarProfile 5 (PEqualNP.EdgeOwnership.edgeGraph 5 [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)])
    (PEqualNP.CircuitLowerBounds.Circuit.mk [⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 3]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 10]⟩] 12) := by
  decide +kernel
