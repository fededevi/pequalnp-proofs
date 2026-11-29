import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_1285_aux

open PEqualNP.CircuitLowerBounds

theorem len (gs : List Gate) :
    ∀ d : List ℕ, (gs.foldl (fun d g => d ++ [g.lineDegree d]) d).length = d.length + gs.length := by
  induction gs with
  | nil => intro d; simp
  | cons g gs ih => intro d; simp [ih]; omega

end PEqualNP.Outside.L_meta_1285_aux

open PEqualNP.Outside.L_meta_1285_aux in
theorem PEqualNP.Outside.L_meta_1285 : ∀ (n : ℕ) (marked : Finset ℕ) (gs : List PEqualNP.CircuitLowerBounds.Gate) (a b : ℕ), a < n + gs.length → b < n + gs.length → ({ gates := gs ++ [⟨PEqualNP.CircuitLowerBounds.GateOp.or, [a, b]⟩], output := n + gs.length } : PEqualNP.CircuitLowerBounds.Circuit).lineDeg n marked = max (({ gates := gs, output := a } : PEqualNP.CircuitLowerBounds.Circuit).lineDeg n marked) (({ gates := gs, output := b } : PEqualNP.CircuitLowerBounds.Circuit).lineDeg n marked) := by
  intro n marked gs a b ha hb
  have hl := len gs ((List.range n).map fun i => if i ∈ marked then 1 else 0)
  simp only [PEqualNP.CircuitLowerBounds.Circuit.lineDeg, PEqualNP.CircuitLowerBounds.Circuit.lineDegrees, List.foldl_append, List.foldl_cons, List.foldl_nil] at hl ⊢
  simp only [List.length_map, List.length_range] at hl
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hl]
  simp [PEqualNP.CircuitLowerBounds.Gate.lineDegree]
