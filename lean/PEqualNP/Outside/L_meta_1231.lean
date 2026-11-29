import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_1231_aux

open PEqualNP.CircuitLowerBounds PEqualNP.BlindGate

def c1 : Circuit := { gates := [⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [15, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [17, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [18, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [20, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [21, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [23, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [24, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [26, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [27, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [29, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [30, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [32, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [33, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [16, 19]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [35, 22]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [36, 25]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [37, 28]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [38, 31]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [39, 34]⟩], output := 40 }

def X (p q : Fin 14) : Fin 14 → Bool := fun i => (i == p || i == q)

theorem tl (p q : Fin 14) : IsTwoLight 14 (X p q) := by
  unfold IsTwoLight
  calc (Finset.univ.filter fun i => X p q i = true).card ≤ ({p, q} : Finset (Fin 14)).card := by
        apply Finset.card_le_card
        intro i hi
        simp [X] at hi
        simp
        rcases hi with h | h <;> simp [h]
    _ ≤ 2 := Finset.card_le_two

theorem key (j a b : ℕ) (p1 q1 p2 q2 p3 q3 p4 q4 : Fin 14) (hg : gateInputs c1 j = [a, b])
    (ha : wireValue c1 14 (X p1 q1) (14 + j) ≠ wireValue c1 14 (X p1 q1) a)
    (hb : wireValue c1 14 (X p2 q2) (14 + j) ≠ wireValue c1 14 (X p2 q2) b)
    (h2 : wireValue c1 14 (X p3 q3) (14 + j) = true)
    (h3 : wireValue c1 14 (X p4 q4) (14 + j) = false) : ¬ IsBlind c1 14 j := by
  rintro ⟨-, -, ⟨a', ha', -, hw⟩ | hc⟩
  · rw [hg] at ha'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha'
    rcases ha' with rfl | rfl
    · exact ha (hw _ (tl p1 q1))
    · exact hb (hw _ (tl p2 q2))
  · have := hc _ _ (tl p3 q3) (tl p4 q4)
    rw [h2, h3] at this
    exact Bool.noConfusion this

theorem main : blindCount c1 14 = 0 := by
  unfold blindCount
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro j hj
  have hj' : j < 27 := by simpa [c1] using hj
  simp only [decide_eq_true_eq]
  interval_cases j
  · exact key 0 0 1 1 1 0 0 0 0 2 2 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact key 1 14 2 2 2 0 0 0 0 3 3 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact key 2 15 7 0 0 3 7 0 7 0 0 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact key 3 0 3 1 3 0 0 0 0 1 1 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact key 4 17 4 1 4 0 0 0 0 1 1 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact key 5 18 8 0 0 1 8 0 8 0 0 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact key 6 0 5 1 5 0 0 0 0 1 1 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact key 7 20 6 1 6 0 0 0 0 1 1 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact key 8 21 9 0 0 1 9 0 9 0 0 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact key 9 1 3 0 3 0 1 0 1 0 0 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact key 10 23 5 0 5 0 1 0 1 0 0 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact key 11 24 10 0 1 0 10 1 10 0 0 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact key 12 1 4 0 4 0 1 0 1 0 0 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact key 13 26 6 0 6 0 1 0 1 0 0 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact key 14 27 11 0 1 0 11 1 11 0 0 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact key 15 2 3 0 3 0 2 0 2 0 0 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact key 16 29 6 0 6 0 2 0 2 0 0 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact key 17 30 12 0 2 0 12 2 12 0 0 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact key 18 2 4 0 4 0 2 0 2 0 0 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact key 19 32 5 0 5 0 2 0 2 0 0 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact key 20 33 13 0 2 0 13 2 13 0 0 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact key 21 16 19 0 8 0 7 0 7 0 0 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact key 22 35 22 0 9 0 7 0 7 0 0 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact key 23 36 25 1 10 0 7 0 7 0 0 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact key 24 37 28 1 11 0 7 0 7 0 0 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact key 25 38 31 2 12 0 7 0 7 0 0 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact key 26 39 34 2 13 0 7 0 7 0 0 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end PEqualNP.Outside.L_meta_1231_aux

open PEqualNP.Outside.L_meta_1231_aux in
theorem PEqualNP.Outside.L_meta_1231 : PEqualNP.BlindGate.blindCount ({ gates := [⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [15, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [17, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [18, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [20, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [21, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [23, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [24, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [26, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [27, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [29, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [30, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [32, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [33, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [16, 19]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [35, 22]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [36, 25]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [37, 28]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [38, 31]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [39, 34]⟩], output := 40 } : PEqualNP.CircuitLowerBounds.Circuit) 14 = 0 := main
