import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_10164 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit ((1 * (x 0).toNat + 2 * (x 1).toNat + 4 * (x 2).toNat) + (1 * (x 3).toNat + 2 * (x 4).toNat + 4 * (x 5).toNat)) 2) 13 := by
  refine ⟨⟨[⟨.and, [0, 3]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [1, 4]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [2, 5]⟩, ⟨.not, [12]⟩, ⟨.and, [11, 13]⟩, ⟨.or, [14, 10]⟩, ⟨.and, [14, 10]⟩, ⟨.not, [16]⟩, ⟨.and, [15, 17]⟩], 18⟩, ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
