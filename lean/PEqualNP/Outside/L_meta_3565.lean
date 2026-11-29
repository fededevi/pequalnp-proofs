import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_3565 :
    ∀ (n : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), PEqualNP.FactorSubst.liveSize n C = C.size →
      ∀ k < C.gates.length, PEqualNP.Core.InOutputCone n C k := by
  intro n C h k hk
  have hsub : PEqualNP.FactorSubst.liveGates n C ⊆ Finset.range C.gates.length := by
    intro j hj
    unfold PEqualNP.FactorSubst.liveGates at hj
    exact (Finset.mem_filter.mp hj).1
  have hcard : (Finset.range C.gates.length).card ≤ (PEqualNP.FactorSubst.liveGates n C).card := by
    rw [Finset.card_range]
    have := h
    unfold PEqualNP.FactorSubst.liveSize at this
    rw [this]
    exact le_of_eq rfl
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  have hk' : k ∈ PEqualNP.FactorSubst.liveGates n C := by
    rw [heq]; exact Finset.mem_range.mpr hk
  unfold PEqualNP.FactorSubst.liveGates at hk'
  obtain ⟨_, hn, hor⟩ := Finset.mem_filter.mp hk'
  refine ⟨hk, ?_⟩
  rcases hor with h1 | h1
  · left; omega
  · right; exact ⟨hn, h1⟩
