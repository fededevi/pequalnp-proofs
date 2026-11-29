import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_709_aux
open PEqualNP.CircuitLowerBounds

theorem get_ne (pre post : List Gate) (x y : Gate) (i : ℕ) (h1 : i < (pre ++ x :: post).length)
    (h2 : i < (pre ++ y :: post).length) (hi : i ≠ pre.length) :
    (pre ++ x :: post)[i] = (pre ++ y :: post)[i] := by
  by_cases h : i < pre.length
  · rw [List.getElem_append_left h, List.getElem_append_left h]
  · obtain ⟨m, rfl⟩ : ∃ m, i = pre.length + (m + 1) := ⟨i - pre.length - 1, by omega⟩
    rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
    simp

theorem split (gates : List Gate) (h : ∃ g ∈ gates, g.op = GateOp.not) :
    ∃ pre g post, gates = pre ++ g :: post ∧ g.op = GateOp.not ∧ ∀ x ∈ pre, x.op ≠ GateOp.not := by
  induction gates with
  | nil => simp at h
  | cons a l ih =>
    by_cases ha : a.op = GateOp.not
    · exact ⟨[], a, l, by simp, ha, by simp⟩
    · obtain ⟨g, hg, hgn⟩ := h
      simp only [List.mem_cons] at hg
      rcases hg with rfl | hg
      · exact absurd hgn ha
      · obtain ⟨pre, g, post, h1, h2, h3⟩ := ih ⟨g, hg, hgn⟩
        refine ⟨a :: pre, g, post, by simp [h1], h2, ?_⟩
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact ha
        · exact h3 x hx

end PEqualNP.Outside.L_meta_709_aux

open PEqualNP.Outside.L_meta_709_aux in
theorem PEqualNP.Outside.L_meta_709 : ∀ (s : ℕ) (gates : List PEqualNP.CircuitLowerBounds.Gate), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∃ ι : Fin s → Fin gates.length, ∀ i : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → ∃ j : Fin s, ι j = i) → (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∨ ∃ (s' : ℕ) (pre post : List PEqualNP.CircuitLowerBounds.Gate) (ins : List ℕ), s = s' + 1 ∧ gates = pre ++ ({ op := PEqualNP.CircuitLowerBounds.GateOp.not, inputs := ins } : PEqualNP.CircuitLowerBounds.Gate) :: post ∧ ins.length ≤ 2 ∧ (∀ g ∈ pre, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ ∀ g' : PEqualNP.CircuitLowerBounds.Gate, (g'.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g'.op = PEqualNP.CircuitLowerBounds.GateOp.or) → g'.inputs.length ≤ 2 → (∀ g ∈ pre ++ g' :: post, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) ∧ ∃ ι' : Fin s' → Fin (pre ++ g' :: post).length, ∀ i : Fin (pre ++ g' :: post).length, ((pre ++ g' :: post).get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → ∃ j : Fin s', ι' j = i := by
  intro s gates hg ⟨ι, hι⟩
  by_cases hn : ∃ g ∈ gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.not
  · right
    obtain ⟨pre, g, post, rfl, hgnot, hpre⟩ := split gates hn
    obtain ⟨op, ins⟩ := g
    simp only at hgnot
    subst hgnot
    have hk : pre.length < (pre ++ ({ op := PEqualNP.CircuitLowerBounds.GateOp.not, inputs := ins } : PEqualNP.CircuitLowerBounds.Gate) :: post).length := by simp
    obtain ⟨j0, hj0⟩ := hι ⟨pre.length, hk⟩ (by simp)
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by have := j0.2; omega⟩
    refine ⟨s', pre, post, ins, rfl, rfl, (hg ({ op := PEqualNP.CircuitLowerBounds.GateOp.not, inputs := ins } : PEqualNP.CircuitLowerBounds.Gate) (by simp)).2, ?_, ?_⟩
    · intro x hx
      obtain ⟨h1, h2⟩ := hg x (by simp [hx])
      have := hpre x hx
      exact ⟨by tauto, h2⟩
    · intro g' hg'op hg'len
      refine ⟨?_, ?_⟩
      · intro x hx
        simp only [List.mem_append, List.mem_cons] at hx
        rcases hx with hx | rfl | hx
        · exact hg x (by simp [hx])
        · exact ⟨by tauto, hg'len⟩
        · exact hg x (by simp [hx])
      · have hlen : (pre ++ ({ op := PEqualNP.CircuitLowerBounds.GateOp.not, inputs := ins } : PEqualNP.CircuitLowerBounds.Gate) :: post).length = (pre ++ g' :: post).length := by simp
        refine ⟨fun j => Fin.cast hlen (ι (j0.succAbove j)), ?_⟩
        intro i hi
        have hik : i.val ≠ pre.length := by
          intro h
          have e : (pre ++ g' :: post)[i.val] = g' := by
            simp only [h, List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero]
          rw [List.get_eq_getElem, e] at hi
          rcases hg'op with h' | h' <;> rw [h'] at hi <;> cases hi
        have hold : ((pre ++ ({ op := PEqualNP.CircuitLowerBounds.GateOp.not, inputs := ins } : PEqualNP.CircuitLowerBounds.Gate) :: post).get (Fin.cast hlen.symm i)).op = PEqualNP.CircuitLowerBounds.GateOp.not := by
          rw [List.get_eq_getElem] at hi ⊢
          simp only [Fin.val_cast]
          rw [get_ne pre post _ g' i.val _ _ hik]
          exact hi
        obtain ⟨j, hj⟩ := hι _ hold
        have hjne : j ≠ j0 := by
          rintro rfl
          rw [hj0] at hj
          apply hik
          have := congrArg Fin.val hj
          simp at this
          omega
        obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hjne
        exact ⟨j', by ext; simp [hj]⟩
  · left
    intro g hm
    obtain ⟨h1, h2⟩ := hg g hm
    have : g.op ≠ PEqualNP.CircuitLowerBounds.GateOp.not := fun h => hn ⟨g, hm, h⟩
    exact ⟨by tauto, h2⟩
