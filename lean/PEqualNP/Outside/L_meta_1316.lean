import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_1316_aux

open PEqualNP.CircuitLowerBounds

theorem getD_le (d : List ℕ) (M i : ℕ) (h : ∀ x ∈ d, x ≤ M) : d.getD i 0 ≤ M := by
  rw [List.getD_eq_getElem?_getD]
  cases hx : d[i]? with
  | none => simp
  | some v =>
    simp only [Option.getD_some]
    exact h v (List.mem_of_getElem? hx)

theorem gate_le (g : Gate) (d : List ℕ) (M : ℕ) (hl : g.inputs.length ≤ 2)
    (h : ∀ x ∈ d, x ≤ M) : g.lineDegree d ≤ 2 * M := by
  unfold Gate.lineDegree
  rcases g with ⟨op, inputs⟩
  simp only at hl ⊢
  match inputs, hl with
  | [], _ => split <;> simp
  | [a], _ =>
    have := getD_le d M a h
    split <;> simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.foldr_cons, List.foldr_nil] <;> omega
  | [a, b], _ =>
    have := getD_le d M a h
    have := getD_le d M b h
    split <;> simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.foldr_cons, List.foldr_nil] <;> omega
  | _ :: _ :: _ :: _, hl => simp at hl

theorem fold_le (gs : List Gate) : ∀ (d : List ℕ) (M : ℕ), (∀ g ∈ gs, g.inputs.length ≤ 2) →
    (∀ x ∈ d, x ≤ M) →
    ∀ x ∈ gs.foldl (fun d g => d ++ [g.lineDegree d]) d, x ≤ M * 2 ^ gs.length := by
  induction gs with
  | nil => intro d M _ h x hx; simpa using h x hx
  | cons g gs ih =>
    intro d M hg h x hx
    simp only [List.foldl_cons] at hx
    have h2 : ∀ y ∈ d ++ [g.lineDegree d], y ≤ 2 * M := by
      intro y hy
      simp only [List.mem_append, List.mem_singleton] at hy
      rcases hy with hy | hy
      · have := h y hy; omega
      · subst hy; exact gate_le g d M (hg g (by simp)) h
    have := ih _ (2 * M) (fun g' hg' => hg g' (by simp [hg'])) h2 x hx
    simp only [List.length_cons, pow_succ] at this ⊢
    nlinarith

end PEqualNP.Outside.L_meta_1316_aux

open PEqualNP.Outside.L_meta_1316_aux in
theorem PEqualNP.Outside.L_meta_1316 : ∀ (n : ℕ) (marked : Finset ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), PEqualNP.MetaComplexity.Monotone2 C → C.lineDeg n marked ≤ 2 ^ C.size := by
  intro n marked C hC
  unfold PEqualNP.CircuitLowerBounds.Circuit.lineDeg PEqualNP.CircuitLowerBounds.Circuit.lineDegrees PEqualNP.CircuitLowerBounds.Circuit.size
  have := getD_le _ (1 * 2 ^ C.gates.length) C.output
    (fold_le C.gates ((List.range n).map fun i => if i ∈ marked then 1 else 0) 1 (fun g hg => (hC g hg).2) (by
      intro x hx
      obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
      split <;> omega))
  simpa using this
