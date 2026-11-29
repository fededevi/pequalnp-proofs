import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_1196_aux

open PEqualNP.CircuitLowerBounds

def outW (n k : ℕ) : ℕ := if k = 0 then 0 else n + k - 1

def chain (n : ℕ) : ℕ → List Gate
  | 0 => []
  | k + 1 => chain n k ++ [⟨GateOp.or, [outW n k, k + 1]⟩]

theorem chain_len (n k : ℕ) : (chain n k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [chain, ih]

theorem chain_ok (n k : ℕ) : ∀ g ∈ chain n k, g.op = GateOp.or ∧ g.inputs.length ≤ 2 := by
  induction k with
  | zero => simp [chain]
  | succ k ih =>
    intro g hg
    simp only [chain, List.mem_append, List.mem_singleton] at hg
    rcases hg with hg | hg
    · exact ih g hg
    · subst hg; simp

def stepF (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem main (n : ℕ) (x : List Bool) (hx : x.length = n) : ∀ k : ℕ, k + 1 ≤ n →
    ∃ t : List Bool, (chain n k).foldl stepF x = x ++ t ∧ t.length = k ∧
      ((chain n k).foldl stepF x).getD (outW n k) false = (x.take (k + 1)).any id := by
  intro k
  induction k with
  | zero =>
    intro h
    refine ⟨[], by simp [chain], rfl, ?_⟩
    cases x with
    | nil => simp at hx; omega
    | cons a l => simp [chain, outW]
  | succ k ih =>
    intro h
    obtain ⟨t, ht, tl, tv⟩ := ih (by omega)
    have e1 : (x ++ t).getD (k + 1) false = x.getD (k + 1) false := by
      rw [List.getD_append _ _ _ _ (by omega)]
    refine ⟨t ++ [(x ++ t).getD (outW n k) false || (x ++ t).getD (k + 1) false], ?_, by simp [tl], ?_⟩
    · simp [chain, List.foldl_append, ht, stepF, GateOp.eval]
    · simp only [chain, List.foldl_append, ht, List.foldl_cons, List.foldl_nil, stepF]
      rw [ht] at tv
      have hl : outW n (k + 1) = (x ++ t).length := by simp [outW, tl, hx]
      rw [hl, List.getD_append_right _ _ _ _ le_rfl]
      simp only [Nat.sub_self, GateOp.eval, List.map_cons, List.map_nil, List.any_cons,
        List.any_nil, Bool.or_false, id, List.getD_cons_zero]
      rw [tv, e1]
      have : k + 1 < x.length := by omega
      simp [List.take_add_one, List.getElem?_eq_getElem this, Bool.or_assoc]

end PEqualNP.Outside.L_meta_1196_aux

open PEqualNP.Outside.L_meta_1196_aux in
theorem PEqualNP.Outside.L_meta_1196 : ∀ n : ℕ, 1 ≤ n → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∧ g.inputs.length ≤ 2) ∧ C.size = n - 1 ∧ ∀ x : List Bool, x.length = n → (C.eval x = x.any id) := by
  intro n hn
  refine ⟨⟨chain n (n - 1), outW n (n - 1)⟩, chain_ok n (n - 1), chain_len n (n - 1), ?_⟩
  intro x hx
  obtain ⟨t, ht, tl, tv⟩ := main n x hx (n - 1) (by omega)
  have hw : PEqualNP.CircuitLowerBounds.Circuit.wires ⟨chain n (n - 1), outW n (n - 1)⟩ x
      = (chain n (n - 1)).foldl stepF x := rfl
  simp only [PEqualNP.CircuitLowerBounds.Circuit.eval, hw, tv]
  rw [List.take_of_length_le (by omega)]
