import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_1280_aux

open PEqualNP.CircuitLowerBounds

theorem fold_max_zero : ∀ l : List ℕ, l.foldr max 0 = 0 → ∀ a ∈ l, a = 0 := by
  intro l
  induction l with
  | nil => simp
  | cons b t ih =>
    intro h a ha
    simp only [List.foldr_cons] at h
    have h1 : b = 0 := by omega
    have h2 : t.foldr max 0 = 0 := by omega
    rcases List.mem_cons.mp ha with h3 | h3
    · omega
    · exact ih h2 a h3

theorem gate_zero (g : Gate) (d : List ℕ) (h : g.lineDegree d = 0) :
    ∀ i ∈ g.inputs, d.getD i 0 = 0 := by
  intro i hi
  unfold Gate.lineDegree at h
  split at h
  · rw [List.sum_eq_zero_iff] at h
    exact h _ (List.mem_map_of_mem hi)
  · exact fold_max_zero _ h _ (List.mem_map_of_mem hi)

theorem step (gs : List Gate) : ∀ (d : List ℕ) (w w' : List Bool),
    d.length = w.length → w'.length = w.length →
    (∀ i, d.getD i 0 = 0 → w.getD i false = w'.getD i false) →
    ∀ i, (gs.foldl (fun d g => d ++ [g.lineDegree d]) d).getD i 0 = 0 →
      (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w).getD i false =
      (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w').getD i false := by
  induction gs with
  | nil => intro d w w' _ _ h; simpa using h
  | cons g t ih =>
    intro d w w' hl hl' h
    simp only [List.foldl_cons]
    apply ih
    · simp [hl]
    · simp [hl']
    · intro i hi
      rcases lt_trichotomy i d.length with hlt | heq | hgt
      · rw [List.getD_append _ _ _ _ hlt] at hi
        rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega)]
        exact h i hi
      · subst heq
        have hz : g.lineDegree d = 0 := by simpa using hi
        have hm : g.inputs.map (fun i => w.getD i false) = g.inputs.map (fun i => w'.getD i false) := by
          apply List.map_congr_left
          intro j hj
          exact h j (gate_zero g d hz j hj)
        simp only [List.getD_eq_getElem?_getD] at hm
        simp [hl, hl', hm]
      · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

theorem main (P L : ℕ) (C : Circuit) (hC : HasLineDegree (P + L) (Finset.Ico P (P + L)) C 0)
    (x : Fin P → Bool) (y y' : Fin L → Bool) :
    C.eval (List.ofFn x ++ List.ofFn y) = C.eval (List.ofFn x ++ List.ofFn y') := by
  unfold HasLineDegree Circuit.lineDeg Circuit.lineDegrees at hC
  unfold Circuit.eval Circuit.wires
  refine step C.gates _ _ _ ?_ ?_ ?_ C.output (Nat.le_zero.mp hC)
  · simp
  · simp
  · intro i hi
    by_cases h1 : i < P
    · rw [List.getD_append _ _ _ _ (by simpa using h1), List.getD_append _ _ _ _ (by simpa using h1)]
    · by_cases h2 : i < P + L
      · exfalso
        have : i ∈ Finset.Ico P (P + L) := by simp; omega
        simp [List.getD_eq_getElem?_getD, h2] at hi
        omega
      · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

end PEqualNP.Outside.L_meta_1280_aux

open PEqualNP.Outside.L_meta_1280_aux in
theorem PEqualNP.Outside.L_meta_1280 : ∀ (P L : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), PEqualNP.CircuitLowerBounds.IsMonotoneCircuit C → PEqualNP.CircuitLowerBounds.HasLineDegree (P + L) (Finset.Ico P (P + L)) C 0 → ∀ (x : Fin P → Bool) (y y' : Fin L → Bool), C.eval (List.ofFn x ++ List.ofFn y) = C.eval (List.ofFn x ++ List.ofFn y') := by
  intro P L C _ hC x y y'
  exact main P L C hC x y y'
