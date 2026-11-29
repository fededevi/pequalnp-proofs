import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_769_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def c4 (z : Fin 4 → Bool) : Bool := (z 0 && z 1) || (z 1 && z 2) || (z 2 && z 3) || (z 3 && z 0)

def flp (x : Fin 4 → Bool) (i : Fin 4) : Fin 4 → Bool := Function.update x i (!x i)

theorem getD_app (w l : List Bool) (j : ℕ) :
    (w ++ l).getD j false = if j < w.length then w.getD j false else l.getD (j - w.length) false := by
  split_ifs with h
  · rw [List.getD_append _ _ _ _ h]
  · rw [List.getD_append_right _ _ _ _ (by omega)]

theorem L0 (x : Fin 4 → Bool) (i : Fin 4) (j : ℕ) (h : j ≠ i.val) :
    (List.ofFn x).getD j false = (List.ofFn (flp x i)).getD j false := by
  by_cases hj : j < 4
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    have hne : (⟨j, hj⟩ : Fin 4) ≠ i := by
      intro e; apply h; rw [← e]
    simp [hj, flp, Function.update_of_ne hne]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

theorem ext1 (w w' : List Bool) (a a' : Bool) (hl : w.length = w'.length) (j : ℕ)
    (h1 : j < w.length → w.getD j false = w'.getD j false) (h2 : j = w.length → a = a') :
    (w ++ [a]).getD j false = (w' ++ [a']).getD j false := by
  rw [getD_app, getD_app, ← hl]
  split_ifs with h
  · exact h1 h
  · by_cases e : j = w.length
    · subst e; simp [h2 rfl]
    · have : j - w.length ≠ 0 := by omega
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero this
      rw [hk]; simp

theorem mapeq (L : List ℕ) (w w' : List Bool) (h : ∀ j ∈ L, w.getD j false = w'.getD j false) :
    L.map (fun j => w.getD j false) = L.map (fun j => w'.getD j false) :=
  List.map_congr_left h

theorem pick (R : List ℕ) (h : R.length ≤ 3 ∨ (R.length ≤ 4 ∧ 4 ∈ R)) :
    ∃ i : Fin 4, ∀ j ∈ R, j ≠ i.val := by
  by_contra hc
  push Not at hc
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  have h3 := hc 3
  rcases R with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, R⟩⟩⟩⟩⟩ <;> simp at * <;> omega

theorem wires2 (g0 g1 : Gate) (o : ℕ) (w : List Bool) :
    (Circuit.mk [g0, g1] o).eval w = ((w ++ [g0.op.eval (g0.inputs.map fun j => w.getD j false)]) ++
      [g1.op.eval (g1.inputs.map fun j => (w ++ [g0.op.eval (g0.inputs.map fun j => w.getD j false)]).getD j false)]).getD o false := by
  rfl

theorem two_flip (g0 g1 : Gate) (o : ℕ) (l0 : g0.inputs.length ≤ 2) (l1 : g1.inputs.length ≤ 2) :
    ∃ i : Fin 4, ∀ x, (Circuit.mk [g0, g1] o).eval (List.ofFn x) = (Circuit.mk [g0, g1] o).eval (List.ofFn (flp x i)) := by
  classical
  obtain ⟨i, hi⟩ := pick ((if o < 4 then [o] else []) ++ (if o = 4 then g0.inputs else []) ++
    (if o = 5 then g1.inputs else []) ++ (if o = 5 ∧ 4 ∈ g1.inputs then g0.inputs else [])) (by
      split_ifs <;> simp_all <;> omega)
  refine ⟨i, fun x => ?_⟩
  simp only [List.mem_append] at hi
  have hA : (∀ k ∈ g0.inputs, k ≠ i.val) → g0.op.eval (g0.inputs.map fun j => (List.ofFn x).getD j false) =
      g0.op.eval (g0.inputs.map fun j => (List.ofFn (flp x i)).getD j false) := by
    intro hk
    rw [mapeq _ _ _ (fun j hj => L0 x i j (hk j hj))]
  rw [wires2, wires2]
  apply ext1
  · simp
  · intro ho
    apply ext1
    · simp
    · intro ho4
      simp at ho4
      apply L0
      exact hi o (by simp [ho4])
    · intro e
      simp at e
      apply hA
      intro k hk
      exact hi k (by simp [e, hk])
  · intro e
    simp at e
    congr 1
    apply mapeq
    intro k hk
    apply ext1
    · simp
    · intro hk4
      simp at hk4
      apply L0
      exact hi k (by simp [e, hk])
    · intro e4
      simp at e4
      apply hA
      intro k' hk'
      exact hi k' (by simp [e, hk', ← e4, hk])

theorem one_flip (g0 : Gate) (o : ℕ) (l0 : g0.inputs.length ≤ 2) :
    ∃ i : Fin 4, ∀ x, (Circuit.mk [g0] o).eval (List.ofFn x) = (Circuit.mk [g0] o).eval (List.ofFn (flp x i)) := by
  classical
  obtain ⟨i, hi⟩ := pick ((if o < 4 then [o] else []) ++ (if o = 4 then g0.inputs else [])) (by
      split_ifs <;> simp_all <;> omega)
  refine ⟨i, fun x => ?_⟩
  simp only [List.mem_append] at hi
  show (List.ofFn x ++ [_]).getD o false = (List.ofFn (flp x i) ++ [_]).getD o false
  apply ext1
  · simp
  · intro ho4
    simp at ho4
    apply L0
    exact hi o (by simp [ho4])
  · intro e
    simp at e
    rw [mapeq _ _ _ (fun j hj => L0 x i j (hi j (by simp [e, hj])))]

theorem zero_flip (o : ℕ) :
    ∃ i : Fin 4, ∀ x, (Circuit.mk [] o).eval (List.ofFn x) = (Circuit.mk [] o).eval (List.ofFn (flp x i)) := by
  obtain ⟨i, hi⟩ := pick [o] (by simp)
  exact ⟨i, fun x => L0 x i o (hi o (by simp))⟩

theorem small_flip (C : Circuit) (hf : FanInTwo C) (hs : C.size ≤ 2) :
    ∃ i : Fin 4, ∀ x, C.eval (List.ofFn x) = C.eval (List.ofFn (flp x i)) := by
  obtain ⟨gs, o⟩ := C
  simp only [Circuit.size] at hs
  match gs, hs, hf with
  | [], _, _ => exact zero_flip o
  | [g0], _, hf => exact one_flip g0 o (hf g0 (by simp)).2
  | [g0, g1], _, hf => exact two_flip g0 g1 o (hf g0 (by simp)).2 (hf g1 (by simp)).2
  | _ :: _ :: _ :: _, hs, _ => simp at hs

theorem c4_lower (s : ℕ) (h : HasCircuitSize 4 c4 s) : 3 ≤ s := by
  by_contra hlt
  obtain ⟨C, hf, hs, he⟩ := h
  obtain ⟨i, hi⟩ := small_flip C hf (by omega)
  have key : ∀ x, c4 x = c4 (flp x i) := fun x => by rw [← he, ← he]; exact hi x
  fin_cases i
  · have := key ![false, true, false, false]; revert this; decide
  · have := key ![true, false, false, false]; revert this; decide
  · have := key ![false, true, false, false]; revert this; decide
  · have := key ![true, false, false, false]; revert this; decide

theorem c4_upper : HasCircuitSize 4 c4 3 := by
  refine ⟨⟨[⟨GateOp.or, [0, 2]⟩, ⟨GateOp.or, [1, 3]⟩, ⟨GateOp.and, [4, 5]⟩], 6⟩, ?_, by rfl, ?_⟩
  · intro g hg
    simp at hg
    rcases hg with rfl | rfl | rfl <;> simp
  · intro x
    have hx : List.ofFn x = [x 0, x 1, x 2, x 3] := by
      simp [List.ofFn_succ]
    rw [hx]
    simp only [c4]
    cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;> rfl

theorem feq (x : Fin (4 + 2) → Bool) : (c4 (fun i : Fin 4 => x (Fin.castAdd 2 i)) || (x (Fin.natAdd 4 (0 : Fin 2)) && (x (Fin.castAdd 2 (0 : Fin 4)) || x (Fin.natAdd 4 (1 : Fin 2))))) = ((x 0 && x 1) || (x 1 && x 2) || (x 2 && x 3) || (x 3 && x 0) || (x 0 && x 4) || (x 4 && x 5)) := by
  show (((x 0 && x 1) || (x 1 && x 2) || (x 2 && x 3) || (x 3 && x 0)) || (x 4 && (x 0 || x 5))) = _
  cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;> cases x 4 <;> cases x 5 <;> rfl

end PEqualNP.Outside.L_meta_769_aux

open PEqualNP.Outside.L_meta_769_aux in
theorem PEqualNP.Outside.L_meta_769 : (∀ (n s : ℕ) (g : (Fin n → Bool) → Bool) (v : Fin n), PEqualNP.MetaComplexity.HasCircuitSize n g s → PEqualNP.MetaComplexity.HasCircuitSize (n + 2) (fun x : Fin (n + 2) → Bool => g (fun i : Fin n => x (Fin.castAdd 2 i)) || (x (Fin.natAdd n 0) && (x (Fin.castAdd 2 v) || x (Fin.natAdd n 1)))) (s + 3)) → (∀ (n s : ℕ) (g : (Fin n → Bool) → Bool) (v : Fin n), (∃ x : Fin n → Bool, g x = true) → (∃ x : Fin n → Bool, x v = true ∧ g x = false) → (∃ x : Fin n → Bool, x v = false ∧ g x = false) → PEqualNP.MetaComplexity.HasCircuitSize (n + 2) (fun x : Fin (n + 2) → Bool => g (fun i : Fin n => x (Fin.castAdd 2 i)) || (x (Fin.natAdd n 0) && (x (Fin.castAdd 2 v) || x (Fin.natAdd n 1)))) s → ∃ s' : ℕ, s' + 3 ≤ s ∧ PEqualNP.MetaComplexity.HasCircuitSize n g s') → ∀ m : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun z : Fin 6 → Bool => (z 0 && z 1) || (z 1 && z 2) || (z 2 && z 3) || (z 3 && z 0) || (z 0 && z 4) || (z 4 && z 5)) m ↔ 6 ≤ m := by
  intro H1 H2 m
  constructor
  · intro h
    obtain ⟨C, a, b, c⟩ := h
    obtain ⟨s', hs', hc⟩ := H2 4 m c4 0 ⟨![true, true, false, false], by decide⟩
      ⟨![true, false, false, false], by decide, by decide⟩
      ⟨![false, false, false, false], by decide, by decide⟩
      ⟨C, a, b, fun x => (c x).trans (feq x).symm⟩
    have := c4_lower s' hc
    omega
  · intro hm
    obtain ⟨C, a, b, c⟩ := H1 4 3 c4 0 c4_upper
    exact ⟨C, a, by omega, fun x => (c x).trans (feq x)⟩
