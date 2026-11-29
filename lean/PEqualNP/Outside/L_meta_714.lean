import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_714_aux

open PEqualNP.CircuitLowerBounds

def run (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem run_nil (w : List Bool) : run [] w = w := rfl

theorem run_cons (g : Gate) (gs : List Gate) (w : List Bool) :
    run (g :: gs) w = run gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl

theorem eval_eq (gs : List Gate) (o : ℕ) (L : List Bool) :
    Circuit.eval ⟨gs, o⟩ L = (run gs L).getD o false := rfl

theorem getD_snoc (w : List Bool) (v : Bool) (i : ℕ) :
    (w ++ [v]).getD i false
      = if i < w.length then w.getD i false else if i = w.length then v else false := by
  split_ifs with h1 h2
  · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h1]
  · subst h2
    simp [List.getD_eq_getElem?_getD]
  · have h3 : (w ++ [v]).length ≤ i := by
      simp
      omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h3]

theorem run_prefix : ∀ (gs : List Gate) (w : List Bool) (i : ℕ), i < w.length →
    (run gs w).getD i false = w.getD i false := by
  intro gs
  induction gs with
  | nil => intro w i _; rfl
  | cons g gs ih =>
    intro w i hi
    rw [run_cons, ih _ i (by simp; omega), getD_snoc, if_pos hi]

theorem eval_mono (g : Gate) (h : g.op = GateOp.and ∨ g.op = GateOp.or) (f1 f2 : ℕ → Bool)
    (hf : ∀ i, f1 i = true → f2 i = true) :
    g.op.eval (g.inputs.map f1) = true → g.op.eval (g.inputs.map f2) = true := by
  rcases h with h | h
  · rw [h]
    simp only [GateOp.eval, List.all_eq_true, List.mem_map]
    rintro h1 b ⟨i, hi, rfl⟩
    exact hf i (h1 _ ⟨i, hi, rfl⟩)
  · rw [h]
    simp only [GateOp.eval, List.any_eq_true, List.mem_map]
    rintro ⟨b, ⟨i, hi, rfl⟩, hb⟩
    exact ⟨_, ⟨i, hi, rfl⟩, hf i hb⟩

theorem run_mono : ∀ (gs : List Gate) (w1 w2 : List Bool),
    (∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or) → w1.length = w2.length →
    (∀ i, w1.getD i false = true → w2.getD i false = true) →
    ∀ i, (run gs w1).getD i false = true → (run gs w2).getD i false = true := by
  intro gs
  induction gs with
  | nil => intro w1 w2 _ _ h; exact h
  | cons g gs ih =>
    intro w1 w2 hops hl h
    rw [run_cons, run_cons]
    apply ih
    · intro g1 hg1
      exact hops g1 (List.mem_cons_of_mem _ hg1)
    · simp [hl]
    · intro i
      rw [getD_snoc, getD_snoc, hl]
      by_cases h1 : i < w2.length
      · simp only [h1, if_true]
        exact h i
      · simp only [h1, if_false]
        by_cases h2 : i = w2.length
        · simp only [h2, if_true]
          exact eval_mono g (hops g List.mem_cons_self) _ _ h
        · simp [h2]

def T (c : Bool) (inA : ℕ → Bool) (g : Gate) : Gate :=
  match g.op with
  | GateOp.not => ⟨if c then GateOp.or else GateOp.and, []⟩
  | GateOp.and =>
    if c then ⟨GateOp.and, g.inputs.filter (fun i => !inA i)⟩
    else if g.inputs.any inA then ⟨GateOp.or, []⟩ else g
  | GateOp.or =>
    if c then (if g.inputs.any inA then ⟨GateOp.and, []⟩ else g)
    else ⟨GateOp.or, g.inputs.filter (fun i => !inA i)⟩
  | _ => g

theorem T_ops (c : Bool) (inA : ℕ → Bool) (g : Gate)
    (h : (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2) :
    ((T c inA g).op = GateOp.and ∨ (T c inA g).op = GateOp.or) ∧ (T c inA g).inputs.length ≤ 2 := by
  obtain ⟨op, ins⟩ := g
  obtain ⟨h, hl⟩ := h
  dsimp only at h hl
  have hf : (ins.filter (fun i => !inA i)).length ≤ 2 := le_trans (List.length_filter_le _ _) hl
  rcases h with rfl | rfl | rfl <;> cases c <;> simp only [T] <;> split_ifs <;> simp [hl, hf]

theorem T_not (c : Bool) (inA : ℕ → Bool) (g : Gate) (h : g.op = GateOp.not) (f : ℕ → Bool) :
    (T c inA g).op.eval ((T c inA g).inputs.map f) = !c := by
  obtain ⟨op, ins⟩ := g
  dsimp only at h
  subst h
  cases c <;> simp [T, GateOp.eval]

theorem T_eval (c : Bool) (inA : ℕ → Bool) (g : Gate) (h : g.op = GateOp.and ∨ g.op = GateOp.or)
    (f : ℕ → Bool) :
    (T c inA g).op.eval ((T c inA g).inputs.map f)
      = g.op.eval (g.inputs.map fun i => if inA i then c else f i) := by
  obtain ⟨op, ins⟩ := g
  dsimp only at h
  rw [Bool.eq_iff_iff]
  rcases h with rfl | rfl <;> cases c <;> simp only [T] <;> split_ifs with h1 <;>
    simp [GateOp.eval] at h1 ⊢ <;> aesop

theorem sim (c : Bool) (inA : ℕ → Bool) : ∀ (gs : List Gate) (w w2 : List Bool),
    w.length = w2.length → (∀ i, inA i = true → i < w.length) →
    (∀ i, w.getD i false = if inA i then c else w2.getD i false) →
    (∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not)) →
    (∀ p g s, gs = p ++ g :: s → g.op = GateOp.not →
      g.op.eval (g.inputs.map fun i => (run p w).getD i false) = !c) →
    ∀ i, (run gs w).getD i false
      = if inA i then c else (run (gs.map (T c inA)) w2).getD i false := by
  intro gs
  induction gs with
  | nil => intro w w2 _ _ h _ _; exact h
  | cons g gs ih =>
    intro w w2 hl hA hw hops hnot
    have key : g.op.eval (g.inputs.map fun i => w.getD i false)
        = (T c inA g).op.eval ((T c inA g).inputs.map fun i => w2.getD i false) := by
      have hfun : (fun i => w.getD i false) = fun i => if inA i then c else w2.getD i false :=
        funext hw
      rcases hops g List.mem_cons_self with h | h | h
      · rw [T_eval c inA g (Or.inl h), hfun]
      · rw [T_eval c inA g (Or.inr h), hfun]
      · have h1 := hnot [] g gs rfl h
        rw [run_nil] at h1
        rw [h1, T_not c inA g h]
    rw [List.map_cons, run_cons, run_cons]
    apply ih
    · simp [hl]
    · intro i hi
      have := hA i hi
      simp
      omega
    · intro i
      rw [getD_snoc, getD_snoc, ← hl, ← key]
      by_cases h1 : i < w.length
      · simp only [h1, if_true]
        exact hw i
      · have h2 : inA i = false := by
          by_contra h3
          exact h1 (hA i (by simpa using h3))
        simp [h1, h2]
    · intro g1 hg1
      exact hops g1 (List.mem_cons_of_mem _ hg1)
    · intro p g1 s hg hn
      have := hnot (g :: p) g1 s (by simp [hg]) hn
      rw [run_cons] at this
      exact this

def inA {n : ℕ} (A : Finset (Fin n)) (i : ℕ) : Bool :=
  if h : i < n then decide ((⟨i, h⟩ : Fin n) ∈ A) else false

def xt {n : ℕ} (c : Bool) (A : Finset (Fin n)) (x : Fin n → Bool) (v : Fin n) : Bool :=
  if v ∈ A then c else x v

theorem inA_lt {n : ℕ} (A : Finset (Fin n)) (i : ℕ) (h : inA A i = true) : i < n := by
  by_contra h1
  simp [inA, h1] at h

theorem init {n : ℕ} (c : Bool) (A : Finset (Fin n)) (x : Fin n → Bool) (i : ℕ) :
    (List.ofFn (xt c A x)).getD i false
      = if inA A i then c else (List.ofFn x).getD i false := by
  by_cases h : i < n
  · simp only [List.getD_eq_getElem?_getD, inA, h, dite_true]
    rw [List.getElem?_eq_getElem (by simpa using h), List.getElem?_eq_getElem (by simpa using h)]
    simp only [List.getElem_ofFn, Option.getD_some, xt, decide_eq_true_eq]
  · have h1 : inA A i = false := by simp [inA, h]
    simp [h1, List.getD_eq_getElem?_getD, h]

theorem getD_ofFn_filter {n : ℕ} (x : Fin n → Bool) (k : ℕ) (hk : k < n) :
    (List.ofFn x).getD k false
      = decide (∃ v ∈ Finset.univ.filter (fun v : Fin n => v.val = k), x v = true) := by
  rw [Bool.eq_iff_iff]
  simp only [List.getD_eq_getElem?_getD, decide_eq_true_eq, Finset.mem_filter, Finset.mem_univ,
    true_and]
  rw [List.getElem?_eq_getElem (by simpa using hk)]
  simp only [List.getElem_ofFn, Option.getD_some]
  constructor
  · intro h
    exact ⟨⟨k, hk⟩, rfl, h⟩
  · rintro ⟨v, rfl, h⟩
    exact h

theorem card_filt {n : ℕ} (k : ℕ) :
    (Finset.univ.filter (fun v : Fin n => v.val = k)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  exact Fin.ext (by omega)

def HB : Prop :=
  ∀ (n m : ℕ) (S : Fin m → Finset (Fin n)), (∀ i j : Fin m, i ≠ j → (S i ∩ S j).card ≤ 1) → ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (out : Fin m → ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) → (∀ (w : Fin m) (x : Fin n → Bool), (PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, out w⟩ (List.ofFn x)) = decide (∃ v ∈ S w, x v = true)) → ∑ w, ((S w).card - 1) ≤ gates.length

theorem forced {n m : ℕ} (S : Fin m → Finset (Fin n)) (gates : List Gate) (out : Fin m → ℕ)
    (hcorr : ∀ (w : Fin m) (x : Fin n → Bool),
      Circuit.eval ⟨gates, out w⟩ (List.ofFn x) = decide (∃ v ∈ S w, x v = true))
    (c : Bool) (A : Finset (Fin n)) (w : Fin m) (h : inA A (out w) = true) (x : Fin n → Bool) :
    decide (∃ v ∈ S w, xt c A x v = true) = c := by
  rw [← hcorr w (xt c A x), eval_eq, run_prefix _ _ _ (by simpa using inA_lt A _ h), init, if_pos h]

theorem restrict (H : HB) {n m : ℕ} (S : Fin m → Finset (Fin n)) (gates : List Gate)
    (out : Fin m → ℕ)
    (hops : ∀ g ∈ gates, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧
      g.inputs.length ≤ 2)
    (hcorr : ∀ (w : Fin m) (x : Fin n → Bool),
      Circuit.eval ⟨gates, out w⟩ (List.ofFn x) = decide (∃ v ∈ S w, x v = true))
    (c : Bool) (A : Finset (Fin n))
    (hNH : ∀ (x : Fin n → Bool) p g s, gates = p ++ g :: s → g.op = GateOp.not →
      g.op.eval (g.inputs.map fun i => (run p (List.ofFn (xt c A x))).getD i false) = !c)
    (S0 : Fin m → Finset (Fin n)) (good : Fin m → Prop) [DecidablePred good]
    (hS0 : ∀ i j : Fin m, i ≠ j → (S0 i ∩ S0 j).card ≤ 1)
    (hbad : ∀ w, ¬ good w → 0 < n)
    (hgood : ∀ w, good w → inA A (out w) = false)
    (hiff : ∀ w, good w → ∀ x : Fin n → Bool,
      (∃ v ∈ S w, xt c A x v = true) ↔ ∃ v ∈ S0 w, x v = true) :
    ∑ w, (if good w then (S0 w).card - 1 else 0) ≤ gates.length := by
  have h := H n m (fun w => if good w then S0 w else Finset.univ.filter (fun v : Fin n => v.val = 0))
    (by
      intro i j hij
      by_cases hi : good i
      · by_cases hj : good j
        · simp only [hi, hj, if_true]
          exact hS0 i j hij
        · simp only [hj, if_false]
          exact le_trans (Finset.card_le_card Finset.inter_subset_right) (card_filt 0)
      · simp only [hi, if_false]
        exact le_trans (Finset.card_le_card Finset.inter_subset_left) (card_filt 0))
    (gates.map (T c (inA A))) (fun w => if good w then out w else 0)
    (by
      intro g hg
      obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp hg
      exact T_ops c (inA A) g0 (hops g0 hg0))
    (by
      intro w x
      rw [eval_eq]
      by_cases hg : good w
      · simp only [hg, if_true]
        have hs := sim c (inA A) gates (List.ofFn (xt c A x)) (List.ofFn x) (by simp)
          (by
            intro i hi
            simpa using inA_lt A i hi)
          (init c A x) (fun g hg => (hops g hg).1) (hNH x) (out w)
        rw [hgood w hg] at hs
        simp only [Bool.false_eq_true, if_false] at hs
        rw [← hs, ← eval_eq, hcorr w (xt c A x)]
        exact decide_eq_decide.mpr (hiff w hg x)
      · simp only [hg, if_false]
        rw [run_prefix _ _ _ (by simpa using hbad w hg)]
        exact getD_ofFn_filter x 0 (hbad w hg))
  rw [List.length_map] at h
  refine le_trans (Finset.sum_le_sum ?_) h
  intro w _
  by_cases hg : good w <;> simp [hg]

def N {n : ℕ} (p : List Gate) (ins : List ℕ) (x : Fin n → Bool) : Bool :=
  GateOp.not.eval (ins.map fun i => (run p (List.ofFn x)).getD i false)

theorem N_anti {n : ℕ} (p : List Gate) (hp : ∀ g ∈ p, g.op = GateOp.and ∨ g.op = GateOp.or)
    (ins : List ℕ) (x y : Fin n → Bool) (hxy : ∀ v, x v = true → y v = true) :
    N p ins y = true → N p ins x = true := by
  cases ins with
  | nil => simp [N, GateOp.eval]
  | cons i t =>
    simp only [N, GateOp.eval, List.map_cons, List.headD_cons, Bool.not_eq_eq_eq_not, Bool.not_true]
    intro h
    by_contra h1
    have h2 := run_mono p (List.ofFn x) (List.ofFn y) hp (by simp)
      (by
        intro j
        by_cases hj : j < n
        · simp only [List.getD_eq_getElem?_getD]
          rw [List.getElem?_eq_getElem (by simpa using hj),
            List.getElem?_eq_getElem (by simpa using hj)]
          simp only [List.getElem_ofFn, Option.getD_some]
          exact hxy _
        · simp [List.getD_eq_getElem?_getD, hj])
      i (by simpa using h1)
    rw [h] at h2
    exact Bool.false_ne_true h2

theorem get_split (l : List Gate) (p : List Gate) (g : Gate) (s : List Gate)
    (h : l = p ++ g :: s) : ∃ hlt : p.length < l.length, l.get ⟨p.length, hlt⟩ = g := by
  subst h
  exact ⟨by simp, by simp⟩

theorem case1 (H : HB) {n m : ℕ} (S : Fin m → Finset (Fin n))
    (hS : ∀ i j : Fin m, i ≠ j → (S i ∩ S j).card ≤ 1) (gates : List Gate)
    (out : Fin m → ℕ)
    (hops : ∀ g ∈ gates, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧
      g.inputs.length ≤ 2)
    (hcorr : ∀ (w : Fin m) (x : Fin n → Bool),
      Circuit.eval ⟨gates, out w⟩ (List.ofFn x) = decide (∃ v ∈ S w, x v = true))
    (a : Finset (Fin n))
    (hNH : ∀ (x : Fin n → Bool) p g s, gates = p ++ g :: s → g.op = GateOp.not →
      g.op.eval (g.inputs.map fun i => (run p (List.ofFn (xt false aᶜ x))).getD i false) = true) :
    ∑ w, ((S w ∩ a).card - 1) ≤ gates.length := by
  have h := restrict H S gates out hops hcorr false aᶜ hNH (fun w => S w ∩ a)
    (fun w => inA aᶜ (out w) = false)
    (by
      intro i j hij
      refine le_trans (Finset.card_le_card ?_) (hS i j hij)
      intro v
      simp only [Finset.mem_inter]
      tauto)
    (by
      intro w hw
      exact lt_of_le_of_lt (Nat.zero_le _) (inA_lt aᶜ (out w) (by simpa using hw)))
    (fun w hw => hw)
    (by
      intro w _ x
      simp only [xt, Finset.mem_compl, Finset.mem_inter]
      constructor
      · rintro ⟨v, hv, h1⟩
        by_cases hva : v ∈ a
        · exact ⟨v, ⟨hv, hva⟩, by simpa [hva] using h1⟩
        · simp [hva] at h1
      · rintro ⟨v, ⟨hv, hva⟩, h1⟩
        exact ⟨v, hv, by simpa [hva] using h1⟩)
  refine le_trans (Finset.sum_le_sum ?_) h
  intro w _
  by_cases hg : inA aᶜ (out w) = false
  · simp [hg]
  · have hf := forced S gates out hcorr false aᶜ w (by simpa using hg) (fun _ => true)
    have he : S w ∩ a = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro v hv
      rw [Finset.mem_inter] at hv
      rw [decide_eq_false_iff_not] at hf
      exact hf ⟨v, hv.1, by simp [xt, hv.2]⟩
    simp [he]

theorem case2 (H : HB) {n m : ℕ} (S : Fin m → Finset (Fin n))
    (hS : ∀ i j : Fin m, i ≠ j → (S i ∩ S j).card ≤ 1) (gates : List Gate)
    (out : Fin m → ℕ)
    (hops : ∀ g ∈ gates, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧
      g.inputs.length ≤ 2)
    (hcorr : ∀ (w : Fin m) (x : Fin n → Bool),
      Circuit.eval ⟨gates, out w⟩ (List.ofFn x) = decide (∃ v ∈ S w, x v = true))
    (b : Finset (Fin n))
    (hNH : ∀ (x : Fin n → Bool) p g s, gates = p ++ g :: s → g.op = GateOp.not →
      g.op.eval (g.inputs.map fun i => (run p (List.ofFn (xt true b x))).getD i false) = false) :
    ∑ w ∈ Finset.univ.filter (fun w => S w ∩ b = ∅), ((S w).card - 1) ≤ gates.length := by
  have h := restrict H S gates out hops hcorr true b hNH S
    (fun w => S w ∩ b = ∅) hS
    (by
      intro w hw
      obtain ⟨v, _⟩ := Finset.nonempty_iff_ne_empty.mpr hw
      exact Fin.pos v)
    (by
      intro w hw
      by_contra h1
      have hf := forced S gates out hcorr true b w (by simpa using h1) (fun _ => false)
      rw [decide_eq_true_iff] at hf
      obtain ⟨v, hv, h2⟩ := hf
      have hvb : v ∈ b := by
        by_contra h3
        simp [xt, h3] at h2
      have : v ∈ S w ∩ b := Finset.mem_inter.mpr ⟨hv, hvb⟩
      rw [hw] at this
      simp at this)
    (by
      intro w hw x
      have hd : ∀ v ∈ S w, v ∉ b := by
        intro v hv hvb
        have : v ∈ S w ∩ b := Finset.mem_inter.mpr ⟨hv, hvb⟩
        rw [hw] at this
        simp at this
      constructor
      · rintro ⟨v, hv, h1⟩
        exact ⟨v, hv, by simpa [xt, hd v hv] using h1⟩
      · rintro ⟨v, hv, h1⟩
        exact ⟨v, hv, by simpa [xt, hd v hv] using h1⟩)
  rw [Finset.sum_filter]
  exact h

theorem main (H : HB) (n m : ℕ) (S : Fin m → Finset (Fin n))
    (hS : ∀ i j : Fin m, i ≠ j → (S i ∩ S j).card ≤ 1) (gates : List Gate)
    (out : Fin m → ℕ)
    (hops : ∀ g ∈ gates, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧
      g.inputs.length ≤ 2)
    (huniq : ∀ i j : Fin gates.length, (gates.get i).op = GateOp.not →
      (gates.get j).op = GateOp.not → i = j)
    (hcorr : ∀ (w : Fin m) (x : Fin n → Bool),
      Circuit.eval ⟨gates, out w⟩ (List.ofFn x) = decide (∃ v ∈ S w, x v = true)) :
    ∃ W : ℕ, W ≤ n + 1 ∧ (1 ≤ W → ∃ a : Finset (Fin n), a.card = W - 1 ∧ ∑ w, ((S w ∩ a).card - 1) ≤ gates.length) ∧ (∀ b : Finset (Fin n), b.card = W → ∑ w ∈ Finset.univ.filter (fun w => S w ∩ b = ∅), ((S w).card - 1) ≤ gates.length) := by
  by_cases hex : ∃ g ∈ gates, g.op = GateOp.not
  · obtain ⟨g, hg, hgn⟩ := hex
    obtain ⟨p, s, hsplit⟩ := List.append_of_mem hg
    have U : ∀ p1 g1 s1, gates = p1 ++ g1 :: s1 → g1.op = GateOp.not → p1.length = p.length := by
      intro p1 g1 s1 h hn
      obtain ⟨h1, e1⟩ := get_split gates p1 g1 s1 h
      obtain ⟨h2, e2⟩ := get_split gates p g s hsplit
      have := huniq ⟨_, h1⟩ ⟨_, h2⟩ (by rw [e1]; exact hn) (by rw [e2]; exact hgn)
      exact congrArg Fin.val this
    have hp : ∀ g1 ∈ p, g1.op = GateOp.and ∨ g1.op = GateOp.or := by
      intro g1 hg1
      have hmem : g1 ∈ gates := by
        rw [hsplit]
        exact List.mem_append_left _ hg1
      rcases (hops g1 hmem).1 with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exfalso
        obtain ⟨p1, p2, hp12⟩ := List.append_of_mem hg1
        have := U p1 g1 (p2 ++ g :: s) (by rw [hsplit, hp12]; simp) h
        rw [hp12] at this
        simp at this
    have conv : ∀ (y : Fin n → Bool) (d : Bool), N p g.inputs y = d →
        ∀ p1 g1 s1, gates = p1 ++ g1 :: s1 → g1.op = GateOp.not →
        g1.op.eval (g1.inputs.map fun i => (run p1 (List.ofFn y)).getD i false) = d := by
      intro y d hN p1 g1 s1 h hn
      have hlen := U p1 g1 s1 h hn
      rw [hsplit] at h
      obtain ⟨e1, e2⟩ := List.append_inj h hlen.symm
      have e3 : g = g1 := (List.cons.inj e2).1
      subst e1
      subst e3
      rw [hn]
      exact hN
    have hQ : ∃ k, ∀ b : Finset (Fin n), b.card = k →
        N p g.inputs (fun v => decide (v ∈ b)) = false := by
      refine ⟨n + 1, ?_⟩
      intro b hb
      have := Finset.card_le_univ b
      simp at this
      omega
    classical
    refine ⟨Nat.find hQ, ?_, ?_, ?_⟩
    · apply Nat.find_min'
      intro b hb
      have := Finset.card_le_univ b
      simp at this
      omega
    · intro hW
      have hmin := Nat.find_min hQ (m := Nat.find hQ - 1) (by omega)
      push_neg at hmin
      obtain ⟨a, ha, hNa⟩ := hmin
      refine ⟨a, ha, case1 H S hS gates out hops hcorr a ?_⟩
      intro x
      apply conv
      apply N_anti p hp g.inputs _ _ _ (by simpa using hNa)
      intro v
      simp only [xt, Finset.mem_compl]
      by_cases hva : v ∈ a <;> simp [hva]
    · intro b hb
      have hNb := Nat.find_spec hQ b hb
      refine case2 H S hS gates out hops hcorr b ?_
      intro x
      apply conv
      by_contra h1
      have h2 := N_anti p hp g.inputs (fun v => decide (v ∈ b)) (xt true b x)
        (by
          intro v hv
          simp only [decide_eq_true_eq] at hv
          simp [xt, hv])
        (by simpa using h1)
      rw [hNb] at h2
      exact Bool.false_ne_true h2
  · refine ⟨n + 1, le_refl _, ?_, ?_⟩
    · intro _
      refine ⟨Finset.univ, by simp, ?_⟩
      have h := case1 H S hS gates out hops hcorr Finset.univ
        (by
          intro x p g s hsplit hn
          exfalso
          exact hex ⟨g, by rw [hsplit]; simp, hn⟩)
      simpa using h
    · intro b hb
      have := Finset.card_le_univ b
      simp at this
      omega

end PEqualNP.Outside.L_meta_714_aux

theorem PEqualNP.Outside.L_meta_714 : (∀ (n m : ℕ) (S : Fin m → Finset (Fin n)), (∀ i j : Fin m, i ≠ j → (S i ∩ S j).card ≤ 1) → ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (out : Fin m → ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) → (∀ (w : Fin m) (x : Fin n → Bool), (PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, out w⟩ (List.ofFn x)) = decide (∃ v ∈ S w, x v = true)) → ∑ w, ((S w).card - 1) ≤ gates.length) → ∀ (n m : ℕ) (S : Fin m → Finset (Fin n)), (∀ i j : Fin m, i ≠ j → (S i ∩ S j).card ≤ 1) → ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (out : Fin m → ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ (w : Fin m) (x : Fin n → Bool), PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, out w⟩ (List.ofFn x) = decide (∃ v ∈ S w, x v = true)) → ∃ W : ℕ, W ≤ n + 1 ∧ (1 ≤ W → ∃ a : Finset (Fin n), a.card = W - 1 ∧ ∑ w, ((S w ∩ a).card - 1) ≤ gates.length) ∧ (∀ b : Finset (Fin n), b.card = W → ∑ w ∈ Finset.univ.filter (fun w => S w ∩ b = ∅), ((S w).card - 1) ≤ gates.length) := by
  intro H n m S hS gates out hops huniq hcorr
  exact PEqualNP.Outside.L_meta_714_aux.main H n m S hS gates out hops huniq hcorr
