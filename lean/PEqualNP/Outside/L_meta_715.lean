import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_715_aux

open PEqualNP.CircuitLowerBounds

def val (w : List Bool) (i : ℕ) : Bool := w.getD i false

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map (val w))]

theorem eval_eq (gs : List Gate) (o : ℕ) (x : List Bool) :
    Circuit.eval ⟨gs, o⟩ x = val (gs.foldl step x) o := rfl

theorem len_step (w : List Bool) (g : Gate) : (step w g).length = w.length + 1 := by
  simp [step]

theorem len_foldl (gs : List Gate) : ∀ w : List Bool,
    (gs.foldl step w).length = w.length + gs.length := by
  induction gs with
  | nil => intro w; simp
  | cons g gs ih => intro w; rw [List.foldl_cons, ih, len_step, List.length_cons]; omega

theorem val_snoc (w : List Bool) (v : Bool) (i : ℕ) :
    val (w ++ [v]) i = if i < w.length then val w i else if i = w.length then v else false := by
  unfold val
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
  split_ifs with h1 h2
  · rfl
  · subst h2; simp
  · obtain ⟨k, hk⟩ : ∃ k, i - w.length = k + 1 := ⟨i - w.length - 1, by omega⟩
    rw [hk]; simp

theorem val_big (w : List Bool) (i : ℕ) (h : w.length ≤ i) : val w i = false := by
  unfold val
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem val_foldl_lt (gs : List Gate) : ∀ (w : List Bool) (i : ℕ), i < w.length →
    val (gs.foldl step w) i = val w i := by
  induction gs with
  | nil => intro w i h; rfl
  | cons g gs ih =>
    intro w i h
    rw [List.foldl_cons, ih _ _ (by rw [len_step]; omega)]
    unfold step
    rw [val_snoc, if_pos h]

theorem val_ofFn {n : ℕ} (f : Fin n → Bool) (i : ℕ) :
    val (List.ofFn f) i = if h : i < n then f ⟨i, h⟩ else false := by
  unfold val
  split_ifs with h
  · simp [List.getD_eq_getElem?_getD, List.getElem?_ofFn, h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_ofFn, h]

def tr (ρ : ℕ → Option Bool) (c : Bool) (g : Gate) : Gate :=
  match g.op with
  | GateOp.not => if c then ⟨GateOp.and, []⟩ else ⟨GateOp.or, []⟩
  | GateOp.and => if g.inputs.any (fun i => ρ i == some false) then ⟨GateOp.or, []⟩
      else ⟨GateOp.and, g.inputs.filter (fun i => ρ i != some true)⟩
  | GateOp.or => if g.inputs.any (fun i => ρ i == some true) then ⟨GateOp.and, []⟩
      else ⟨GateOp.or, g.inputs.filter (fun i => ρ i != some false)⟩
  | _ => g

theorem all_filter (ρ : ℕ → Option Bool) (w w2 : List Bool)
    (hv : ∀ i, val w i = (ρ i).getD (val w2 i)) : ∀ l : List ℕ,
    (∀ i ∈ l, ρ i ≠ some false) →
    ((l.filter (fun i => ρ i != some true)).map (val w2)).all id = (l.map (val w)).all id := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a l ih =>
    intro h
    have h1 := ih (fun i hi => h i (List.mem_cons_of_mem a hi))
    have h2 := h a List.mem_cons_self
    have h3 := hv a
    rcases hρ : ρ a with _ | b
    · rw [hρ] at h3
      simp only [List.filter_cons, hρ, List.map_cons, List.all_cons, h3]
      simp at h1 ⊢
      simp [h1]
    · cases b
      · exact absurd hρ h2
      · rw [hρ] at h3
        simp only [List.filter_cons, hρ, List.map_cons, List.all_cons, h3]
        simp at h1 ⊢
        simp [h1]

theorem any_filter (ρ : ℕ → Option Bool) (w w2 : List Bool)
    (hv : ∀ i, val w i = (ρ i).getD (val w2 i)) : ∀ l : List ℕ,
    (∀ i ∈ l, ρ i ≠ some true) →
    ((l.filter (fun i => ρ i != some false)).map (val w2)).any id = (l.map (val w)).any id := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a l ih =>
    intro h
    have h1 := ih (fun i hi => h i (List.mem_cons_of_mem a hi))
    have h2 := h a List.mem_cons_self
    have h3 := hv a
    rcases hρ : ρ a with _ | b
    · rw [hρ] at h3
      simp only [List.filter_cons, hρ, List.map_cons, List.any_cons, h3]
      simp at h1 ⊢
      simp [h1]
    · cases b
      · rw [hρ] at h3
        simp only [List.filter_cons, hρ, List.map_cons, List.any_cons, h3]
        simp at h1 ⊢
        simp [h1]
      · exact absurd hρ h2

theorem tr_eval (ρ : ℕ → Option Bool) (c : Bool) (g : Gate) (w w2 : List Bool)
    (hv : ∀ i, val w i = (ρ i).getD (val w2 i))
    (hc : g.op = GateOp.not → g.op.eval (g.inputs.map (val w)) = c)
    (hop : g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) :
    (tr ρ c g).op.eval ((tr ρ c g).inputs.map (val w2)) = g.op.eval (g.inputs.map (val w)) := by
  rcases g with ⟨op, l⟩
  simp only at hop hc
  rcases hop with rfl | rfl | rfl
  · simp only [tr]
    split_ifs with h
    · obtain ⟨i, hi, hi2⟩ := List.any_eq_true.mp h
      have h3 := hv i
      rw [beq_iff_eq.mp hi2] at h3
      have : (l.map (val w)).all id = false := by
        rw [List.all_eq_false]
        exact ⟨val w i, List.mem_map_of_mem hi, by simp [h3]⟩
      simp [GateOp.eval, this]
    · simp only [GateOp.eval]
      apply all_filter ρ w w2 hv
      intro i hi hi2
      exact h (List.any_eq_true.mpr ⟨i, hi, by simp [hi2]⟩)
  · simp only [tr]
    split_ifs with h
    · obtain ⟨i, hi, hi2⟩ := List.any_eq_true.mp h
      have h3 := hv i
      rw [beq_iff_eq.mp hi2] at h3
      have : (l.map (val w)).any id = true := by
        rw [List.any_eq_true]
        exact ⟨val w i, List.mem_map_of_mem hi, by simp [h3]⟩
      simp [GateOp.eval, this]
    · simp only [GateOp.eval]
      apply any_filter ρ w w2 hv
      intro i hi hi2
      exact h (List.any_eq_true.mpr ⟨i, hi, by simp [hi2]⟩)
  · rw [hc rfl]
    cases c <;> simp [tr, GateOp.eval]

theorem tr_ok (ρ : ℕ → Option Bool) (c : Bool) (g : Gate)
    (hop : (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2) :
    ((tr ρ c g).op = GateOp.and ∨ (tr ρ c g).op = GateOp.or) ∧ (tr ρ c g).inputs.length ≤ 2 := by
  rcases g with ⟨op, l⟩
  obtain ⟨hop, hl⟩ := hop
  simp only at hop hl
  rcases hop with rfl | rfl | rfl
  · simp only [tr]
    split_ifs
    · simp
    · exact ⟨Or.inl rfl, le_trans (List.length_filter_le _ _) hl⟩
  · simp only [tr]
    split_ifs
    · simp
    · exact ⟨Or.inr rfl, le_trans (List.length_filter_le _ _) hl⟩
  · cases c <;> simp [tr]

def Inv (ρ : ℕ → Option Bool) (w w2 : List Bool) : Prop :=
  w.length = w2.length ∧ ∀ i, val w i = (ρ i).getD (val w2 i)

theorem sim (ρ : ℕ → Option Bool) (c : Bool) (gs : List Gate) : ∀ (w w2 : List Bool),
    Inv ρ w w2 → (∀ i, w.length ≤ i → ρ i = none) →
    (∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧
      g.inputs.length ≤ 2) →
    (∀ pre g post, gs = pre ++ g :: post → g.op = GateOp.not →
      g.op.eval (g.inputs.map (val (pre.foldl step w))) = c) →
    Inv ρ (gs.foldl step w) ((gs.map (tr ρ c)).foldl step w2) := by
  induction gs with
  | nil => intro w w2 h _ _ _; exact h
  | cons g gs ih =>
    intro w w2 h hρ hop hc
    rw [List.map_cons, List.foldl_cons, List.foldl_cons]
    have hg := hop g List.mem_cons_self
    have he := tr_eval ρ c g w w2 h.2 (fun hn => hc [] g gs rfl hn) hg.1
    apply ih
    · refine ⟨by rw [len_step, len_step, h.1], ?_⟩
      intro i
      unfold step
      rw [val_snoc, val_snoc, he, ← h.1]
      split_ifs with h1 h2
      · exact h.2 i
      · rw [hρ i (by omega)]; rfl
      · rw [hρ i (by omega)]; rfl
    · intro i hi
      rw [len_step] at hi
      exact hρ i (by omega)
    · intro g2 hg2
      exact hop g2 (List.mem_cons_of_mem g hg2)
    · intro pre g2 post e hn
      have := hc (g :: pre) g2 post (by rw [e]; rfl) hn
      simpa using this

def app {n : ℕ} (ρ : ℕ → Option Bool) (x : Fin n → Bool) : Fin n → Bool :=
  fun v => (ρ v).getD (x v)

def nv {n : ℕ} (pre : List Gate) (g : Gate) (y : Fin n → Bool) : Bool :=
  g.op.eval (g.inputs.map (val (pre.foldl step (List.ofFn y))))

theorem restr (n : ℕ) (gates : List Gate)
    (hop : ∀ g ∈ gates, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧
      g.inputs.length ≤ 2)
    (ρ : ℕ → Option Bool) (hρ : ∀ i, n ≤ i → ρ i = none) (c : Bool)
    (hc : ∀ (x : Fin n → Bool) (pre : List Gate) (g : Gate) (post : List Gate),
      gates = pre ++ g :: post → g.op = GateOp.not → nv pre g (app ρ x) = c) :
    ∃ gates2 : List Gate, gates2.length = gates.length ∧
      (∀ g ∈ gates2, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) ∧
      (∀ (x : Fin n → Bool) (idx : ℕ), n ≤ idx →
        Circuit.eval ⟨gates2, idx⟩ (List.ofFn x) =
          Circuit.eval ⟨gates, idx⟩ (List.ofFn (app ρ x))) ∧
      (∀ (x : Fin n → Bool) (idx : ℕ), idx < n →
        Circuit.eval ⟨gates2, idx⟩ (List.ofFn x) = Circuit.eval ⟨gates, idx⟩ (List.ofFn x)) := by
  refine ⟨gates.map (tr ρ c), by simp, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp hg
    exact tr_ok ρ c g0 (hop g0 hg0)
  · intro x idx hidx
    have h0 : Inv ρ (List.ofFn (app ρ x)) (List.ofFn x) := by
      refine ⟨by simp, ?_⟩
      intro i
      rw [val_ofFn, val_ofFn]
      split_ifs with h
      · rfl
      · rw [hρ i (by omega)]; rfl
    have h1 := sim ρ c gates _ _ h0 (by intro i hi; simp at hi; exact hρ i hi) hop
      (fun pre g post e hn => hc x pre g post e hn)
    rw [eval_eq, eval_eq, h1.2 idx, hρ idx hidx]
    rfl
  · intro x idx hidx
    rw [eval_eq, eval_eq, val_foldl_lt _ _ _ (by simpa using hidx),
      val_foldl_lt _ _ _ (by simpa using hidx)]

theorem mono (gs : List Gate) : ∀ (w w2 : List Bool),
    (∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or) → w.length = w2.length →
    (∀ i, val w i = true → val w2 i = true) →
    ∀ i, val (gs.foldl step w) i = true → val (gs.foldl step w2) i = true := by
  induction gs with
  | nil => intro w w2 _ _ h; exact h
  | cons g gs ih =>
    intro w w2 hop hl h
    rw [List.foldl_cons, List.foldl_cons]
    apply ih
    · intro g2 hg2
      exact hop g2 (List.mem_cons_of_mem g hg2)
    · rw [len_step, len_step, hl]
    · intro i
      unfold step
      rw [val_snoc, val_snoc, ← hl]
      split_ifs with h1 h2
      · exact h i
      · rcases g with ⟨op, l⟩
        have ho := hop ⟨op, l⟩ List.mem_cons_self
        simp only at ho
        rcases ho with rfl | rfl
        · simp only [GateOp.eval, List.all_eq_true, List.mem_map]
          rintro hh b ⟨a, ha, rfl⟩
          exact h a (hh _ ⟨a, ha, rfl⟩)
        · simp only [GateOp.eval, List.any_eq_true, List.mem_map]
          rintro ⟨b, ⟨a, ha, rfl⟩, hb⟩
          exact ⟨val w2 a, ⟨a, ha, rfl⟩, h a hb⟩
      · exact id

theorem anti {n : ℕ} (pre : List Gate) (g : Gate) (y y2 : Fin n → Bool)
    (hpre : ∀ g ∈ pre, g.op = GateOp.and ∨ g.op = GateOp.or) (hg : g.op = GateOp.not)
    (hy : ∀ v, y v = true → y2 v = true) (h : nv pre g y2 = true) : nv pre g y = true := by
  rcases g with ⟨op, l⟩
  simp only at hg
  subst hg
  have hm := mono pre (List.ofFn y) (List.ofFn y2) hpre (by simp) (by
    intro i
    rw [val_ofFn, val_ofFn]
    split_ifs with h1
    · exact hy _
    · exact id)
  cases l with
  | nil => simp [nv, GateOp.eval]
  | cons a l =>
    simp only [nv, GateOp.eval, List.map_cons, List.headD_cons] at h ⊢
    by_contra hh
    have h5 := hm a (by simpa using hh)
    rw [h5] at h
    simp at h

def U (gates : List Gate) : Prop :=
  ∀ (i j : ℕ) (g g2 : Gate), gates[i]? = some g → gates[j]? = some g2 →
    g.op = GateOp.not → g2.op = GateOp.not → i = j

theorem pre_ok (gates pre post : List Gate) (g : Gate) (hU : U gates)
    (hop : ∀ g ∈ gates, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧
      g.inputs.length ≤ 2)
    (e : gates = pre ++ g :: post) (hg : g.op = GateOp.not) :
    ∀ g2 ∈ pre, g2.op = GateOp.and ∨ g2.op = GateOp.or := by
  intro g2 hg2
  subst e
  rcases (hop g2 (by simp [hg2])).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exfalso
    obtain ⟨i, hi, hi2⟩ := List.getElem_of_mem hg2
    have h1 : (pre ++ g :: post)[i]? = some g2 := by
      rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi, hi2]
    have h2 : (pre ++ g :: post)[pre.length]? = some g := by simp
    have := hU i pre.length g2 g h1 h2 h hg
    omega

theorem dec_unique (gates pre post pre2 post2 : List Gate) (g g2 : Gate) (hU : U gates)
    (e : gates = pre ++ g :: post) (e2 : gates = pre2 ++ g2 :: post2)
    (hg : g.op = GateOp.not) (hg2 : g2.op = GateOp.not) : pre = pre2 ∧ g = g2 := by
  have h1 : gates[pre.length]? = some g := by rw [e]; simp
  have h2 : gates[pre2.length]? = some g2 := by rw [e2]; simp
  have hl := hU _ _ g g2 h1 h2 hg hg2
  have := List.append_inj (e.symm.trans e2) hl
  exact ⟨this.1, (List.cons.inj this.2).1⟩

def F (gates : List Gate) (n : ℕ) (y : Fin n → Bool) : Prop :=
  ∀ pre g post, gates = pre ++ g :: post → g.op = GateOp.not → nv pre g y = true

def G (gates : List Gate) (n : ℕ) (y : Fin n → Bool) : Prop :=
  ∀ pre g post, gates = pre ++ g :: post → g.op = GateOp.not → nv pre g y = false

theorem notG_F (gates : List Gate) (n : ℕ) (y : Fin n → Bool) (hU : U gates)
    (h : ¬ G gates n y) : F gates n y := by
  unfold G at h
  push_neg at h
  obtain ⟨pre, g, post, e, hg, hv⟩ := h
  intro pre2 g2 post2 e2 hg2
  obtain ⟨rfl, rfl⟩ := dec_unique gates pre post pre2 post2 g g2 hU e e2 hg hg2
  simpa using hv

def NoNot : Prop :=
  ∀ (n m : ℕ) (S : Fin m → Finset (Fin n)), (∀ i j : Fin m, i ≠ j → (S i ∩ S j).card ≤ 1) → ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (out : Fin m → ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) → (∀ (w : Fin m) (x : Fin n → Bool), (PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, out w⟩ (List.ofFn x)) = decide (∃ v ∈ S w, x v = true)) → ∑ w, ((S w).card - 1) ≤ gates.length

theorem route1 (hH : NoNot) (n m : ℕ) (S : Fin m → Finset (Fin n))
    (hS : ∀ i j : Fin m, i ≠ j → (S i ∩ S j).card ≤ 1) (gates : List Gate) (out : Fin m → ℕ)
    (hop : ∀ g ∈ gates, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧
      g.inputs.length ≤ 2)
    (hU : U gates)
    (hev : ∀ (w : Fin m) (x : Fin n → Bool),
      Circuit.eval ⟨gates, out w⟩ (List.ofFn x) = decide (∃ v ∈ S w, x v = true))
    (K : ℕ) (a : Finset (Fin n)) (hF : F gates n (fun v => decide (v ∈ a)))
    (hK : K ≤ ∑ w, ((S w ∩ a).card - 1)) : K ≤ gates.length := by
  let ρ : ℕ → Option Bool := fun i =>
    if h : i < n then (if (⟨i, h⟩ : Fin n) ∈ a then none else some false) else none
  have happ : ∀ (x : Fin n → Bool) (v : Fin n), app ρ x v = (decide (v ∈ a) && x v) := by
    intro x v
    simp only [app, ρ, v.isLt, dif_pos, Fin.eta]
    split_ifs with h <;> simp [h]
  obtain ⟨gates2, hlen, hok, hge, hlt⟩ := restr n gates hop ρ
    (by intro i hi; simp only [ρ]; rw [dif_neg (by omega)]) true
    (by
      intro x pre g post e hg
      refine anti pre g (app ρ x) (fun v => decide (v ∈ a)) (pre_ok gates pre post g hU hop e hg)
        hg ?_ (hF pre g post e hg)
      intro v hv
      rw [happ] at hv
      simp only [Bool.and_eq_true] at hv
      exact hv.1)
  have key := hH n m (fun w => if out w < n then S w else S w ∩ a) (by
    intro i j hij
    refine le_trans (Finset.card_le_card ?_) (hS i j hij)
    intro v
    simp only [Finset.mem_inter]
    split_ifs <;> (try simp only [Finset.mem_inter]) <;> tauto) gates2 out hok (by
    intro w x
    by_cases h : out w < n
    · rw [hlt x _ h, hev, if_pos h]
    · rw [hge x _ (by omega), hev, if_neg h]
      congr 1
      apply propext
      constructor
      · rintro ⟨v, hv, hv2⟩
        rw [happ] at hv2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hv2
        exact ⟨v, Finset.mem_inter.mpr ⟨hv, hv2.1⟩, hv2.2⟩
      · rintro ⟨v, hv, hv2⟩
        refine ⟨v, (Finset.mem_inter.mp hv).1, ?_⟩
        rw [happ]
        simp [(Finset.mem_inter.mp hv).2, hv2])
  rw [hlen] at key
  refine le_trans hK (le_trans (Finset.sum_le_sum ?_) key)
  intro w _
  have : (S w ∩ a).card ≤ (if out w < n then S w else S w ∩ a).card := by
    apply Finset.card_le_card
    split_ifs
    · exact Finset.inter_subset_left
    · exact le_rfl
  omega

theorem route2 (hH : NoNot) (n m : ℕ) (S : Fin m → Finset (Fin n))
    (hS : ∀ i j : Fin m, i ≠ j → (S i ∩ S j).card ≤ 1) (gates : List Gate) (out : Fin m → ℕ)
    (hop : ∀ g ∈ gates, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧
      g.inputs.length ≤ 2)
    (hU : U gates)
    (hev : ∀ (w : Fin m) (x : Fin n → Bool),
      Circuit.eval ⟨gates, out w⟩ (List.ofFn x) = decide (∃ v ∈ S w, x v = true))
    (K : ℕ) (b : Finset (Fin n)) (hG : G gates n (fun v => decide (v ∈ b)))
    (hK : K ≤ ∑ w ∈ Finset.univ.filter (fun w => S w ∩ b = ∅), ((S w).card - 1)) :
    K ≤ gates.length := by
  let ρ : ℕ → Option Bool := fun i =>
    if h : i < n then (if (⟨i, h⟩ : Fin n) ∈ b then some true else none) else none
  have happ : ∀ (x : Fin n → Bool) (v : Fin n), app ρ x v = (decide (v ∈ b) || x v) := by
    intro x v
    simp only [app, ρ, v.isLt, dif_pos, Fin.eta]
    split_ifs with h <;> simp [h]
  obtain ⟨gates2, hlen, hok, hge, hlt⟩ := restr n gates hop ρ
    (by intro i hi; simp only [ρ]; rw [dif_neg (by omega)]) false
    (by
      intro x pre g post e hg
      by_contra hne
      have ht : nv pre g (app ρ x) = true := by simpa using hne
      have := anti pre g (fun v => decide (v ∈ b)) (app ρ x)
        (pre_ok gates pre post g hU hop e hg) hg (by
          intro v hv
          rw [happ, hv]
          rfl) ht
      rw [hG pre g post e hg] at this
      exact Bool.false_ne_true this)
  have key := hH n m (fun w => if S w ∩ b = ∅ then S w else ∅) (by
    intro i j hij
    refine le_trans (Finset.card_le_card ?_) (hS i j hij)
    intro v
    simp only [Finset.mem_inter]
    split_ifs <;> simp) gates2
    (fun w => if S w ∩ b = ∅ then out w else n + gates.length) hok (by
    intro w x
    by_cases hb : S w ∩ b = ∅
    · simp only [if_pos hb]
      by_cases h : out w < n
      · rw [hlt x _ h, hev]
      · rw [hge x _ (by omega), hev]
        congr 1
        apply propext
        constructor
        · rintro ⟨v, hv, hv2⟩
          refine ⟨v, hv, ?_⟩
          rw [happ] at hv2
          have hvb : v ∉ b := by
            intro hvb
            have : v ∈ S w ∩ b := Finset.mem_inter.mpr ⟨hv, hvb⟩
            rw [hb] at this
            simp at this
          simpa [hvb] using hv2
        · rintro ⟨v, hv, hv2⟩
          refine ⟨v, hv, ?_⟩
          rw [happ, hv2]
          simp
    · simp only [if_neg hb]
      rw [eval_eq, val_big _ _ (by rw [len_foldl, hlen]; simp)]
      simp)
  rw [hlen] at key
  refine le_trans hK (le_trans ?_ key)
  rw [Finset.sum_filter]
  apply Finset.sum_le_sum
  intro w _
  split_ifs <;> simp

end PEqualNP.Outside.L_meta_715_aux

open PEqualNP.Outside.L_meta_715_aux in
theorem PEqualNP.Outside.L_meta_715 : (∀ (n m : ℕ) (S : Fin m → Finset (Fin n)), (∀ i j : Fin m, i ≠ j → (S i ∩ S j).card ≤ 1) → ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (out : Fin m → ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) → (∀ (w : Fin m) (x : Fin n → Bool), (PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, out w⟩ (List.ofFn x)) = decide (∃ v ∈ S w, x v = true)) → ∑ w, ((S w).card - 1) ≤ gates.length) → ∀ (n m : ℕ) (S : Fin m → Finset (Fin n)), (∀ i j : Fin m, i ≠ j → (S i ∩ S j).card ≤ 1) → ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (out : Fin m → ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ (w : Fin m) (x : Fin n → Bool), PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, out w⟩ (List.ofFn x) = decide (∃ v ∈ S w, x v = true)) → ∀ K : ℕ, (∀ W : ℕ, W ≤ n + 1 → (1 ≤ W ∧ ∀ a : Finset (Fin n), a.card = W - 1 → K ≤ ∑ w, ((S w ∩ a).card - 1)) ∨ (∃ b : Finset (Fin n), b.card = W ∧ K ≤ ∑ w ∈ Finset.univ.filter (fun w => S w ∩ b = ∅), ((S w).card - 1))) → K ≤ gates.length := by
  intro hH n m S hS gates out hop hU0 hev K hW
  have hU : U gates := by
    intro i j g g2 hi hj hg hg2
    obtain ⟨hi1, hi2⟩ := List.getElem?_eq_some_iff.mp hi
    obtain ⟨hj1, hj2⟩ := List.getElem?_eq_some_iff.mp hj
    have := hU0 ⟨i, hi1⟩ ⟨j, hj1⟩ (by simpa [hi2] using hg) (by simpa [hj2] using hg2)
    exact congrArg Fin.val this
  have main : ∀ W : ℕ, W ≤ n + 1 →
      (∃ c : Finset (Fin n), c.card = W ∧ ¬ G gates n (fun v => decide (v ∈ c))) ∨
        K ≤ gates.length := by
    intro W
    induction W with
    | zero =>
      intro hW0
      rcases hW 0 hW0 with ⟨h1, _⟩ | ⟨b, hb, hK⟩
      · omega
      · by_cases hG : G gates n (fun v => decide (v ∈ b))
        · exact Or.inr (route2 hH n m S hS gates out hop hU hev K b hG hK)
        · exact Or.inl ⟨b, hb, hG⟩
    | succ W ih =>
      intro hW1
      rcases ih (by omega) with ⟨c, hc, hGc⟩ | h
      · rcases hW (W + 1) hW1 with ⟨_, ha⟩ | ⟨b, hb, hK⟩
        · exact Or.inr (route1 hH n m S hS gates out hop hU hev K c
            (notG_F gates n _ hU hGc) (ha c (by omega)))
        · by_cases hG : G gates n (fun v => decide (v ∈ b))
          · exact Or.inr (route2 hH n m S hS gates out hop hU hev K b hG hK)
          · exact Or.inl ⟨b, hb, hG⟩
      · exact Or.inr h
  rcases main (n + 1) le_rfl with ⟨c, hc, _⟩ | h
  · have := Finset.card_le_univ c
    simp at this
    omega
  · exact h
