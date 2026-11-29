import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_1050_aux

open PEqualNP.CircuitLowerBounds

def M : Nat := 18446744073709551615

def pairs (f : Nat → Nat → Bool) : List Nat → Bool
  | [] => false
  | a :: t => (a :: t).any (fun b => f a b) || pairs f t

def go : Nat → List Nat → List Nat → Bool
  | _, _, [] => true
  | 0, _, _ :: _ => false
  | k + 1, L, o :: t =>
    decide ((o :: t).length ≤ k + 1) &&
    (if (o :: t).length = k + 1 then
      ((o :: t).any fun q => [q, M ^^^ q].any fun tg =>
        (L.filter fun x => tg &&& x == tg).any fun a => (L.filter fun x => tg &&& x == tg).any fun b =>
          (a &&& b == tg) && go k ((a &&& b) :: (M ^^^ (a &&& b)) :: L)
            ((o :: t).filter fun p => !(p == (a &&& b)) && !(p == (M ^^^ (a &&& b)))))
    else pairs (fun a b => go k ((a &&& b) :: (M ^^^ (a &&& b)) :: L)
          ((o :: t).filter fun p => !(p == (a &&& b)) && !(p == (M ^^^ (a &&& b))))) L)

def L0 : List Nat := [0, 18446744073709551615, 0xaaaaaaaaaaaaaaaa, 0x5555555555555555, 0xcccccccccccccccc, 0x3333333333333333, 0xf0f0f0f0f0f0f0f0, 0x0f0f0f0f0f0f0f0f, 0xff00ff00ff00ff00, 0x00ff00ff00ff00ff, 0xffff0000ffff0000, 0x0000ffff0000ffff, 0xffffffff00000000, 0x00000000ffffffff]

def outs : List Nat := [0xfefefefefefefefe, 0xffffffaaffffffaa, 0xffffffffffccffcc, 0xfffffffffffff0f0]

theorem go_false : go 6 L0 outs = false := by decide +kernel

inductive RF : List Nat → Nat → List Nat → Prop
  | refl (L : List Nat) : RF L 0 L
  | step {L L' : List Nat} {c : Nat} (a b : Nat) : a ∈ L → b ∈ L →
      RF ((a &&& b) :: (M ^^^ (a &&& b)) :: L) c L' → RF L (c + 1) L'

theorem RF_snoc {L L' : List Nat} {c : Nat} (h : RF L c L') (a b : Nat) (ha : a ∈ L') (hb : b ∈ L') :
    RF L (c + 1) ((a &&& b) :: (M ^^^ (a &&& b)) :: L') := by
  induction h with
  | refl L => exact RF.step a b ha hb (RF.refl _)
  | step a' b' ha' hb' _ ih => exact RF.step a' b' ha' hb' (ih ha hb)

abbrev R (p q : Nat) : Prop := p ≠ q ∧ p ≠ M ^^^ q ∧ q ≠ M ^^^ p

theorem filt_len (h : Nat) (miss : List Nat) (hm : miss.Pairwise R) :
    miss.length ≤ (miss.filter fun p => !(p == h) && !(p == (M ^^^ h))).length + 1 := by
  induction miss with
  | nil => simp
  | cons p t ih =>
    rw [List.pairwise_cons] at hm
    by_cases hp : p = h ∨ p = M ^^^ h
    · have ht : t.filter (fun p => !(p == h) && !(p == (M ^^^ h))) = t := by
        rw [List.filter_eq_self]
        intro q hq
        have r := hm.1 q hq
        rcases hp with hp | hp
        · have h1 : q ≠ h := fun e => r.1 (by rw [hp, e])
          have h2 : q ≠ M ^^^ h := fun e => r.2.2 (by rw [e, hp])
          simp [h1, h2]
        · have h1 : q ≠ h := fun e => r.2.1 (by rw [hp, e])
          have h2 : q ≠ M ^^^ h := fun e => r.1 (by rw [hp, e])
          simp [h1, h2]
      have hf : (!(p == h) && !(p == (M ^^^ h))) = false := by
        rcases hp with hp | hp <;> simp [hp]
      rw [List.filter_cons_of_neg (by simp [hf]), ht]
      simp
    · have hp1 : p ≠ h := fun e => hp (Or.inl e)
      have hp2 : p ≠ M ^^^ h := fun e => hp (Or.inr e)
      rw [List.filter_cons_of_pos (by simp [hp1, hp2])]
      have := ih hm.2
      simp only [List.length_cons]
      omega

theorem count_len {L L' : List Nat} {c : Nat} (h : RF L c L') : ∀ miss : List Nat, miss.Pairwise R →
    (∀ o ∈ miss, o ∈ L') → (∀ o ∈ miss, o ∉ L) → miss.length ≤ c := by
  induction h with
  | refl L =>
    intro miss _ hin hd
    cases miss with
    | nil => simp
    | cons o t => exact absurd (hin o (by simp)) (hd o (by simp))
  | step a b _ _ _ ih =>
    intro miss hp hin hd
    have h1 := ih (miss.filter fun p => !(p == (a &&& b)) && !(p == (M ^^^ (a &&& b)))) (hp.filter _)
      (fun q hq => hin q (List.mem_of_mem_filter hq))
      (by
        intro q hq
        have h2 := List.mem_filter.1 hq
        have h3 := h2.2
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at h3
        simp only [List.mem_cons, not_or]
        exact ⟨h3.1, h3.2, hd q h2.1⟩)
    have h4 := filt_len (a &&& b) miss hp
    omega

theorem hit (h : Nat) (miss : List Nat)
    (hl : (miss.filter fun p => !(p == h) && !(p == (M ^^^ h))).length < miss.length) :
    ∃ q ∈ miss, q = h ∨ q = M ^^^ h := by
  by_contra hne
  push Not at hne
  have hh : miss.filter (fun p => !(p == h) && !(p == (M ^^^ h))) = miss :=
    List.filter_eq_self.2 (fun q hq => by have := hne q hq; simp [this.1, this.2])
  rw [hh] at hl
  omega

theorem and_left (a b : Nat) : (a &&& b) &&& a = a &&& b := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl

theorem and_right (a b : Nat) : (a &&& b) &&& b = a &&& b := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl

theorem tgt_complete (L miss : List Nat) (a b q : Nat) (ha : a ∈ L) (hb : b ∈ L) (hq : q ∈ miss)
    (hqq : q = a &&& b ∨ q = M ^^^ (a &&& b)) (g : Nat → Nat → Bool) (hg : g a b = true) :
    (miss.any fun q => [q, M ^^^ q].any fun tg =>
      (L.filter fun x => tg &&& x == tg).any fun a => (L.filter fun x => tg &&& x == tg).any fun b =>
        (a &&& b == tg) && g a b) = true := by
  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false]
  refine ⟨q, hq, a &&& b, ?_, a, ⟨ha, and_left a b⟩, b, ⟨hb, and_right a b⟩, rfl, hg⟩
  rcases hqq with e | e
  · exact Or.inl e.symm
  · right; rw [e, Nat.xor_xor_cancel_left]

theorem pairs_complete (f : Nat → Nat → Bool) (hs : ∀ a b, f a b = f b a) :
    ∀ (L : List Nat) (a b : Nat), a ∈ L → b ∈ L → f a b = true → pairs f L = true := by
  intro L
  induction L with
  | nil => intro a b ha; simp at ha
  | cons x t ih =>
    intro a b ha hb h
    rw [pairs]
    simp only [Bool.or_eq_true, List.any_eq_true]
    rcases List.mem_cons.1 ha with e | ha'
    · left; exact ⟨b, hb, by rw [← e]; exact h⟩
    · rcases List.mem_cons.1 hb with e | hb'
      · left; exact ⟨a, ha, by rw [← e, hs]; exact h⟩
      · right; exact ih a b ha' hb' h

theorem go_complete : ∀ (k : Nat) (L miss : List Nat), miss.Pairwise R → (∀ o ∈ miss, o ∉ L) →
    ∀ (c : Nat) (L' : List Nat), RF L c L' → c ≤ k → (∀ o ∈ miss, o ∈ L') → go k L miss = true := by
  intro k
  induction k with
  | zero =>
    intro L miss hp hd c L' hrf hc hin
    cases miss with
    | nil => simp [go]
    | cons o t =>
      exfalso
      have hc0 : c = 0 := by omega
      subst hc0
      cases hrf
      exact hd o (by simp) (hin o (by simp))
  | succ k ih =>
    intro L miss hp hd c L' hrf hc hin
    cases miss with
    | nil => simp [go]
    | cons o t =>
      have hlen := count_len hrf (o :: t) hp hin hd
      cases hrf with
      | refl => exact absurd (hin o (by simp)) (hd o (by simp))
      | step a b ha hb hrest =>
        have hp' := hp.filter (fun p => !(p == (a &&& b)) && !(p == (M ^^^ (a &&& b))))
        have hin' : ∀ q ∈ (o :: t).filter (fun p => !(p == (a &&& b)) && !(p == (M ^^^ (a &&& b)))), q ∈ L' :=
          fun q hq => hin q (List.mem_of_mem_filter hq)
        have hd' : ∀ q ∈ (o :: t).filter (fun p => !(p == (a &&& b)) && !(p == (M ^^^ (a &&& b)))),
            q ∉ (a &&& b) :: (M ^^^ (a &&& b)) :: L := by
          intro q hq
          have h2 := List.mem_filter.1 hq
          have h3 := h2.2
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at h3
          simp only [List.mem_cons, not_or]
          exact ⟨h3.1, h3.2, hd q h2.1⟩
        have hlen' := count_len hrest _ hp' hin' hd'
        have hgo := ih _ _ hp' hd' _ _ hrest (by omega) hin'
        rw [go]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨by omega, ?_⟩
        by_cases hk : (o :: t).length = k + 1
        · rw [if_pos hk]
          obtain ⟨q, hq, hqq⟩ := hit (a &&& b) (o :: t) (by omega)
          exact tgt_complete L (o :: t) a b q ha hb hq hqq (fun a b => go k ((a &&& b) :: (M ^^^ (a &&& b)) :: L)
            ((o :: t).filter fun p => !(p == (a &&& b)) && !(p == (M ^^^ (a &&& b))))) hgo
        · rw [if_neg hk]
          refine pairs_complete _ ?_ L a b ha hb hgo
          intro a b
          rw [Nat.and_comm a b]

def dec (i : Fin 64) : Fin 6 → Bool := fun j => i.val.testBit j.val

def enc (f : (Fin 6 → Bool) → Bool) : Nat := Nat.ofBits fun i : Fin 64 => f (dec i)

theorem tb (f : (Fin 6 → Bool) → Bool) (i : Nat) :
    (enc f).testBit i = if h : i < 64 then f (dec ⟨i, h⟩) else false :=
  Nat.testBit_ofBits _

theorem enc_and (f g : (Fin 6 → Bool) → Bool) : enc (fun x => f x && g x) = enc f &&& enc g := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, tb, tb, tb]
  by_cases h : i < 64 <;> simp [h]

theorem M_eq : M = 2 ^ 64 - 1 := by decide

theorem enc_not (f : (Fin 6 → Bool) → Bool) : enc (fun x => !f x) = M ^^^ enc f := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, tb, tb, M_eq, Nat.testBit_two_pow_sub_one]
  by_cases h : i < 64 <;> simp [h]

theorem enc_false : enc (fun _ => false) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [tb]
  simp

theorem enc_true : enc (fun _ => true) = M := by
  have h := enc_not (fun _ => false)
  rw [enc_false] at h
  simpa using h

theorem enc_or (f g : (Fin 6 → Bool) → Bool) :
    enc (fun x => f x || g x) = M ^^^ ((M ^^^ enc f) &&& (M ^^^ enc g)) := by
  rw [← enc_not f, ← enc_not g, ← enc_and, ← enc_not]
  congr 1
  funext x
  cases f x <;> cases g x <;> rfl

theorem enc_var : ∀ j : Fin 6, enc (fun x => x j) ∈ L0 := by decide +kernel

theorem enc_out : ∀ o : Fin 4, enc (fun x => decide (∃ v ∈ (![{0, 1, 2}, {0, 3, 4}, {1, 3, 5}, {2, 4, 5}] : Fin 4 → Finset (Fin 6)) o, x v = true)) = outs.getD o.val 0 := by
  decide +kernel

def wf (gs : List Gate) (i : ℕ) : (Fin 6 → Bool) → Bool :=
  fun x => (Circuit.wires ⟨gs, 0⟩ (List.ofFn x)).getD i false

theorem wires_snoc (gs : List Gate) (g : Gate) (x : List Bool) :
    Circuit.wires ⟨gs ++ [g], 0⟩ x = Circuit.wires ⟨gs, 0⟩ x ++
      [g.op.eval (g.inputs.map fun i => (Circuit.wires ⟨gs, 0⟩ x).getD i false)] := by
  simp [Circuit.wires, List.foldl_append]

theorem wires_length (gs : List Gate) (x : List Bool) :
    (Circuit.wires ⟨gs, 0⟩ x).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [Circuit.wires]
  | append_singleton gs g ih => rw [wires_snoc]; simp [ih]; omega

theorem wf_snoc (gs : List Gate) (g : Gate) (i : ℕ) :
    wf (gs ++ [g]) i = if i = 6 + gs.length then
      (fun x => g.op.eval (g.inputs.map fun j => wf gs j x)) else wf gs i := by
  funext x
  have hlen : (Circuit.wires ⟨gs, 0⟩ (List.ofFn x)).length = 6 + gs.length := by
    rw [wires_length]; simp
  by_cases h : i = 6 + gs.length
  · rw [if_pos h]
    simp only [wf, wires_snoc]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), h, hlen]
    simp
  · rw [if_neg h]
    simp only [wf, wires_snoc]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
    by_cases h2 : i < 6 + gs.length
    · rw [List.getElem?_append_left (by omega)]
    · rw [List.getElem?_eq_none (by rw [List.length_append, hlen, List.length_singleton]; omega), List.getElem?_eq_none (by rw [hlen]; omega)]

def two (g : Gate) : Bool :=
  match g.op with
  | GateOp.and => g.inputs.length == 2
  | GateOp.or => g.inputs.length == 2
  | _ => false

theorem two_spec (g : Gate) (h : (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length = 2) : two g = true := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨h1, h2⟩ := h
  simp only at h1 h2
  rcases h1 with e | e <;> subst e <;> simp [two, h2]

theorem two_spec2 (g : Gate) (h : two g = true) : (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length = 2 := by
  obtain ⟨op, inputs⟩ := g
  cases op <;> simp_all [two]

theorem add_gate {c : Nat} {L : List Nat} (hrf : RF L0 c L) (hcl : ∀ a ∈ L, M ^^^ a ∈ L) (h0 : 0 ∈ L)
    (a b : Nat) (ha : a ∈ L) (hb : b ∈ L) :
    RF L0 (c + 1) ((a &&& b) :: (M ^^^ (a &&& b)) :: L) ∧
    (∀ z ∈ (a &&& b) :: (M ^^^ (a &&& b)) :: L, M ^^^ z ∈ (a &&& b) :: (M ^^^ (a &&& b)) :: L) ∧
    0 ∈ (a &&& b) :: (M ^^^ (a &&& b)) :: L := by
  refine ⟨RF_snoc hrf a b ha hb, ?_, by simp [h0]⟩
  intro z hz
  simp only [List.mem_cons] at hz
  rcases hz with e | e | e
  · rw [e]; simp
  · rw [e, Nat.xor_xor_cancel_left]; simp
  · have := hcl z e
    simp [this]

theorem inv (gs : List Gate) : (∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2) →
    ∃ (c : Nat) (L : List Nat), RF L0 c L ∧ c ≤ gs.countP two ∧ (∀ a ∈ L, M ^^^ a ∈ L) ∧ 0 ∈ L ∧
      ∀ i, enc (wf gs i) ∈ L := by
  induction gs using List.reverseRecOn with
  | nil =>
    intro _
    refine ⟨0, L0, RF.refl _, by simp, by decide, by decide, ?_⟩
    intro i
    by_cases h : i < 6
    · have e : wf [] i = fun x => x ⟨i, h⟩ := by
        funext x
        simp only [wf, Circuit.wires, List.foldl_nil]
        rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
        simp [h]
      rw [e]
      exact enc_var _
    · have e : wf [] i = fun _ => false := by
        funext x
        simp [wf, Circuit.wires, h]
      rw [e, enc_false]
      decide
  | append_singleton gs g ih =>
    intro hl
    obtain ⟨c, L, hrf, hc, hcl, h0, hw⟩ := ih (fun g' hg' => hl g' (by simp [hg']))
    have hg := hl g (by simp)
    have hM : M ∈ L := by
      have := hcl 0 h0
      simpa using this
    have key : ∃ (c' : Nat) (L' : List Nat), RF L0 c' L' ∧ c' ≤ (gs ++ [g]).countP two ∧
        (∀ a ∈ L', M ^^^ a ∈ L') ∧ 0 ∈ L' ∧ (∀ z ∈ L, z ∈ L') ∧
        enc (fun x => g.op.eval (g.inputs.map fun j => wf gs j x)) ∈ L' := by
      have hsame : ∀ F : (Fin 6 → Bool) → Bool, enc F ∈ L →
          (fun x => g.op.eval (g.inputs.map fun j => wf gs j x)) = F →
          ∃ (c' : Nat) (L' : List Nat), RF L0 c' L' ∧ c' ≤ (gs ++ [g]).countP two ∧
          (∀ a ∈ L', M ^^^ a ∈ L') ∧ 0 ∈ L' ∧ (∀ z ∈ L, z ∈ L') ∧
          enc (fun x => g.op.eval (g.inputs.map fun j => wf gs j x)) ∈ L' := by
        intro F hF e
        refine ⟨c, L, hrf, ?_, hcl, h0, fun z hz => hz, by rw [e]; exact hF⟩
        rw [List.countP_append]
        omega
      have hT : enc (fun _ => true) ∈ L := by rw [enc_true]; exact hM
      have hFa : enc (fun _ => false) ∈ L := by rw [enc_false]; exact h0
      have hN : ∀ j, enc (fun x => !wf gs j x) ∈ L := fun j => by rw [enc_not]; exact hcl _ (hw j)
      obtain ⟨op, inputs⟩ := g
      obtain ⟨hop, hlen⟩ := hg
      simp only at hop hlen
      match inputs, hlen with
      | [], _ =>
        rcases hop with e | e | e
        · subst e; exact hsame _ hT (by funext x; simp [GateOp.eval])
        · subst e; exact hsame _ hFa (by funext x; simp [GateOp.eval])
        · subst e; exact hsame _ hT (by funext x; simp [GateOp.eval])
      | [j], _ =>
        rcases hop with e | e | e
        · subst e; exact hsame _ (hw j) (by funext x; simp [GateOp.eval])
        · subst e; exact hsame _ (hw j) (by funext x; simp [GateOp.eval])
        · subst e; exact hsame _ (hN j) (by funext x; simp [GateOp.eval])
      | [j, k], _ =>
        rcases hop with e | e | e
        · subst e
          obtain ⟨h1, h2, h3⟩ := add_gate hrf hcl h0 _ _ (hw j) (hw k)
          refine ⟨c + 1, _, h1, ?_, h2, h3, fun z hz => by simp [hz], ?_⟩
          · rw [List.countP_append]
            simp [two]
            omega
          · have e : (fun x => GateOp.and.eval ([j, k].map fun j => wf gs j x)) = fun x => wf gs j x && wf gs k x := by
              funext x; simp [GateOp.eval]
            simp only [e, enc_and]
            simp
        · subst e
          obtain ⟨h1, h2, h3⟩ := add_gate hrf hcl h0 _ _ (hcl _ (hw j)) (hcl _ (hw k))
          refine ⟨c + 1, _, h1, ?_, h2, h3, fun z hz => by simp [hz], ?_⟩
          · rw [List.countP_append]
            simp [two]
            omega
          · have e : (fun x => GateOp.or.eval ([j, k].map fun j => wf gs j x)) = fun x => wf gs j x || wf gs k x := by
              funext x; simp [GateOp.eval]
            simp only [e, enc_or]
            simp
        · subst e; exact hsame _ (hN j) (by funext x; simp [GateOp.eval])
      | _ :: _ :: _ :: _, hlen => simp at hlen
    obtain ⟨c', L', h1, h2, h3, h4, h5, h6⟩ := key
    refine ⟨c', L', h1, h2, h3, h4, ?_⟩
    intro i
    rw [wf_snoc]
    by_cases h : i = 6 + gs.length
    · rw [if_pos h]; exact h6
    · rw [if_neg h]; exact h5 _ (hw i)

theorem sum_count (l : List Gate) : (l.map fun a => if two a = true then 1 else 0).sum = l.countP two := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    by_cases h : two a = true
    · simp [List.countP_cons, h, ih]; omega
    · simp [List.countP_cons, h, ih]

theorem count_le (gates : List Gate) (I : Finset (Fin gates.length))
    (hI : ∀ q : Fin gates.length, two (gates.get q) = true → q ∈ I) : gates.countP two ≤ I.card := by
  have h1 : (Finset.univ.filter fun q : Fin gates.length => two (gates.get q) = true).card ≤ I.card :=
    Finset.card_le_card (by intro q hq; exact hI q (by simpa using hq))
  have h2 : (Finset.univ.filter fun q : Fin gates.length => two (gates.get q) = true).card = gates.countP two := by
    rw [Finset.card_filter, ← List.sum_ofFn, ← sum_count]
    congr 1
    conv_rhs => rw [← List.ofFn_get gates]
    rw [List.map_ofFn]
    rfl
  omega

end PEqualNP.Outside.L_meta_1050_aux

open PEqualNP.Outside.L_meta_1050_aux in
theorem PEqualNP.Outside.L_meta_1050 : ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (out : Fin 4 → ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ (o : Fin 4) (x : Fin 6 → Bool), PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, out o⟩ (List.ofFn x) = decide (∃ v ∈ (![{0, 1, 2}, {0, 3, 4}, {1, 3, 5}, {2, 4, 5}] : Fin 4 → Finset (Fin 6)) o, x v = true)) → ∀ I : Finset (Fin gates.length), (∀ q : Fin gates.length, ((gates.get q).op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ (gates.get q).op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ (gates.get q).inputs.length = 2 → q ∈ I) → 7 ≤ I.card := by
  intro gates out hl hev I hI
  obtain ⟨c, L, hrf, hc, hcl, h0, hw⟩ := inv gates hl
  have hcnt := count_le gates I (fun q hq => hI q (two_spec2 _ hq))
  have e : ∀ o : Fin 4, outs.getD o.val 0 ∈ L := by
    intro o
    have h1 := hw (out o)
    have h2 : wf gates (out o) = fun x => decide (∃ v ∈ (![{0, 1, 2}, {0, 3, 4}, {1, 3, 5}, {2, 4, 5}] : Fin 4 → Finset (Fin 6)) o, x v = true) :=
      funext (hev o)
    rw [h2, enc_out o] at h1
    exact h1
  have houts : ∀ p ∈ outs, p ∈ L := by
    intro p hp
    simp only [outs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact e 0
    · exact e 1
    · exact e 2
    · exact e 3
  by_contra hlt
  have hgo := go_complete 6 L0 outs (by decide) (by decide) c L hrf (by omega) houts
  rw [go_false] at hgo
  cases hgo
