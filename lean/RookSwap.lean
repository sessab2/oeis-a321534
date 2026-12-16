import RookDefs

/-!
The local swap argument for A321534.  Each theorem is uniform in board size.
In particular, "lost" means absent on the *whole* new board, even when a
direction is realized by multiple old pairs.  These lemmas do not themselves
show that a profitable swap exists.
-/

namespace RookSwap

variable {n : Nat}

theorem gap_comm (x y : Nat) : gap x y = gap y x := Nat.add_comm _ _

theorem gap_pos {i j : Fin n} (h : i ≠ j) : 0 < gap i.val j.val := by
  have hne : i.val ≠ j.val := fun e => h (Fin.ext e)
  unfold gap
  omega

theorem normalize_comm (a b : Nat) : normalize a b = normalize b a := by
  unfold normalize
  rw [Nat.min_comm a b, Nat.max_comm a b, Nat.gcd_comm a b]

theorem normalize_diag {a : Nat} (h : 0 < a) : normalize a a = (1,1) := by
  simp [normalize, Nat.gcd_self, Nat.div_self h]

theorem dir_comm (π : Fin n → Fin n) (i j : Fin n) :
    dir π i j = dir π j i := by
  unfold dir
  rw [gap_comm i.val j.val, gap_comm (π i).val (π j).val]

private theorem swap_index_twice (u v i : Fin n) :
    swap id u v (swap id u v i) = i := by
  by_cases a : i = u
  · subst i
    by_cases h : v = u
    · subst v
      simp [swap]
    · simp [swap, h]
  · by_cases b : i = v
    · subst i
      simp [swap, a]
    · simp [swap, a, b]

private theorem swap_index (π : Fin n → Fin n) (u v i : Fin n) :
    swap π u v i = π (swap id u v i) := by
  by_cases a : i = u
  · simp only [swap, if_pos a, id_eq]
  · simp only [swap, if_neg a]
    by_cases b : i = v
    · simp only [if_pos b, id_eq]
    · simp only [if_neg b, id_eq]

theorem swap_isPerm {π : Fin n → Fin n} (hπ : isPerm π) (u v : Fin n) :
    isPerm (swap π u v) := by
  intro i j h
  rw [swap_index π u v i, swap_index π u v j] at h
  have he := congrArg (swap id u v) (hπ _ _ h)
  rw [swap_index_twice, swap_index_twice] at he
  exact he

theorem dir_off (π : Fin n → Fin n) (u v i j : Fin n)
    (ai : i ≠ u) (bi : i ≠ v) (aj : j ≠ u) (bj : j ≠ v) :
    dir (swap π u v) i j = dir π i j := by
  simp [dir, swap, ai, bi, aj, bj]

theorem dir_swapped (π : Fin n → Fin n) (u v : Fin n) :
    dir (swap π u v) u v = dir π u v := by
  by_cases h : v = u
  · subst v
    simp [dir, swap]
  · simp only [dir, swap, if_true, if_neg h]
    rw [gap_comm (π v).val (π u).val]

/-- A direction lost on swapping indices u and v in distinct two-element
orbits must come from a partner pair, or from the one cross-direction. -/
theorem lost_in_three (π g : Fin n → Fin n) (u v : Fin n)
    (hinv : ∀ i, g (g i) = i)
    (hsym : ∀ i j, dir π (g i) (g j) = dir π i j)
    (hu : g u ≠ u) (hv : g v ≠ v) (huv : g u ≠ v)
    (d : Nat × Nat) (old : present π d) (lost : ¬ present (swap π u v) d) :
    d = dir π u (g u) ∨ d = dir π v (g v) ∨ d = dir π u (g v) := by
  have hvu : g v ≠ u := fun e => huv ((congrArg g e).symm.trans (hinv v))
  have cross : dir π v (g u) = dir π u (g v) := by
    calc
      dir π v (g u) = dir π (g v) (g (g u)) := (hsym v (g u)).symm
      _ = dir π (g v) u := by rw [hinv u]
      _ = dir π u (g v) := dir_comm π _ _
  -- Every witness for a lost direction must meet a moved column.
  have meets : ∀ i j, i ≠ j → dir π i j = d →
      i = u ∨ i = v ∨ j = u ∨ j = v := by
    intro i j ne hd
    by_cases a : i = u
    · exact Or.inl a
    by_cases b : i = v
    · exact Or.inr (Or.inl b)
    by_cases c : j = u
    · exact Or.inr (Or.inr (Or.inl c))
    by_cases e : j = v
    · exact Or.inr (Or.inr (Or.inr e))
    exact False.elim (lost ⟨i, j, ne, (dir_off π u v i j a b c e).trans hd⟩)
  -- If i is a moved column then its image is not. Thus the image of j
  -- must be moved, so j is one of the two partners.
  have first : ∀ i j, i ≠ j → dir π i j = d → (i = u ∨ i = v) →
      d = dir π u (g u) ∨ d = dir π v (g v) ∨ d = dir π u (g v) := by
    intro i j ne hd hi
    have notMoved : g i ≠ u ∧ g i ≠ v := by
      rcases hi with e | e
      · rw [e]
        exact ⟨hu, huv⟩
      · rw [e]
        exact ⟨hvu, hv⟩
    have gne : g i ≠ g j := by
      intro h
      have h' := congrArg g h
      rw [hinv i, hinv j] at h'
      exact ne h'
    have hj : j = g u ∨ j = g v := by
      rcases meets (g i) (g j) gne ((hsym i j).trans hd) with h | h | h | h
      · exact False.elim (notMoved.1 h)
      · exact False.elim (notMoved.2 h)
      · exact Or.inl ((hinv j).symm.trans (congrArg g h))
      · exact Or.inr ((hinv j).symm.trans (congrArg g h))
    rcases hi with a | a <;> rcases hj with b | b
    · rw [a, b] at hd
      exact Or.inl hd.symm
    · rw [a, b] at hd
      exact Or.inr (Or.inr hd.symm)
    · rw [a, b] at hd
      exact Or.inr (Or.inr (hd.symm.trans cross))
    · rw [a, b] at hd
      exact Or.inr (Or.inl hd.symm)
  obtain ⟨i, j, ne, hd⟩ := old
  rcases meets i j ne hd with a | a | a | a
  · exact first i j ne hd (Or.inl a)
  · exact first i j ne hd (Or.inr a)
  · exact first j i (Ne.symm ne) ((dir_comm π j i).trans hd) (Or.inl a)
  · exact first j i (Ne.symm ne) ((dir_comm π j i).trans hd) (Or.inr a)

/- The half-turn acts on column indices by reversal. -/

def turn (i : Fin n) : Fin n :=
  ⟨n - 1 - i.val, by have := i.isLt; omega⟩

theorem turn_twice (i : Fin n) : turn (turn i) = i := by
  apply Fin.ext
  have := i.isLt
  simp only [turn]
  omega

theorem gap_turn (i j : Fin n) :
    gap (turn i).val (turn j).val = gap i.val j.val := by
  have hi := i.isLt
  have hj := j.isLt
  simp only [gap, turn]
  omega

theorem lost_halfTurn (π : Fin n → Fin n) (u v : Fin n)
    (symm : ∀ i, π (turn i) = turn (π i))
    (hu : turn u ≠ u) (hv : turn v ≠ v) (huv : turn u ≠ v)
    (d : Nat × Nat) (old : present π d) (lost : ¬ present (swap π u v) d) :
    d = dir π u (turn u) ∨ d = dir π v (turn v) ∨ d = dir π u (turn v) := by
  have hdir : ∀ i j, dir π (turn i) (turn j) = dir π i j := by
    intro i j
    unfold dir
    rw [symm i, symm j, gap_turn, gap_turn]
  exact lost_in_three π turn u v turn_twice hdir hu hv huv d old lost

/- To find two untouched columns, first find one outside any five. -/

private def openSlot (a x : Nat) := if x < a then x else x+1
private def closeSlot (a y : Nat) := if y < a then y else y-1

private theorem close_open (a x : Nat) : closeSlot a (openSlot a x) = x := by
  by_cases h : x < a
  · simp [openSlot, closeSlot, h]
  · have h' : ¬ x+1 < a := by omega
    simp [openSlot, closeSlot, h, h']

private theorem fresh_nat (k : Nat) :
    ∀ l : List Nat, l.length = k → ∃ x, x ≤ k ∧ ∀ y ∈ l, x ≠ y := by
  induction k with
  | zero =>
    intro l h
    cases l with
    | nil => exact ⟨0, Nat.le_refl 0, by simp⟩
    | cons => simp at h
  | succ k ih =>
    intro l h
    cases l with
    | nil => simp at h
    | cons a l =>
      obtain ⟨x, hx, ha⟩ := ih (l.map (closeSlot a)) (by simpa using h)
      refine ⟨openSlot a x, ?_, ?_⟩
      · unfold openSlot
        split <;> omega
      · intro y hy
        rcases List.mem_cons.mp hy with e | e
        · unfold openSlot
          split <;> omega
        · intro eq
          have mem : closeSlot a y ∈ l.map (closeSlot a) :=
            List.mem_map.mpr ⟨y, e, rfl⟩
          apply ha _ mem
          rw [← eq, close_open]

private theorem fresh5 (hn : 6 ≤ n) (a b c d e : Fin n) :
    ∃ t : Fin n, t ≠ a ∧ t ≠ b ∧ t ≠ c ∧ t ≠ d ∧ t ≠ e := by
  obtain ⟨m, hm, hf⟩ := fresh_nat 5 [a.val,b.val,c.val,d.val,e.val] rfl
  let t : Fin n := ⟨m, by omega⟩
  refine ⟨t, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun h => hf a.val (by simp) (congrArg Fin.val h)
  · exact fun h => hf b.val (by simp) (congrArg Fin.val h)
  · exact fun h => hf c.val (by simp) (congrArg Fin.val h)
  · exact fun h => hf d.val (by simp) (congrArg Fin.val h)
  · exact fun h => hf e.val (by simp) (congrArg Fin.val h)

theorem dir_partner (π : Fin n → Fin n) (hinv : ∀ i, π (π i) = i)
    (i : Fin n) (hi : π i ≠ i) : dir π i (π i) = (1,1) := by
  unfold dir
  rw [hinv i, gap_comm (π i).val i.val]
  exact normalize_diag (gap_pos (Ne.symm hi))

theorem diagonal_survives (hn : 6 ≤ n) (π : Fin n → Fin n)
    (hinv : ∀ i, π (π i) = i) (u v : Fin n) :
    present (swap π u v) (1,1) := by
  have partner : ∀ t, t ≠ u → t ≠ v → t ≠ π u → t ≠ π v → π t ≠ t →
      present (swap π u v) (1,1) := by
    intro t htu htv htpu htpv ht
    have hpu : π t ≠ u := fun e => htpu ((hinv t).symm.trans (congrArg π e))
    have hpv : π t ≠ v := fun e => htpv ((hinv t).symm.trans (congrArg π e))
    exact ⟨t, π t, Ne.symm ht, (dir_off π u v t (π t) htu htv hpu hpv).trans
      (dir_partner π hinv t ht)⟩
  obtain ⟨a, au, av, apu, apv, _⟩ := fresh5 hn u v (π u) (π v) u
  obtain ⟨b, bu, bv, bpu, bpv, ba⟩ := fresh5 hn u v (π u) (π v) a
  by_cases af : π a = a
  · by_cases bf : π b = b
    · refine ⟨b, a, ba, ?_⟩
      rw [dir_off π u v b a bu bv au av]
      unfold dir
      rw [bf, af]
      exact normalize_diag (gap_pos ba)
    · exact partner b bu bv bpu bpv bf
  · exact partner a au av apu apv af

/-- For diagonal symmetry there is only one possible lost direction. -/
theorem lost_diagonal (hn : 6 ≤ n) (π : Fin n → Fin n) (u v : Fin n)
    (hinv : ∀ i, π (π i) = i)
    (hu : π u ≠ u) (hv : π v ≠ v) (huv : π u ≠ v)
    (d : Nat × Nat) (old : present π d) (lost : ¬ present (swap π u v) d) :
    d = dir π u (π v) := by
  have hdir : ∀ i j, dir π (π i) (π j) = dir π i j := by
    intro i j
    unfold dir
    rw [hinv i, hinv j, normalize_comm]
  have nd : d ≠ (1,1) := by
    intro e
    apply lost
    rw [e]
    exact diagonal_survives hn π hinv u v
  rcases lost_in_three π π u v hinv hdir hu hv huv d old lost with h | h | h
  · exact False.elim (nd (h.trans (dir_partner π hinv u hu)))
  · exact False.elim (nd (h.trans (dir_partner π hinv v hv)))
  · exact h

end RookSwap
