import RookBridge

/-!
An explicit list of possible first components for a fixed large second
component q of a normalized direction. There is no claim that the list
is duplicate free. An upper bound on its length is sufficient.
-/

namespace RookSwap.Caps

open RookSwap

variable {n q : Nat}

theorem gap_lt (i j : Fin n) : gap i.val j.val < n := by
  have a := i.isLt
  have b := j.isLt
  unfold gap
  omega

/-- A multiple of q cannot fit. -/
private theorem exact_gap {x y a : Nat} (pos : 0 < x)
    (hx : x < 2*q) (hy : y < 2*q) (hd : normalize x y = (a,q)) :
    x = q ∨ y = q := by
  have he : max x y / Nat.gcd x y = q := congrArg Prod.snd hd
  have hg : Nat.gcd x y = 1 := by
    have hpos := Nat.gcd_pos_of_pos_left y pos
    by_cases h : Nat.gcd x y = 1
    · exact h
    have ge := Nat.mul_le_mul_left q (show 2 ≤ Nat.gcd x y by omega)
    have low := Nat.div_mul_le_self (max x y) (Nat.gcd x y)
    rw [he] at low
    omega
  rw [hg, Nat.div_one] at he
  omega

private def label (π : Fin n → Fin n) (q x : Nat) : Nat :=
  if h : x+q < n then
    (dir π ⟨x, by omega⟩ ⟨x+q,h⟩).1
  else 0

private theorem label_at (π : Fin n → Fin n) (i j : Fin n)
    (h : j.val = i.val+q) : label π q i.val = (dir π i j).1 := by
  have lt : i.val+q < n := by rw [← h]; exact j.isLt
  unfold label
  rw [dif_pos lt]
  have ej : (⟨i.val+q,lt⟩ : Fin n) = j := Fin.ext h.symm
  rw [ej]

/-- Any pair with horizontal gap q can be taken in left-to-right order. -/
private theorem ordered {π : Fin n → Fin n} {a : Nat} (i j : Fin n)
    (hd : dir π i j = (a,q)) (hg : gap i.val j.val = q) :
    ∃ x y : Fin n, y.val = x.val+q ∧ dir π x y = (a,q) := by
  unfold gap at hg
  by_cases h : i.val ≤ j.val
  · exact ⟨i, j, by omega, hd⟩
  · exact ⟨j, i, by omega, (dir_comm π j i).trans hd⟩

/-- In a half-turn board we may further restrict the left endpoint. -/
private theorem half_column {π : Fin n → Fin n} {a : Nat}
    (symm : ∀ i, π (turn i) = turn (π i))
    (i j : Fin n) (hd : dir π i j = (a,q)) (hg : gap i.val j.val = q) :
    a ∈ (List.range ((n-q+1)/2)).map (label π q) := by
  obtain ⟨x,y,xy,eq⟩ := ordered i j hd hg
  apply List.mem_map.mpr
  by_cases le : x.val < (n-q+1)/2
  · exact ⟨x.val, List.mem_range.mpr le,
      (label_at π x y xy).trans (congrArg Prod.fst eq)⟩
  · have h := y.isLt
    have lt : (turn y).val < (n-q+1)/2 := by simp only [turn]; omega
    have e : (turn x).val = (turn y).val+q := by simp only [turn]; omega
    have hs : dir π (turn y) (turn x) = dir π y x := by
      unfold dir
      rw [symm y, symm x, gap_turn, gap_turn]
    have image := hs.trans ((dir_comm π y x).trans eq)
    exact ⟨(turn y).val, List.mem_range.mpr lt,
      (label_at π (turn y) (turn x) e).trans (congrArg Prod.fst image)⟩

theorem inverse_of_legal {π : Fin n → Fin n} (legal : isPerm π) :
    ∃ σ : Fin n → Fin n, (∀ i, σ (π i) = i) ∧ (∀ i, π (σ i) = i) := by
  have surj (y : Fin n) : ∃ x, π x = y := by
    have hp := Bridge.valid_rows legal
    unfold RookSmall.Board at hp
    have h := hp.mem_iff.mpr (List.mem_range.mpr y.isLt)
    unfold Bridge.rows at h
    obtain ⟨x, _, e⟩ := List.mem_map.mp h
    exact ⟨x, Fin.ext e⟩
  let σ (y : Fin n) := Classical.choose (surj y)
  have hσ : ∀ i, π (σ i) = i := fun i => Classical.choose_spec (surj i)
  exact ⟨σ, fun i => legal _ _ (hσ (π i)), hσ⟩

theorem half_labels {π : Fin n → Fin n} (legal : isPerm π)
    (symm : ∀ i, π (turn i) = turn (π i)) (hq : n ≤ 2*q) :
    ∃ ds : List Nat, ds.length ≤ n-q+(n-q)%2 ∧ ∀ a, present π (a,q) → a ∈ ds := by
  obtain ⟨σ, left, right⟩ := inverse_of_legal legal
  have symm' : ∀ i, σ (turn i) = turn (σ i) := by
    intro i
    apply legal
    rw [right, symm, right]
  let xs := List.range ((n-q+1)/2)
  refine ⟨xs.map (label π q) ++ xs.map (label σ q), ?_, ?_⟩
  · simp only [xs, List.length_append, List.length_map, List.length_range]
    omega
  · rintro a ⟨i,j,ne,hd⟩
    have xlt := Nat.lt_of_lt_of_le (gap_lt i j) hq
    have ylt := Nat.lt_of_lt_of_le (gap_lt (π i) (π j)) hq
    apply List.mem_append.mpr
    rcases exact_gap (gap_pos ne) xlt ylt hd with gx | gy
    · exact Or.inl (half_column symm i j hd gx)
    · have ht : dir σ (π i) (π j) = dir π i j := by
        unfold dir
        rw [left i, left j, normalize_comm]
      exact Or.inr (half_column symm' (π i) (π j) (ht.trans hd) gy)

private theorem diag_ordered {π : Fin n → Fin n} {a : Nat}
    (hinv : ∀ i, π (π i) = i) (i j : Fin n) (ne : i ≠ j)
    (hd : dir π i j = (a,q)) (xlt : gap i.val j.val < 2*q)
    (ylt : gap (π i).val (π j).val < 2*q) :
    ∃ x y : Fin n, y.val = x.val+q ∧ dir π x y = (a,q) := by
  rcases exact_gap (gap_pos ne) xlt ylt hd with gx | gy
  · exact ordered i j hd gx
  · have ht : dir π (π i) (π j) = dir π i j := by
      unfold dir
      rw [hinv i, hinv j, normalize_comm]
    exact ordered (π i) (π j) (ht.trans hd) gy

theorem diag_labels {π : Fin n → Fin n} (hinv : ∀ i, π (π i) = i)
    (hq : n ≤ 2*q) :
    ∃ ds : List Nat, ds.length ≤ n-q ∧ ∀ a, present π (a,q) → a ∈ ds := by
  refine ⟨(List.range (n-q)).map (label π q), by simp, ?_⟩
  rintro a ⟨i,j,ne,hd⟩
  obtain ⟨x,y,xy,eq⟩ := diag_ordered hinv i j ne hd
    (Nat.lt_of_lt_of_le (gap_lt i j) hq)
    (Nat.lt_of_lt_of_le (gap_lt (π i) (π j)) hq)
  have h := y.isLt
  exact List.mem_map.mpr ⟨x.val, List.mem_range.mpr (by omega),
    (label_at π x y xy).trans (congrArg Prod.fst eq)⟩

private theorem off_axis {π : Fin n → Fin n} {a : Nat}
    {i j : Fin n} (ne : i ≠ j) (hq : 1 < q) (hd : dir π i j = (a,q)) :
    π i ≠ i ∨ π j ≠ j := by
  by_cases h : π i = i
  · by_cases h' : π j = j
    · unfold dir at hd
      rw [h, h', normalize_diag (gap_pos ne)] at hd
      have eq : 1 = q := congrArg Prod.snd hd
      omega
    · exact Or.inr h'
  · exact Or.inl h

/-- Diagonal symmetry when every off-axis index lies in [lo,n-1-lo].
The possible first endpoints lie in two short intervals. -/
theorem support_labels {π : Fin n → Fin n} (hinv : ∀ i, π (π i) = i)
    {lo B : Nat} (he : B = n-1-lo)
    (support : ∀ i, π i ≠ i → lo ≤ i.val ∧ i.val ≤ B)
    (hq : 1 < q) (hB : B < 2*q) :
    ∃ ds : List Nat, ds.length ≤ 2*(B-q+1) ∧ ∀ a, present π (a,q) → a ∈ ds := by
  let xs := List.range (B-q+1)
  refine ⟨xs.map (label π q) ++ xs.map (fun x => label π q (lo+x)), ?_, ?_⟩
  · simp only [xs, List.length_append, List.length_map, List.length_range]
    omega
  · rintro a ⟨i,j,ne,hd⟩
    have bound (x y : Fin n) (off : π x ≠ x ∨ π y ≠ y) : gap x.val y.val < 2*q := by
      have hx := x.isLt
      have hy := y.isLt
      unfold gap
      rcases off with h | h
      · have := support x h
        omega
      · have := support y h
        omega
    have moved (x : Fin n) (h : π x ≠ x) : π (π x) ≠ π x := by
      rw [hinv x]
      exact Ne.symm h
    have off := off_axis ne hq hd
    have off' : π (π i) ≠ π i ∨ π (π j) ≠ π j := by
      rcases off with h | h
      · exact Or.inl (moved i h)
      · exact Or.inr (moved j h)
    obtain ⟨x,y,xy,eq⟩ := diag_ordered hinv i j ne hd (bound i j off)
      (bound (π i) (π j) off')
    have key := (label_at π x y xy).trans (congrArg Prod.fst eq)
    have ne' : x ≠ y := by intro e; rw [e] at xy; omega
    apply List.mem_append.mpr
    have hy := y.isLt
    rcases off_axis ne' hq eq with h | h
    · have := support x h
      refine Or.inr (List.mem_map.mpr ⟨x.val-lo, List.mem_range.mpr (by omega), ?_⟩)
      change label π q (lo+(x.val-lo)) = a
      rw [show lo+(x.val-lo) = x.val by omega]
      exact key
    · have := support y h
      exact Or.inl (List.mem_map.mpr ⟨x.val, List.mem_range.mpr (by omega), key⟩)

end RookSwap.Caps
