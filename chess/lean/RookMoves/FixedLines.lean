import FixedBound

/-!
# Exact rook counts from the two ends of each line

Once every row and column contains a rook, only the outer gaps matter.
Between the first and last rook each empty square admits two moves.
-/

namespace RookMoves.Fixed

def board (n : Nat) (b : Grid) : Board n := fun i j => b i.val j.val

/-- The nearest rooks lie a and b steps from the left and right ends. -/
structure Ends (n : Nat) (l : Line) (a b : Nat) : Prop where
  left_lt : a < n
  right_lt : b < n
  first : l a = true
  last : l (n-1-b) = true
  between : ∀ j, j < n → l j = true → a ≤ j ∧ j ≤ n-1-b

theorem total_split (n m : Nat) (f : Nat → Nat) :
    total (n+m) f = total n f + total m (fun i => f (n+i)) := by
  induction m with
  | zero => simp [total]
  | succ m ih => rw [Nat.add_succ, total, ih, total, Nat.add_assoc]

theorem total_band {n : Nat} (s len x y : Nat) (hs : s+len ≤ n) :
    total n (fun i => if s ≤ i ∧ i < s+len then x else y) = len*x + (n-len)*y := by
  obtain ⟨r, hr⟩ := Nat.le.dest hs
  rw [← hr, total_split, total_split]
  have a (i : Nat) (hi : i < s) : (if s ≤ i ∧ i < s+len then x else y) = y :=
    if_neg (by omega)
  have b (i : Nat) (hi : i < len) : (if s ≤ s+i ∧ s+i < s+len then x else y) = x :=
    if_pos (by omega)
  have c (i : Nat) (_ : i < r) :
      (if s ≤ s+len+i ∧ s+len+i < s+len then x else y) = y := if_neg (by omega)
  rw [total_congr a, total_congr b, total_congr c, total_const, total_const, total_const,
    show s+len+r-len = s+r by omega, Nat.add_mul]
  omega

private theorem band_size {n : Nat} (s len : Nat) (hs : s+len ≤ n) :
    total n (fun i => if s ≤ i ∧ i < s+len then 1 else 0) = len := by
  simpa using total_band s len 1 0 hs

/-- Counting the occupied interval after cutting out a possibly empty block. -/
theorem pop_cut {n : Nat} {l : Line} (lo hi s len : Nat) (hh : hi < n)
    (hl : lo ≤ s) (hr : s + len ≤ hi + 1)
    (h : ∀ j, j < n → (l j = true ↔ lo ≤ j ∧ j ≤ hi ∧ ¬(s ≤ j ∧ j < s + len))) :
    pop n l = hi + 1 - lo - len := by
  have e : pop n l + len = hi + 1 - lo := by
    have a := band_size (n := n) lo (hi + 1 - lo) (by omega)
    rw [← a, ← band_size (n := n) s len (by omega), pop, ← total_add]
    apply total_congr
    intro j hj
    simp only [bit, h j hj]
    grind
  omega

theorem pop_interval {n : Nat} {l : Line} (lo hi : Nat) (hh : hi < n) (hl : lo ≤ hi)
    (h : ∀ j, j < n → (l j = true ↔ lo ≤ j ∧ j ≤ hi)) : pop n l = hi + 1 - lo := by
  apply pop_cut lo hi lo 0 hh (by omega) (by omega)
  intro j hj
  rw [h j hj]
  omega

theorem pop_one {n : Nat} {l : Line} (a : Nat) (ha : a < n)
    (h : ∀ j, j < n → (l j = true ↔ j = a)) : pop n l = 1 := by
  rw [pop_interval a a ha (by omega) (fun j hj => by rw [h j hj]; omega)]
  omega

theorem pop_two {n : Nat} {l : Line} (a b : Nat) (ha : a < n) (hb : b < n) (hab : a ≠ b)
    (h : ∀ j, j < n → (l j = true ↔ j = a ∨ j = b)) : pop n l = 2 := by
  have e := pop_cut (n := n) (l := l) (min a b) (max a b) (min a b+1)
    (max a b-(min a b+1)) (by omega) (by omega) (by omega)
    (fun j hj => by rw [h j hj]; omega)
  omega

theorem ends_one {n : Nat} {l : Line} (a : Nat) (ha : a < n)
    (h : ∀ j, j < n → (l j = true ↔ j = a)) : Ends n l a (n-1-a) := by
  refine ⟨ha, by omega, (h a ha).2 rfl, (h _ (by omega)).2 (by omega), ?_⟩
  intro j hj hj'
  have := (h j hj).1 hj'
  omega

theorem ends_two {n : Nat} {l : Line} (a b : Nat) (ha : a < n) (hb : b < n) (hab : a < b)
    (h : ∀ j, j < n → (l j = true ↔ j = a ∨ j = b)) : Ends n l a (n-1-b) := by
  refine ⟨ha, by omega, (h a ha).2 (.inl rfl), (h _ (by omega)).2 (.inr (by omega)), ?_⟩
  intro j hj hj'
  have := (h j hj).1 hj'
  omega

theorem count_board (n : Nat) (b : Grid) : count (board n b) = total n (fun i => pop n (b i)) := by
  apply total_congr
  intro i hi
  apply total_congr
  intro j hj
  simp [expand, board, hi, hj]

theorem score_board {n : Nat} (b : Grid) (hn : 2 ≤ n) :
    score (board n b) = moves (n-2) b := by
  have a : ∀ i j, i ≤ n-2+1 → j ≤ n-2+1 → expand (board n b) i j = b i j := by
    intro i j hi hj
    simp [expand, board, show i < n by omega, show j < n by omega]
  have c : ∀ i j, i ≤ n-2+1 → j ≤ n-2+1 → tr (expand (board n b)) i j = tr b i j :=
    fun i j hi hj => a j i hj hi
  rw [score, moves, moves, horizontal_congr a, horizontal_congr c]

/-- The increasing direction loses one arrival at every square before the first rook. -/
private theorem from_left {n a : Nat} {l : Line} (ha : a < n) (first : l a = true)
    (lower : ∀ i, i < n → l i = true → a ≤ i) :
    total n (reach l) + pop n l + a = n := by
  have seen_at (j : Nat) (hj : j < n) : seen l j = true ↔ a < j := by
    induction j with
    | zero => simp [seen]
    | succ j ih =>
      rw [seen, Bool.or_eq_true_iff, ih (by omega)]
      by_cases e : j = a
      · simp [e, first]
      have := lower j (by omega)
      grind
  have eq : total n (reach l) + pop n l =
      total n (fun i => if 0 ≤ i ∧ i < 0+a then 0 else 1) := by
    rw [pop, ← total_add]
    apply total_congr
    intro i hi
    have := lower i hi
    have := seen_at i hi
    simp only [reach, incoming, bit]
    grind
  rw [eq, total_band 0 a 0 1 (by omega), Nat.mul_zero, Nat.zero_add, Nat.mul_one]
  omega

theorem line_of_ends {N a b : Nat} {l : Line} (h : Ends (N+2) l a b) :
    lineMoves N l + 2*pop (N+2) l + (a+b) = 2*(N+2) := by
  have x := from_left h.left_lt h.first (fun j hj hj' => (h.between j hj hj').1)
  have y := from_left (l := rev N l) h.right_lt h.last (by
    intro j hj hj'
    have hb := h.right_lt
    have k := (h.between (N+1-j) (by omega) hj').2
    omega)
  have p : pop (N+2) (rev N l) = pop (N+2) l :=
    total_flip (N+2) (fun j => bit (l j))
  rw [p] at y
  rw [lineMoves, along_as_total, along_as_total]
  omega

private theorem axis_of_ends {N : Nat} {b : Grid} (left right : Nat → Nat)
    (rows : ∀ i, i < N+2 → Ends (N+2) (b i) (left i) (right i)) :
    horizontal N b + 2 * total (N+2) (fun i => pop (N+2) (b i)) +
      total (N+2) (fun i => left i + right i) = 2*(N+2)^2 := by
  have sum := total_congr (n := N+2) (fun i hi => line_of_ends (rows i hi))
  have ht : total (N+2) (fun i => lineMoves N (b i)) = horizontal N b := by
    rw [total, total_head, horizontal, mid]
    omega
  rw [total_add, total_add, ht, total_mul, total_const, Nat.mul_left_comm, ← Nat.pow_two] at sum
  exact sum

theorem score_of_ends {n k H V : Nat} {b : Grid} (hn : 2 ≤ n)
    (hk : total n (fun i => pop n (b i)) = k) (left right top bottom : Nat → Nat)
    (rows : ∀ i, i < n → Ends n (b i) (left i) (right i))
    (cols : ∀ i, i < n → Ends n (tr b i) (top i) (bottom i))
    (hH : total n (fun i => left i + right i) = H)
    (hV : total n (fun i => top i + bottom i) = V) :
    count (board n b) = k ∧ score (board n b) + 4*k + H + V = 4*n^2 := by
  refine ⟨(count_board n b).trans hk, ?_⟩
  obtain ⟨N, rfl⟩ : ∃ N, n = N+2 := ⟨n-2, by omega⟩
  have a := axis_of_ends left right rows
  have c := axis_of_ends top bottom cols
  rw [hk, hH] at a
  rw [transpose_total, hk, hV] at c
  rw [score_board b hn, show N+2-2=N by omega, moves]
  omega

#print axioms total_band
#print axioms pop_cut
#print axioms line_of_ends
#print axioms score_of_ends

end RookMoves.Fixed
