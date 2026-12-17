import FixedLines

/-!
# OEIS A278215 · Sparse and dense boards

Up to n rooks on one diagonal each retain all 2(n−1) moves.
With a full border, each vacant square admits all four incoming moves.
-/
namespace RookMoves.Fixed

variable {n k : Nat}

private theorem line_le (N : Nat) (l : Line) :
    lineMoves N l ≤ (N+1) * pop (N+2) l := by
  have h := by_piece N l
  rw [show N+2+1 = N+1+2 by omega, Nat.add_mul] at h
  omega

private theorem row_total (N : Nat) (g : Grid) :
    horizontal N g = total (N+2) (fun i => lineMoves N (g i)) := by
  rw [total, total_head, horizontal, mid]
  omega

private theorem sparse_le (hn : 2 ≤ n) (b : Board n)
    (hc : count b = k) : score b ≤ 2*k*(n-1) := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N+2 := ⟨n-2, by omega⟩
  have axis (g : Grid) : horizontal N g ≤
      (N+1)*total (N+2) (fun i => pop (N+2) (g i)) := by
    rw [row_total, ← total_mul]
    exact total_le (fun i _ => line_le N (g i))
  have r := axis (expand b)
  have c := axis (tr (expand b))
  rw [transpose_total] at c
  change total (N+2) (fun i => pop (N+2) (expand b i)) = k at hc
  rw [hc] at r c
  change horizontal N (expand b) + horizontal N (tr (expand b)) ≤ 2*k*(N+1)
  rw [Nat.mul_assoc 2, Nat.mul_comm k]
  omega

private def diagonal (k : Nat) : Grid := fun i j => decide (i = j ∧ i < k)

private theorem diag_symm (k : Nat) : tr (diagonal k) = diagonal k := by
  funext i j
  simp only [tr, diagonal, decide_eq_decide]
  omega

private theorem diagonal_pop (k n i : Nat) (hi : i < n) :
    pop n (diagonal k i) = if i < k then 1 else 0 := by
  split
  · apply pop_one i hi
    intro j _
    simp [diagonal, *, eq_comm]
  · simp [pop, diagonal, *, bit, total_const]

private theorem diagonal_count (hk : k ≤ n) :
    count (board n (diagonal k)) = k := by
  rw [count_board]
  have h := total_congr (n := n) (diagonal_pop k n)
  rw [h]
  simpa using total_band (n:=n) 0 k 1 0 (by omega)

private theorem diagonal_score (hn : 2 ≤ n) (hk : k ≤ n) :
    score (board n (diagonal k)) = 2*k*(n-1) := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N+2 := ⟨n-2, by omega⟩
  have h : horizontal N (diagonal k) = (N+1) * k := by
    have c := diagonal_count hk
    rw [count_board] at c
    rw [row_total]
    conv => rhs; rw [← c, ← total_mul]
    apply total_congr
    intro i hi
    have p := diagonal_pop k _ i hi
    by_cases h : i < k
    · have one := line_of_ends (l:=diagonal k i) (ends_one i hi
        (by intro j _; simp [diagonal, h, eq_comm]))
      rw [if_pos h] at p
      rw [p, Nat.mul_one]
      omega
    have a := line_le N (diagonal k i)
    rw [if_neg h] at p
    rw [p, Nat.mul_zero] at a ⊢
    omega
  rw [score_board _ hn, moves, diag_symm, show N+2-2=N by omega, h]
  grind

/-- Place one rook on each of the first k diagonal squares. -/
theorem sparse (hn : 2 ≤ n) (hk : k ≤ n) :
    (∀ b : Board n, count b = k → score b ≤ 2*k*(n-1)) ∧
    ∃ b : Board n, count b = k ∧ score b = 2*k*(n-1) :=
  ⟨sparse_le hn, _, diagonal_count hk, diagonal_score hn hk⟩

/-! ## A full border with any number of interior rooks -/

private theorem initial_count (n k : Nat) :
    total n (fun j => bit (decide (j < k))) = min n k := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total, ih]
    by_cases h : n < k <;> simp [h, bit] <;> omega

/-- The first k cells in row order occupy min(n,k) cells in the first row
and the remaining k−n cells, if any, in the smaller rectangle. -/
private theorem rectangle (m n k : Nat) (hk : k ≤ m*n) :
    total m (fun i => total n (fun j => bit (decide (i*n+j < k)))) = k := by
  induction m generalizing k with
  | zero => simp [total]; omega
  | succ m ih =>
    rw [Nat.succ_mul] at hk
    rw [total_head]
    simp only [Nat.zero_mul, Nat.zero_add, initial_count]
    have tail : total m (fun i => total n (fun j => bit (decide ((i+1)*n+j < k)))) =
        k-n := by
      conv => rhs; rw [← ih (k-n) (by omega)]
      apply total_congr
      intro i _
      apply total_congr
      intro j _
      rw [Nat.succ_mul]
      have e : i*n+n+j < k ↔ i*n+j < k-n := by omega
      simp only [e]
    omega

private def packed (N k : Nat) : Grid := fun i j =>
  decide (i = 0 ∨ i = N+1 ∨ j = 0 ∨ j = N+1 ∨ (i-1)*N+(j-1) < k)

private theorem packed_count (N k : Nat) (hk : k ≤ N*N) :
    total (N+2) (fun i => pop (N+2) (packed N k i)) = 4*N+4+k := by
  have rims : pop (N+2) (packed N k 0) = N+2 ∧ pop (N+2) (packed N k (N+1)) = N+2 := by
    simp [packed, pop, bit, total_const]
  have center : total N (fun i => pop (N+2) (packed N k (i+1))) = N*2+k := by
    conv => rhs; rw [← total_const, ← rectangle N N k hk, ← total_add]
    apply total_congr
    intro i hi
    rw [pop, total, total_head]
    have h : total N (fun j => bit (packed N k (i+1) (j+1))) =
        total N (fun j => bit (decide (i*N+j < k))) := by
      apply total_congr
      intro j hj
      simp [packed, Nat.ne_of_lt hi, Nat.ne_of_lt hj]
    rw [h]
    simp only [packed, or_true, true_or, decide_true, bit, if_true]
    omega
  rw [total, total_head, center, rims.1, rims.2]
  omega

private theorem packed_score (N k : Nat) (hk : k ≤ N*N) :
    count (board (N+2) (packed N k)) = 4*N+4+k ∧
    score (board (N+2) (packed N k)) + 4*(4*N+4+k) = 4*((N+2)*(N+2)) := by
  let z := fun _ : Nat => 0
  have rim (l : Line) (a : l 0 = true) (b : l (N+1) = true) :
      Ends (N+2) l 0 0 := ⟨by omega, by omega, a, b, by intro j hj _; omega⟩
  have rows (i : Nat) (_ : i < N+2) : Ends (N+2) (packed N k i) 0 0 :=
    rim _ (by simp [packed]) (by simp [packed])
  have cols (i : Nat) (_ : i < N+2) : Ends (N+2) (tr (packed N k) i) 0 0 :=
    rim _ (by simp [tr, packed]) (by simp [tr, packed])
  have hz : total (N+2) (fun i => z i + z i) = 0 := by simp [z, total_const]
  simpa only [Nat.add_zero, Nat.pow_two] using score_of_ends (b:=packed N k)
    (by omega) (packed_count N k hk) z z z z rows cols hz hz

/-- Fill the border, then take the first remaining squares in row order. -/
theorem dense (hn : 2 ≤ n) (hk : 4*n ≤ k+4) (hu : k ≤ n*n) :
    (∀ b : Board n, count b = k → score b ≤ 4*(n*n-k)) ∧
    ∃ b : Board n, count b = k ∧ score b = 4*(n*n-k) := by
  constructor
  · intro b hc
    have h : score b + 4*k + (n-1)*E b ≤ 4*(n*n) := by
      simpa [hc, Nat.pow_two] using bound b hn 0 (by omega)
    omega
  obtain ⟨N, rfl⟩ : ∃ N, n = N+2 := ⟨n-2, by omega⟩
  obtain ⟨t, e⟩ := Nat.le.dest (show 4*N+4 ≤ k by omega)
  have area : (N+2)*(N+2) = N*N + 4*N + 4 := by grind
  obtain ⟨c,s⟩ := packed_score N t (by omega)
  exact ⟨_, c.trans e, by omega⟩

#print axioms sparse
#print axioms dense

end RookMoves.Fixed
