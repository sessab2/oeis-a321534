import RookCounts

/-!
# OEIS A278215 · Upper bounds for a fixed number of rooks

On a line with L rooks the shortfall from 2(n − L) moves is the
number of empty squares before the first and after the last rook.
Choose a depth q. Each end costs q, less an allowance for nearby rooks.
A line with only one rook costs exactly n − 1, wherever it stands.
-/

namespace RookMoves.Fixed

def pop (n : Nat) (l : Line) := total n (fun i => bit (l i))

/-- Number of rooks needed to bring each row up to two. -/
def short (n : Nat) (b : Grid) := total n (fun i => 2 - pop n (b i))

def E {n : Nat} (b : Board n) := short n (expand b) + short n (tr (expand b))

theorem total_mul (n m : Nat) (f : Nat → Nat) :
    total n (fun i => m * f i) = m * total n f := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, ih, total, Nat.mul_add]

/-! ## One line -/

/-- While no rook has appeared, carry the unused part of q forward. -/
private theorem scan (l : Line) (q t : Nat) :
    total t (reach l) + pop t l + q ≤
      t + total t (fun j => (q-j) * bit (l j)) + (q-t) * hole (seen l t) := by
  unfold pop
  induction t with
  | zero => simp [total, seen, hole]
  | succ t ih =>
    rw [total, total, total]
    have step : reach l t + bit (l t) + (q-t) * hole (seen l t) ≤
        1 + (q-t) * bit (l t) + (q-(t+1)) * hole (seen l (t+1)) := by
      rw [seen, reach]
      cases seen l t <;> cases l t <;> simp [incoming, bit, hole] <;> omega
    omega

def allowance (n q j : Nat) := (q-j) + (q-(n-1-j))

private theorem both_ends (N q : Nat) (l : Line) (hq : q ≤ N+2) :
    lineMoves N l + 2 * pop (N+2) l + 2*q ≤
      2 * (N+2) + total (N+2) (fun j => allowance (N+2) q j * bit (l j)) := by
  have a := scan l q (N+2)
  have b := scan (rev N l) q (N+2)
  have p : pop (N+2) (rev N l) = pop (N+2) l :=
    total_flip (N+2) (fun j => bit (l j))
  have r : total (N+2) (fun j => (q-j) * bit (rev N l j)) =
      total (N+2) (fun j => (q-(N+1-j)) * bit (l j)) := by
    rw [← total_flip (N+2) (fun j => (q-j) * bit (rev N l j))]
    apply total_congr
    intro j hj
    simp only [rev, show N+2-1=N+1 by omega, show N+1-(N+1-j)=j by omega]
  rw [p, r] at b
  simp only [Nat.sub_eq_zero_of_le hq, Nat.zero_mul] at a b
  simp only [lineMoves, along_as_total, allowance, Nat.add_mul, total_add,
    show N+2-1=N+1 by omega]
  omega

/-- At depth n the two allowances per rook sum to n + 1. -/
theorem by_piece (N : Nat) (l : Line) :
    lineMoves N l + 2 * pop (N+2) l ≤ (N+2+1) * pop (N+2) l := by
  have a := both_ends N (N+2) l (Nat.le_refl _)
  have h : total (N+2) (fun j => allowance (N+2) (N+2) j * bit (l j)) =
      (N+2+1) * pop (N+2) l := by
    rw [pop, ← total_mul]
    apply total_congr
    intro j hj
    rw [show allowance (N+2) (N+2) j = N+2+1 by unfold allowance; omega]
  rw [h] at a
  omega

theorem line_bound (N q : Nat) (l : Line) (hq : q ≤ N+1) :
    lineMoves N l + 2 * pop (N+2) l + 2*q + (N+1)*(2-pop (N+2) l) ≤
      2 * (N+2) + total (N+2) (fun j => allowance (N+2) q j * bit (l j)) +
      (2*q)*(2-pop (N+2) l) := by
  have a := by_piece N l
  by_cases h : pop (N+2) l = 0
  · rw [h, Nat.mul_zero, Nat.mul_zero] at a
    rw [h]
    simp only [Nat.sub_zero, Nat.mul_two]
    omega
  by_cases g : pop (N+2) l = 1
  · rw [g, Nat.mul_one] at a
    simp only [g, Nat.mul_one, show 2-1=1 by decide]
    omega
  simp only [Nat.sub_eq_zero_of_le (show 2 ≤ pop (N+2) l by omega), Nat.mul_zero,
    Nat.add_zero]
  exact both_ends N q l (by omega)

/-! ## Charging the columns -/

theorem ramp (n q : Nat) (hq : q ≤ n) :
    2 * total n (fun j => q-j) = q * (q+1) := by
  induction n generalizing q with
  | zero =>
    have : q = 0 := by omega
    simp [this, total]
  | succ n ih =>
    cases q with
    | zero => simp [total_const]
    | succ q =>
      rw [total_head, Nat.sub_zero, Nat.mul_add]
      simp only [Nat.succ_sub_succ_eq_sub, ih q (by omega)]
      rw [Nat.succ_mul q, Nat.mul_succ q (q+1)]
      omega

theorem allowance_total (n q : Nat) (hq : q ≤ n) :
    total n (allowance n q) = q * (q+1) := by
  unfold allowance
  rw [total_add, total_flip n (fun j => q-j), ← Nat.two_mul]
  exact ramp n q hq

theorem transpose_total (n : Nat) (b : Grid) :
    total n (fun i => pop n (tr b i)) = total n (fun i => pop n (b i)) :=
  total_swap n n (fun i j => bit (b j i))

theorem column_bound (n q : Nat) (hq : q ≤ n-1) (j L : Nat) :
    allowance n q j * L + 2*q ≤ 2 * allowance n q j + q * L + q * (2-L) := by
  have hw : allowance n q j ≤ q := by unfold allowance; omega
  by_cases h : 2 ≤ L
  · have g := Nat.mul_le_mul_right (L-2) hw
    rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_two, Nat.mul_two] at g
    have : 2 * q ≤ q * L := by rw [Nat.mul_comm 2]; exact Nat.mul_le_mul_left q h
    omega
  have g := Nat.mul_le_mul_left (allowance n q j) (show L ≤ 2 by omega)
  have a : q * L + q * (2-L) = q*2 := by
    rw [← Nat.mul_add, Nat.add_sub_of_le (by omega : L ≤ 2)]
  omega

theorem charges (n q : Nat) (b : Grid) (hq : q ≤ n-1) :
    total n (fun i => total n (fun j => allowance n q j * bit (b i j))) + n * (2*q) ≤
      2 * (q * (q+1)) + q * total n (fun i => pop n (b i)) + q * short n (tr b) := by
  have h := total_le (n := n) (fun j _ => column_bound n q hq j (pop n (tr b j)))
  simp only [total_add, total_mul, total_const, allowance_total n q (by omega),
      transpose_total] at h
  rw [total_swap n n (fun i j => allowance n q j * bit (b i j))]
  simp only [total_mul]
  rw [Nat.mul_left_comm n 2]
  exact h

theorem axis (N q : Nat) (b : Grid) (hq : q ≤ N+1) :
    horizontal N b + 2 * total (N+2) (fun i => pop (N+2) (b i)) + 4*q*(N+2) +
      (N+1)*short (N+2) b ≤
      2*(N+2)^2 + 2*q*(q+1) + q * total (N+2) (fun i => pop (N+2) (b i)) +
      2*q*short (N+2) b + q*short (N+2) (tr b) := by
  have h := total_le (n := N+2) (fun i _ => line_bound N q (b i) hq)
  have a := charges (N+2) q b hq
  have ht : total (N+2) (fun i => lineMoves N (b i)) = horizontal N b := by
    rw [total, total_head, horizontal, mid]
    omega
  simp only [total_add, total_const, total_mul, ht] at h
  unfold short at *
  grind

/-! ## The complete board -/

theorem short_bound {n : Nat} (b : Board n) : 2 * (2*n - count b) ≤ E b := by
  have h (g : Grid) : n * 2 ≤ short n g + total n (fun i => pop n (g i)) := by
    unfold short
    rw [← total_const, ← total_add]
    apply total_le
    intro i _
    omega
  have a := h (expand b)
  have c := h (tr (expand b))
  rw [transpose_total] at c
  change 2 * (2*n - total n (fun i => pop n (expand b i))) ≤ _
  unfold E
  omega

/-- The two axes may use different depths. -/
theorem axes_bound {n : Nat} (b : Board n) (hn : 2 ≤ n) (q r : Nat)
    (hq : q ≤ n-1) (hr : r ≤ n-1) :
    score b + 4*count b + 4*(q+r)*n + (n-1)*E b ≤
      4*n^2 + 2*q*(q+1) + 2*r*(r+1) + (q+r)*count b +
      (2*q+r)*short n (expand b) + (2*r+q)*short n (tr (expand b)) := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N+2 := ⟨n-2, by omega⟩
  have a := axis N q (expand b) hq
  have c := axis N r (tr (expand b)) hr
  rw [transpose_total, show tr (tr (expand b)) = expand b by rfl] at c
  change horizontal N (expand b) + horizontal N (tr (expand b)) +
    4*count b + 4*(q+r)*(N+2) + (N+1)*E b ≤ _
  unfold E count
  unfold pop at a c
  grind

/-- For each depth q this gives an upper bound on the total moves.
Moving all terms involving E to the left gives coefficient n − 1 − 3q. -/
theorem bound {n : Nat} (b : Board n) (hn : 2 ≤ n) (q : Nat) (hq : q ≤ n-1) :
    score b + 4*count b + 8*q*n + (n-1)*E b ≤
      4*n^2 + 2*q*count b + 4*q*(q+1) + 3*q*E b := by
  have h := axes_bound b hn q q hq hq
  unfold E at *
  grind

#print axioms short_bound
#print axioms axes_bound
#print axioms bound

end RookMoves.Fixed
