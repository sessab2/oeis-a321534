import FixedBound

/-!
# OEIS A278215 · Choosing the depth

For k rooks, take the smallest allowed l such that t = 4n − k − 3l
does not exceed 4 + ⌊4(n−1)/3⌋. The central depth is ⌊t/4⌋.
Comparing the two neighboring depths leaves at most one move undecided.
-/

namespace RookMoves.Fixed

structure Fit (n k l t : Nat) : Prop where
  size : k + 3*l + t = 4*n
  lower : 2*n-k ≤ l
  minimum : 4 ≤ t
  high : t ≤ 4 + 4*(n-1)/3
  low : l = 2*n-k ∨ 4 + 4*(n-1)/3 < t+3

def F (t : Nat) := 2*(t/4)*(t/4-1) + (t%4)*(t/4)

def target {n : Nat} (b : Board n) (l t : Nat) :=
  score b + 4*count b + 2*((n-1)*l + F t)

private theorem cut {W C a b e m z h r : Nat}
    (H : W + a*e + b*m ≤ C + b*e + a*m + 2*z)
    (ha : b+r ≤ a) (he : m+h ≤ e) :
    W + r*h ≤ C+2*z := by
  obtain ⟨k, hk⟩ := Nat.le.dest ha
  obtain ⟨j, hj⟩ := Nat.le.dest he
  subst a e
  grind

private theorem cut' {W C a b e m z h r : Nat}
    (H : W + a*e + b*m ≤ C + b*e + a*m + 2*z)
    (ha : a+r ≤ b) (he : e+h ≤ m) :
    W + r*h ≤ C+2*z := by
  rw [Nat.add_right_comm W, Nat.add_right_comm C] at H
  exact cut H ha he

private theorem at_depth {n l t : Nat} (b : Board n) (hn : 2 ≤ n)
    (h : Fit n (count b) l t) (d z : Nat) (hd : d ≤ n-1)
    (hz : F t + 2*d*(d+1) = d*t + z) :
    target b l t + (n-1)*E b + 3*d*(2*l) ≤
      4*n^2 + 3*d*E b + (n-1)*(2*l) + 2*z := by
  have a := bound b hn d hd
  have size := congrArg (fun m => 2*d*m) h.size
  unfold target
  grind

private theorem tangent {t : Nat} (ht : 4 ≤ t) :
    F t + 2*(t/4)*(t/4+1) = (t/4)*t := by
  unfold F
  have hs : t = 4*(t/4) + t%4 := by omega
  have hp : t/4 = (t/4-1)+1 := by omega
  generalize t/4 = q, t%4 = u at *
  grind

private theorem neighbor {t q u : Nat} (ht : t = 4*q + u) (hq : 1 ≤ q)
    (hu : u < 4) (hf : F t + 2*q*(q+1) = q*t) :
    F t + 2*(q+1)*(q+1+1) = (q+1)*t + (4-u) ∧
    F t + 2*(q-1)*(q-1+1) = (q-1)*t + u := by
  have : 4 = 4-u+u := by omega
  have hp : q = q-1+1 := by omega
  generalize q-1 = p, 4-u = z at *
  grind

/-- Any improvement must be exactly one move, with an odd shortfall E. -/
theorem analytic {n l t : Nat} (b : Board n) (hn : 2 ≤ n)
    (h : Fit n (count b) l t) :
    target b l t ≤ 4*n^2 ∨
    (target b l t = 4*n^2+1 ∧ E b = 2*l+1 ∧
      ∃ p, (n = 3*p+2 ∧ t = 4*p+5) ∨ (n = 3*p+3 ∧ t = 4*p+6)) := by
  have base := short_bound b
  have hi := h.high
  have lo := h.low
  have ht := h.minimum
  let q := t/4
  let u := t%4
  have hf : F t + 2*q*(q+1) = q*t := tangent ht
  have near := neighbor (show t = 4*q+u by omega) (by omega) (by omega) hf
  have a := at_depth b hn h q 0 (by omega) hf
  by_cases better : 4*n^2 < target b l t
  · by_cases small : 3*q ≤ n-1
    · have few : E b < 2*l := by
        apply Classical.byContradiction; intro many
        have := cut (h := 0) (r := 0) a small (by omega)
        omega
      have next := at_depth b hn h (q+1) (4-u) (by omega) near.1
      by_cases eq : 3*q = n-1
      · have := cut' (h := 1) (r := 0) a (by omega) (by omega)
        omega
      have := cut' (h := 1) (r := 2*(4-u)) next (by omega) (by omega)
      omega
    have many : 2*l < E b := by
      apply Classical.byContradiction; intro few
      have := cut' (h := 0) (r := 0) a (by omega) (by omega)
      omega
    have prev := at_depth b hn h (q-1) u (by omega) near.2
    have odd : E b = 2*l+1 := by
      apply Classical.byContradiction; intro ne
      have := cut (h := 2) (r := u) prev (by omega) (by omega)
      omega
    have s := cut (h := 1) (r := n-1-3*(q-1)) prev (by omega) many
    right
    refine ⟨?_, odd, q-1, ?_⟩
    · have top := a
      rw [odd, Nat.mul_add (n-1), Nat.mul_add (3*q)] at top
      omega
    · omega
  exact .inl (by omega)

/-! ## What equality forces

One of the two exceptional cases is impossible. Equality for two
successive depths forces each singleton row to meet a singleton column.
-/

private def Tight (N q : Nat) (b : Grid) :=
  horizontal N b + 2 * total (N+2) (fun i => pop (N+2) (b i)) + 4*q*(N+2) +
    (N+1)*short (N+2) b =
    2*(N+2)^2 + 2*q*(q+1) + q * total (N+2) (fun i => pop (N+2) (b i)) +
    2*q*short (N+2) b + q*short (N+2) (tr b)

private def LineEq (N q : Nat) (l : Line) :=
  lineMoves N l + 2 * pop (N+2) l + 2*q + (N+1)*(2-pop (N+2) l) =
    2 * (N+2) + total (N+2) (fun j => allowance (N+2) q j * bit (l j)) +
    (2*q)*(2-pop (N+2) l)

private def ColEq (n q j L : Nat) :=
  allowance n q j * L + 2*q = 2 * allowance n q j + q * L + q * (2-L)

private theorem tight_lines {N q : Nat} {b : Grid} (hq : q ≤ N+1) (h : Tight N q b) :
    (∀ i, i < N+2 → LineEq N q (b i)) ∧
    (∀ j, j < N+2 → ColEq (N+2) q j (pop (N+2) (tr b j))) := by
  have rows := fun i (_ : i < N+2) => line_bound N q (b i) hq
  have cols := fun j (_ : j < N+2) => column_bound (N+2) q hq j (pop (N+2) (tr b j))
  have ht : total (N+2) (fun i => lineMoves N (b i)) = horizontal N b := by
    rw [total, total_head, horizontal, mid]
    omega
  have hw : total (N+2) (fun i => total (N+2) (fun j =>
      allowance (N+2) q j * bit (b i j))) =
      total (N+2) (fun j => allowance (N+2) q j * pop (N+2) (tr b j)) := by
    rw [total_swap (N+2) (N+2) (fun i j => allowance (N+2) q j * bit (b i j))]
    simp only [total_mul]
    rfl
  have r := total_le rows
  have c := total_le cols
  unfold Tight short at h
  unfold LineEq ColEq
  rw [← total_tight _ _ _ rows, ← total_tight _ _ _ cols]
  simp only [total_add, total_const, total_mul, ht, hw,
    allowance_total (N+2) q (by omega), transpose_total] at r c ⊢
  grind

private theorem nonempty {N q : Nat} {l : Line} (h : LineEq N q l) :
    1 ≤ pop (N+2) l := by
  by_cases z : pop (N+2) l = 0
  · have a := by_piece N l
    unfold LineEq at h
    rw [z] at h a
    simp only [Nat.sub_zero, Nat.mul_two] at h
    omega
  omega

/-- Singleton rooks cannot receive any allowance. -/
private theorem single {N q : Nat} {l : Line} (h : LineEq N q l)
    (hp : pop (N+2) l = 1) {j : Nat} (hj : j < N+2) (hj' : l j = true) :
    allowance (N+2) q j = 0 := by
  have a := by_piece N l
  unfold LineEq at h
  rw [hp] at h a
  simp only [show 2-1 = 1 by decide, Nat.mul_one] at h a
  have z : ∀ i, i < N+2 → 0 = allowance (N+2) q i * bit (l i) := by
    rw [← total_tight (N+2) (fun _ => 0)
      (fun i => allowance (N+2) q i * bit (l i)) (fun i _ => Nat.zero_le _), total_const]
    omega
  simpa [hj', bit] using (z j hj).symm

/-- With two rooks each must earn one more unit at the next depth. -/
private theorem pair {N q : Nat} {l : Line} (h : LineEq N q l)
    (hp : pop (N+2) l = 2) (hq : 2*q ≤ N) {j : Nat} (hj : j < N+2) (hj' : l j = true) :
    0 < allowance (N+2) (q+1) j := by
  have a := line_bound N (q+1) l (by omega)
  unfold LineEq at h
  simp only [hp, Nat.sub_self, Nat.mul_zero] at h a
  have le (i : Nat) (_ : i < N+2) : allowance (N+2) (q+1) i * bit (l i) ≤
      allowance (N+2) q i * bit (l i) + bit (l i) := by
    rw [← Nat.succ_mul]
    apply Nat.mul_le_mul_right
    unfold allowance
    omega
  have e := total_le le
  rw [total_add] at e
  have eq : ∀ i, i < N+2 → allowance (N+2) (q+1) i * bit (l i) =
      allowance (N+2) q i * bit (l i) + bit (l i) := by
    rw [← total_tight _ _ _ le, total_add]
    unfold pop at hp
    omega
  have g := eq j hj
  simp [hj', bit] at g
  omega

private theorem one_col {n q j : Nat} (h : ColEq n q j 1) :
    allowance n q j = 0 := by
  unfold ColEq at h
  simp only [show 2-1 = 1 by decide, Nat.mul_one] at h
  omega

private theorem mid_col {n q j L : Nat} (h : ColEq n q j L)
    (hz : allowance n q j = 0) (hq : 0 < q) : L ≤ 2 := by
  unfold ColEq at h
  rw [hz, Nat.zero_mul, Nat.mul_zero, Nat.mul_comm 2 q] at h
  by_cases hl : 2 < L
  · have a := Nat.mul_lt_mul_of_pos_left hl hq
    omega
  omega

private def mark (n : Nat) (b : Grid) (i j : Nat) :=
  (2 - pop n (b i)) * bit (b i j)

private theorem marks {N q : Nat} {b : Grid} (hr : ∀ i, i < N+2 → LineEq N q (b i)) :
    total (N+2) (fun i => total (N+2) (mark (N+2) b i)) = short (N+2) b := by
  apply total_congr
  intro i hi
  have a := nonempty (hr i hi)
  unfold mark
  rw [total_mul]
  change (2 - pop (N+2) (b i)) * pop (N+2) (b i) = 2 - pop (N+2) (b i)
  by_cases h : pop (N+2) (b i) = 1
  · rw [h, Nat.mul_one]
  rw [Nat.sub_eq_zero_of_le (by omega : 2 ≤ pop (N+2) (b i)), Nat.zero_mul]

/-- Count singleton rows by marking their rooks. Each such rook must
also be marked in the transposed board. -/
private theorem compare_short {p : Nat} {b : Grid}
    (r : Tight (3*p) p b) (c : Tight (3*p) p (tr b))
    (d : Tight (3*p) (p+1) (tr b)) :
    short (3*p+2) b ≤ short (3*p+2) (tr b) := by
  obtain ⟨hr, hc⟩ := tight_lines (by omega) r
  have h' := (tight_lines (by omega) c).1
  have h'' := (tight_lines (by omega) d).2
  rw [← marks hr, ← marks h', total_swap _ _ (mark (3*p+2) b)]
  apply total_le
  intro j hj
  apply total_le
  intro i hi
  have a := nonempty (hr i hi)
  have z := nonempty (h' j hj)
  unfold mark
  by_cases occupied : b i j = true
  · by_cases row : pop (3*p+2) (b i) = 1
    · have u : ColEq (3*p+2) (p+1) i (pop (3*p+2) (b i)) := h'' i hi
      rw [row] at u
      have x := one_col u
      have pos : 0 < p := by unfold allowance at x; omega
      have y := single (hr i hi) row hj occupied
      have w := mid_col (hc j hj) y pos
      have col : pop (3*p+2) (tr b j) = 1 := by
        by_cases e : pop (3*p+2) (tr b j) = 2
        · have u := pair (h' j hj) e (by omega) hi occupied
          omega
        omega
      rw [row, col]
      exact Nat.le_refl _
    rw [Nat.sub_eq_zero_of_le (by omega : 2 ≤ pop (3*p+2) (b i)), Nat.zero_mul]
    exact Nat.zero_le _
  simp [tr, bit, occupied]

private theorem larger_impossible {p l : Nat} {b : Grid}
    (size : total (3*p+2) (fun i => pop (3*p+2) (b i)) + 3*l + (4*p+5) = 4*(3*p+2))
    (odd : short (3*p+2) b + short (3*p+2) (tr b) = 2*l+1)
    (r : Tight (3*p) p b) (c : Tight (3*p) p (tr b)) :
    short (3*p+2) b ≤ short (3*p+2) (tr b) := by
  by_cases h : short (3*p+2) b ≤ short (3*p+2) (tr b)
  · exact h
  apply compare_short r c
  have d := axis (3*p) (p+1) (tr b) (by omega)
  unfold Tight at c ⊢
  rw [transpose_total, show tr (tr b) = b by rfl] at c d ⊢
  grind

/-- At 3p+2 both axes are tight at depth p. The axis with fewer
singleton lines must also be tight at p+1. This contradicts the marks. -/
private theorem exclude {p l : Nat} (b : Board (3*p+2))
    (h : Fit (3*p+2) (count b) l (4*p+5))
    (odd : E b = 2*l+1) (better : target b l (4*p+5) = 4*(3*p+2)^2+1) : False := by
  let g := expand b
  change short (3*p+2) g + short (3*p+2) (tr g) = 2*l+1 at odd
  have size : total (3*p+2) (fun i => pop (3*p+2) (g i)) + 3*l + (4*p+5) =
      4*(3*p+2) := h.size
  have sharp : Tight (3*p) p g ∧ Tight (3*p) p (tr g) := by
    have r := axis (3*p) p g (by omega)
    have c := axis (3*p) p (tr g) (by omega)
    have hs := congrArg (fun m => p*m) size
    change horizontal (3*p) g + horizontal (3*p) (tr g) +
      4*total (3*p+2) (fun i => pop (3*p+2) (g i)) + 2*((3*p+1)*l + F (4*p+5)) =
      4*(3*p+2)^2+1 at better
    unfold F at better
    rw [show (4*p+5)/4 = p+1 by omega, show (4*p+5)%4 = 1 by omega,
      show p+1-1 = p by omega] at better
    unfold Tight
    rw [transpose_total, show tr (tr g) = g by rfl] at c ⊢
    grind
  have a := larger_impossible size odd sharp.1 sharp.2
  have w := larger_impossible (b := tr g) (p := p) (l := l)
    (by rw [transpose_total]; exact size) (by rw [Nat.add_comm]; exact odd)
    sharp.2 sharp.1
  change short (3*p+2) (tr g) ≤ short (3*p+2) g at w
  omega

def bonus (n t : Nat) := if n%3 = 0 ∧ t = 4*(n/3)+2 then 1 else 0

/-- The sharp upper bound for the fitted range. -/
theorem maximum {n l t : Nat} (b : Board n) (hn : 2 ≤ n) (h : Fit n (count b) l t) :
    target b l t ≤ 4*n^2 + bonus n t := by
  rcases analytic b hn h with g | ⟨better, odd, p, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
  · omega
  · exact False.elim (exclude b h odd better)
  · unfold bonus
    rw [if_pos (by omega)]
    exact Nat.le_of_eq better

#print axioms analytic
#print axioms maximum

end RookMoves.Fixed
