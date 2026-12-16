import Std
import Std.Tactic.BVDecide

/-!
# Maximizing friendly bishop and queen mobility on a square board

We use (N+1) by (N+1) boards with coordinates 0 through N. A move
is counted at its empty destination by its approach direction. A ray
from the destination contains a piece iff one can play such a move:
the nearest piece supplies its unique source. See the definition
`incoming` below. The main geometric proofs for bishops n ≥ 6 and
queens n ≥ 7 need no search over placements. For smaller boards
we discharge finite goals with bv_decide. The two concluding
theorems are A275815 (n ≥ 6) and A278212 (every n ≥ 1).
-/

namespace Border

abbrev Board := Nat → Nat → Bool
abbrev Grid := Nat → Nat → Int
abbrev Field := Board → Grid

/-- Sum the first n values of an integer function. -/
def total (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => total f n + f n

def grid (N : Nat) (f : Grid) : Int :=
  total (fun i => total (f i) (N+1)) (N+1)

theorem tstep (f : Nat → Int) (n : Nat) : total f (n+1) = total f n + f n := rfl

theorem total_add (f g : Nat → Int) (k : Nat) :
    total (fun i => f i + g i) k = total f k + total g k := by
  induction k with
  | zero => simp [total]
  | succ k ih => simp only [total, ih]; omega

theorem total_sub (f g : Nat → Int) (k : Nat) :
    total (fun i => f i - g i) k = total f k - total g k := by
  induction k with
  | zero => simp [total]
  | succ k ih => simp only [total, ih]; omega

theorem total_congr (f g : Nat → Int) (k : Nat)
    (h : ∀ i < k, f i = g i) : total f k = total g k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [total, total, ih (fun i hi => h i (by omega)), h k (by omega)]

theorem total_shift (f : Nat → Int) (k : Nat) :
    total f (k+1) = f 0 + total (fun i => f (i+1)) k := by
  induction k with
  | zero => simp [total]
  | succ k ih => rw [tstep f (k+1), ih, tstep _ k]; omega

theorem total_reverse (f : Nat → Int) (N : Nat) :
    total (fun i => f (N-i)) (N+1) = total f (N+1) := by
  induction N with
  | zero => rfl
  | succ n ih =>
    rw [total_shift _ (n+1)]
    simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub, ih, tstep f (n+1), Int.add_comm (f (n+1))]

theorem total_const (a : Int) (k : Nat) : total (fun _ => a) k = k * a := by
  induction k with
  | zero => simp [total]
  | succ k ih => rw [total, ih]; simp [Int.add_mul]

theorem total_mul (c : Int) (f : Nat → Int) (k : Nat) :
    total (fun i => c * f i) k = c * total f k := by
  induction k with
  | zero => simp [total]
  | succ k ih => rw [total, ih, total, Int.mul_add]

theorem total_le (f g : Nat → Int) (k : Nat) (h : ∀ i < k, f i ≤ g i) :
    total f k ≤ total g k ∧ (total f k = total g k → ∀ i < k, f i = g i) := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    obtain ⟨hle, he⟩ := ih (fun i hi => h i (by omega))
    have ht := h k (by omega)
    rw [total, total]
    refine ⟨by omega, ?_⟩
    intro H i hi
    by_cases h' : i = k
    · subst i; omega
    · exact he (by omega) i (by omega)

theorem total_swap (f : Grid) (m n : Nat) :
    total (fun i => total (f i) n) m =
    total (fun j => total (fun i => f i j) m) n := by
  induction m with
  | zero => simp [total, total_const]
  | succ m ih =>
    simp only [tstep _ m, total_add, ih]

theorem grid_add (N : Nat) (f g : Grid) :
    grid N (fun i j => f i j + g i j) = grid N f + grid N g := by
  simp only [grid, total_add]

theorem grid_sub (N : Nat) (f g : Grid) :
    grid N (fun i j => f i j - g i j) = grid N f - grid N g := by
  simp only [grid, total_sub]

theorem grid_mul (N : Nat) (c : Int) (f : Grid) :
    grid N (fun i j => c * f i j) = c * grid N f := by
  simp only [grid, total_mul]

theorem grid_congr (N : Nat) (f g : Grid)
    (h : ∀ i j, i ≤ N → j ≤ N → f i j = g i j) : grid N f = grid N g :=
  total_congr _ _ _ (fun i hi => total_congr _ _ _ (fun j hj => h i j (by omega) (by omega)))

theorem grid_le (N : Nat) (f g : Grid) (h : ∀ i j, i ≤ N → j ≤ N → f i j ≤ g i j) :
    grid N f ≤ grid N g ∧ (grid N f = grid N g →
    ∀ i j, i ≤ N → j ≤ N → f i j = g i j) := by
  have hs := fun i (hi : i < N+1) => total_le (f i) (g i) (N+1)
      (fun j hj => h i j (by omega) (by omega))
  have H := total_le (fun i => total (f i) (N+1)) (fun i => total (g i) (N+1)) (N+1)
      (fun i hi => (hs i hi).1)
  exact ⟨H.1, fun e i j hi hj =>
    (hs i (by omega)).2 (H.2 e i (by omega)) j (by omega)⟩

def swap (b : Board) : Board := fun i j => b j i
def flipX (N : Nat) (b : Board) : Board := fun i j => b (N-i) j
def flipY (N : Nat) (b : Board) : Board := fun i j => b i (N-j)

/-- Add the four orientations obtained by reflections in the two axes. -/
def four (N : Nat) (f : Field) (b : Board) (i j : Nat) : Int :=
  f b i j + f (flipX N b) (N-i) j + f (flipY N b) i (N-j)
  + f (flipY N (flipX N b)) (N-i) (N-j)

def cross (N : Nat) (f : Field) (b : Board) (i j : Nat) : Int :=
  f b i j + f (flipX N b) (N-i) j + f (swap b) j i
  + f (flipX N (swap b)) (N-j) i

theorem reverseRow (f : Grid) (N : Nat) :
    total (fun i => total (f (N-i)) (N+1)) (N+1) =
    total (fun i => total (f i) (N+1)) (N+1) :=
  total_reverse (fun i => total (f i) (N+1)) N

theorem grid_four (N : Nat) (f : Field) (b : Board) :
    grid N (four N f b) =
      grid N (f b) + grid N (f (flipX N b)) + grid N (f (flipY N b)) +
      grid N (f (flipY N (flipX N b))) := by
  unfold four
  simp only [grid, total_add, total_reverse, reverseRow]

theorem grid_cross (N : Nat) (f : Field) (b : Board) :
    grid N (cross N f b) =
      grid N (f b) + grid N (f (flipX N b)) + grid N (f (swap b)) +
      grid N (f (flipX N (swap b))) := by
  unfold cross
  simp only [grid, total_add, reverseRow]
  have h := fun i => total_reverse (fun j => f (flipX N (swap b)) j i) N
  simp only [h]
  rw [← total_swap (f (swap b)), ← total_swap (f (flipX N (swap b)))]

end Border

namespace Border

/-- The first coordinate advances by one, the second by one on diagonals
and by zero on horizontal lines. Reflecting coordinates supplies the rest. -/
def dist (diag : Bool) (i j : Nat) : Nat := if diag then min i j else i

/-- Is there a piece on the part of this ray strictly before (i,j)? -/
def seen (b : Board) (diag : Bool) : Nat → Nat → Bool
  | 0, _ => false
  | i+1, j =>
    if diag && j == 0 then false
    else b i (j - diag.toNat) || seen b diag i (j - diag.toNat)

def incoming (diag : Bool) (b : Board) (i j : Nat) : Int :=
  if !b i j && seen b diag i j then 1 else 0

/-- True for queens, false for bishops. A move counts at its destination
in one of the four diagonal directions, and for queens four axial ones too. -/
def score (q : Bool) (N : Nat) (b : Board) : Int :=
  grid N (four N (incoming true) b) +
  if q then grid N (cross N (incoming false) b) else 0

/-- Board with precisely the edge squares filled. -/
def border (N : Nat) (i j : Nat) : Bool :=
  decide (i = 0 ∨ i = N ∨ j = 0 ∨ j = N)

theorem seen_zero (b : Board) (d : Bool) (i j : Nat)
    (hd : dist d i j = 0) : seen b d i j = false := by
  cases i with
  | zero => rfl
  | succ i =>
    cases d <;> simp [dist] at hd
    have : j = 0 := by omega
    simp [seen, this]

theorem seen_step (b : Board) (d : Bool) (i j : Nat)
    (hd : 0 < dist d i j) :
    seen b d i j = (b (i-1) (j-d.toNat) || seen b d (i-1) (j-d.toNat)) := by
  cases i with
  | zero => cases d <;> simp [dist] at hd
  | succ i =>
    cases d
    · rfl
    · simp [dist] at hd
      have h : j ≠ 0 := by omega
      simp [seen, h]

theorem dist_step (d : Bool) (i j : Nat) (hd : 0 < dist d i j) :
    dist d (i-1) (j-d.toNat) + 1 = dist d i j := by
  cases d <;> simp [dist] at * <;> omega

/-- Passing credit from one cell to the next. At a vacant start, K units
are available. Each further empty cell uses 36 units. Any piece sets
the remaining credit to zero. -/
def pot (d : Bool) (K : Grid) (b : Board) (i j : Nat) : Int :=
  if b i j || seen b d i j then 0 else max 0 (K i j - 36 * dist d i j)

def prev (d : Bool) (p : Grid) (i j : Nat) : Int :=
  if dist d i j = 0 then 0 else p (i-1) (j-d.toNat)

theorem previous_total (N : Nat) (d : Bool) (p : Grid)
    (last : ∀ i j, i ≤ N → j ≤ N → dist d (N-i) (N-j) = 0 → p i j = 0) :
    grid N (prev d p) = grid N p := by
  have bottom : ∀ i ≤ N, p N i = 0 :=
    fun i hi => last N i (by omega) hi (by cases d <;> simp [dist])
  have h0 : total (prev d p 0) (N+1) = 0 := by
    have h : prev d p 0 = (fun _ => 0) := by
      funext j; cases d <;> simp [prev, dist]
    rw [h, total_const]; simp
  have h1 (i : Nat) (hi : i < N) : total (prev d p (i+1)) (N+1) = total (p i) (N+1) := by
    cases d
    · rfl
    · have h : prev true p (i+1) 0 = 0 := rfl
      rw [total_shift, h, tstep (p i) N, last i N (by omega) (by omega) (by simp [dist])]
      simp only [Int.zero_add, Int.add_zero]
      exact total_congr _ _ _ (fun j _ => by simp [prev, dist])
  unfold grid
  rw [total_shift, h0, tstep (fun i => total (p i) (N+1)) N, Int.zero_add]
  have hl : total (p N) (N+1) = 0 := by
    rw [total_congr (p N) (fun _ => 0) (N+1) (fun i hi => bottom i (by omega)), total_const]
    simp
  rw [hl, Int.add_zero]
  exact total_congr _ _ _ h1

structure Valid (N : Nat) (d : Bool) (K : Grid) : Prop where
  low : ∀ i j, i ≤ N → j ≤ N → 0 ≤ K i j
  high : ∀ i j, i ≤ N → j ≤ N → K i j ≤ 36 * ((dist d i j + dist d (N-i) (N-j) - 1 : Nat) : Int)
  step : ∀ i j, i ≤ N → j ≤ N → 0 < dist d i j → K (i-1) (j-d.toNat) = K i j

def adjusted (d : Bool) (K : Grid) (b : Board) (i j : Nat) : Int :=
  36 * incoming d b i j + prev d (pot d K b) i j - pot d K b i j

theorem adjusted_grid {N : Nat} {d : Bool} {K : Grid} (v : Valid N d K) (b : Board) :
    grid N (adjusted d K b) = 36 * grid N (incoming d b) := by
  have h (i j : Nat) (hi : i ≤ N) (hj : j ≤ N)
      (hl : dist d (N-i) (N-j) = 0) : pot d K b i j = 0 := by
    have hu := v.high i j hi hj
    unfold pot
    split <;> omega
  unfold adjusted
  rw [grid_sub, grid_add, grid_mul, previous_total N d _ h]; omega

/-- Upper bound for one adjusted contribution. -/
def cap (K : Int) (a : Nat) (occupied : Bool) : Int :=
  if a = 0 then (if occupied then 0 else -K)
  else if occupied then max 0 (K+36-36*a) else 36

theorem adjusted_le {N : Nat} {d : Bool} {K : Grid} (v : Valid N d K)
    (b : Board) (i j : Nat) (hi : i ≤ N) (hj : j ≤ N) :
    adjusted d K b i j ≤ cap (K i j) (dist d i j) (b i j) := by
  have lo := v.low i j hi hj
  by_cases h : dist d i j = 0
  · cases e : b i j <;>
      simp [adjusted, incoming, pot, prev, cap, e, seen_zero b d i j h, h] <;> omega
  have hs : 0 < dist d i j := by omega
  have hprev : prev d (pot d K b) i j =
      if seen b d i j then 0 else max 0 (K i j+36-36*dist d i j) := by
    rw [seen_step b d i j hs]
    unfold prev
    rw [if_neg h, pot, v.step i j hi hj hs]
    have step := dist_step d i j hs
    split <;> omega
  rw [adjusted, hprev]
  cases hb : b i j <;> cases hv : seen b d i j <;>
    simp [pot, incoming, cap, h, hb, hv] <;> omega
end Border

namespace Border

/-- Diagonal credit at the initial endpoint, in 36ths of a move.
The argument t counts steps on the diagonal. A zero-length diagonal
has no destination. Small perturbations make equality strict on holes. -/
def W (q : Bool) (N t : Nat) : Int :=
  if t ≤ 1 then 0 else
  if q then
    if N = 6 then
      if t = 2 then 15 else if t = 3 then 47 else if t = 4 then 85
      else if t = 5 then 108 else 109
    else
      if t ≤ 3 then 36 else if t = N then 109 else if t + 1 = N then 144 else 72
  else if t = 2 then 36 else if t + 1 = N then 73 else 37

/-- Internal horizontal lines pay the balance required by the two diagonals.
For the outermost rows and columns we leave their mobility unchanged. -/
def A (N j : Nat) : Int :=
  if j = 0 ∨ j = N then 0 else 181 - W true N j - W true N (N-j)

def diagonal (q : Bool) (N : Nat) : Grid := fun i j =>
  W q N (min i j + min (N-i) (N-j))

def axial (N : Nat) : Grid := fun _ j => A N j

def large (q : Bool) (N : Nat) : Prop := 5 ≤ N ∧ (q = true → 6 ≤ N)

theorem W_range {q : Bool} {N : Nat} (h : large q N) (t : Nat) (ht : t ≤ N) :
    0 ≤ W q N t ∧ W q N t ≤ 36 * ((t-1 : Nat) : Int) := by
  obtain ⟨h1,h2⟩ := h
  cases q <;> simp at h2 <;> simp only [W, Bool.false_eq_true, if_false, if_true] <;>
    (repeat' first | omega | split)

theorem W_large {N : Nat} (h : 7 ≤ N) (t : Nat) (_ht : 1 ≤ t) (ht' : t < N) :
    0 ≤ W true N t ∧ W true N t ≤ 144 ∧
    (t + 1 < N → W true N t ≤ 72) ∧ (4 ≤ t → 72 ≤ W true N t) := by
  simp only [W, if_true]; repeat' first | omega | split

theorem A_large {N : Nat} (h : 7 ≤ N) (j : Nat) (hj : j ≤ N) :
    0 ≤ A N j ∧ A N j ≤ 73 := by
  unfold A; split
  · omega
  · have f := W_large h j (by omega) (by omega)
    have g := W_large h (N-j) (by omega) (by omega)
    by_cases e : j = 1
    · subst j; simp [W, show ¬ N ≤ 2 by omega, show N ≠ 6 by omega, show ¬ N - 1 ≤ 3 by omega,
        show N-1 ≠ N by omega, show N-1+1 = N by omega]
    by_cases e' : N-j = 1
    · rw [e']
      have hx : W true N j = 144 := by simp only [W, if_true]; repeat' first | omega | split
      rw [hx, show W true N 1 = 0 by rfl]; decide
    have lo : 36 ≤ W true N j := by simp only [W, if_true]; repeat' first | omega | split
    have lo' : 36 ≤ W true N (N-j) := by simp only [W, if_true]; repeat' first | omega | split
    omega

theorem A_range {N : Nat} (h : 6 ≤ N) (j : Nat) (hj : j ≤ N) :
    0 ≤ A N j ∧ A N j ≤ 36 * ((N-1 : Nat) : Int) := by
  by_cases e : N = 6
  · subst N
    have : ∀ j ≤ 6, 0 ≤ A 6 j ∧ A 6 j ≤ 180 := by decide
    exact this j hj
  · have := A_large (by omega : 7 ≤ N) j hj; omega

theorem A_flip (N j : Nat) (h : j ≤ N) : A N (N-j) = A N j := by
  unfold A; rw [Nat.sub_sub_self h]; repeat' first | omega | split

theorem diagonal_ok {q : Bool} {N : Nat} (h : large q N) :
    Valid N true (diagonal q N) := by
  constructor
  · intro i j hi hj
    exact (W_range h _ (show min i j + min (N-i) (N-j) ≤ N by omega)).1
  · intro i j hi hj
    exact (W_range h _ (show min i j + min (N-i) (N-j) ≤ N by omega)).2
  · intro i j hi hj hd
    unfold diagonal
    congr 1
    simp [dist] at hd
    simp only [Bool.toNat_true]
    omega

theorem axial_ok {N : Nat} (h : 6 ≤ N) :
    Valid N false (axial N) := by
  constructor
  · exact fun _ j _ hj => (A_range h j hj).1
  · intro i j hi hj
    simp only [dist, Bool.false_eq_true, if_false, axial]
    rw [show i + (N-i) = N by omega]
    exact (A_range h j hj).2
  · intros; rfl

/-- The two rays belonging to one line. -/
def pair (k : Int) (a b : Nat) (o : Bool) : Int := cap k a o + cap k b o

def dp (q : Bool) (N a b : Nat) (o : Bool) : Int := pair (W q N (a+b)) a b o

def budget (q : Bool) (N i j : Nat) (o : Bool) : Int :=
  dp q N (min i j) (min (N-i) (N-j)) o +
  dp q N (min (N-i) j) (min i (N-j)) o +
  if q then pair (A N j) i (N-i) o + pair (A N i) j (N-j) o else 0

theorem pair_symm (k : Int) (a b : Nat) (o : Bool) :
    pair k a b o = pair k b a o := Int.add_comm _ _

theorem dp_symm (q : Bool) (N a b : Nat) (o : Bool) :
    dp q N a b o = dp q N b a o := by unfold dp; rw [Nat.add_comm a b, pair_symm]

theorem budget_swap (q : Bool) (N i j : Nat) (o : Bool) :
    budget q N i j o = budget q N j i o := by
  unfold budget
  rw [Nat.min_comm i j, Nat.min_comm (N-i) (N-j), Nat.min_comm (N-i) j,
      Nat.min_comm i (N-j), dp_symm q N (min j (N-i))]
  rw [Int.add_comm (pair (A N j) i (N-i) o)]

theorem budget_flip (q : Bool) (N i j : Nat) (o : Bool) (h : i ≤ N) :
    budget q N i j o = budget q N (N-i) j o := by
  unfold budget
  rw [Nat.sub_sub_self h, A_flip N i h, pair_symm (A N j) i (N-i), Int.add_comm (dp q N (min i j) _ o)]

theorem budget_canonical {q : Bool} {N i j : Nat} (h : i ≤ j) (h' : j+j ≤ N) (o : Bool) :
    budget q N i j o =
    dp q N i (N-j) o + dp q N j i o +
    if q then pair (A N j) i (N-i) o + pair (A N i) j (N-j) o else 0 := by
  unfold budget
  rw [Nat.min_eq_left h, Nat.min_eq_right (show N-j ≤ N-i by omega),
    Nat.min_eq_right (show j ≤ N-i by omega), Nat.min_eq_left (show i ≤ N-j by omega)]
end Border

namespace Border

theorem above_start {q : Bool} {N : Nat} (h : large q N) :
    (if q then 108 else 36 : Int) < W q N N := by
  obtain ⟨a,b⟩ := h
  cases q <;> simp at b <;> simp only [W, Bool.false_eq_true, if_false, if_true]
  all_goals repeat' first | omega | split

theorem bishop_weight {N t : Nat} (h : 5 ≤ N) (ht : 1 ≤ t) (hu : t < N) :
    72 < W false N t + W false N (N-t) := by
  simp only [W, Bool.false_eq_true, if_false]
  repeat' first | omega | split

theorem rim_empty {q : Bool} {N : Nat} (h : large q N)
    (j : Nat) (hj : j+j ≤ N) : budget q N 0 j false < 0 := by
  rw [budget_canonical (by omega) hj]
  obtain ⟨hN,hq⟩ := h
  have hN' : N ≠ 0 := by omega
  by_cases e : j = 0
  · subst j
    have hm := above_start (q:=q) (N:=N) ⟨hN,hq⟩
    cases q <;> simp [dp, pair, cap, hN', A, show W false N 0 = 0 by rfl,
      show W true N 0 = 0 by rfl] at * <;> omega
  cases q with
  | false =>
    have := bishop_weight hN (show 1 ≤ j by omega) (by omega)
    simp [dp, pair, cap, e, show ¬ N-j=0 by omega]
    omega
  | true =>
    simp [dp, pair, cap, e, A, hN', show ¬ N-j=0 by omega, show ¬ j=N by omega]
    omega

theorem hiCost (q : Bool) (N t : Nat) : W q N t ≤ 144 := by
  unfold W; repeat' first | omega | split

theorem rim_full {q : Bool} {N : Nat} (h : large q N)
    (j : Nat) (hj : j+j ≤ N) : budget q N 0 j true ≤ 0 := by
  rw [budget_canonical (by omega) hj]
  have hm := (W_range h (N-j) (by omega)).2
  have hn := (W_range h j (by omega)).2
  have hA : (if q then pair (A N j) 0 (N-0) true + pair (A N 0) j (N-j) true else 0) ≤ 0 := by
    split
    · next he =>
      obtain ⟨hN,hq⟩ := h
      have hu := (A_range (hq he) j (by omega)).2
      have e0 : A N 0 = 0 := by simp [A]
      rw [e0]; simp only [pair, cap, if_true]
      repeat' first | omega | split
    · omega
  simp only [dp, pair, Nat.zero_add, Nat.add_zero, cap, if_true] at *
  repeat' first | omega | split

/-- At positive distance the maximum charge falls to zero after a few steps. -/
theorem cap_bound {K : Int} {i : Nat} (hi : 0 < i) :
    cap K i true = max 0 (K+36-36*i) := by simp [cap, Nat.ne_of_gt hi]

theorem lower_B (N t : Nat) : W false N t ≤ 73 := by
  simp only [W, Bool.false_eq_true, if_false]
  repeat' first | omega | split

theorem B_small {N i j : Nat} (h : 5 ≤ N) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j+j ≤ N) :
    budget false N i j true < 144 := by
  rw [budget_canonical hij hj]
  have u (a b : Nat) (ha : 2 ≤ a) (hb : 3 ≤ b) :
      dp false N a b true ≤ 38 := by
    have := lower_B N (a+b)
    simp only [dp, pair, cap_bound (by omega : 0 < a), cap_bound (by omega : 0 < b)]
    omega
  by_cases e : i = 1
  · subst i
    simp only [dp, pair, Bool.false_eq_true, if_false, cap_bound (by omega : 0 < j),
      cap_bound (by omega : 0 < N-j), cap_bound (by decide : 0 < 1), W]
    repeat' first | omega | split
  · have hu := u i (N-j) (by omega) (by omega)
    have hv := lower_B N (j+i)
    have hw : dp false N j i true ≤ 74 := by
      simp only [dp, pair, cap_bound (by omega : 0 < i), cap_bound (by omega : 0 < j)]
      omega
    simp only [Bool.false_eq_true, if_false]
    omega
end Border

namespace Border

theorem far_zero {k : Int} {d : Nat} (h : k ≤ 144) (hd : 5 ≤ d) :
    cap k d true = 0 := by rw [cap_bound (by omega)]; omega

theorem Q_large {N i j : Nat} (hi : 1 ≤ i) (hij : i ≤ j) (hj : j+j ≤ N) (hj' : 4 ≤ j) :
    budget true N i j true < 288 := by
  have h : 7 ≤ N := by omega
  have ai := (A_large h i (by omega)).2
  have aj := (A_large h j (by omega)).2
  have h0 (a : Int) (d : Nat) (ha : a ≤ 73) (hd : 4 ≤ d) : cap a d true = 0 := by
    rw [cap_bound (by omega)]; omega
  rw [budget_canonical hij hj]
  simp only [if_true, dp, pair, h0 _ _ ai (by omega : 4 ≤ j),
    h0 _ _ aj (by omega : 4 ≤ N-i), h0 _ _ ai (by omega : 4 ≤ N-j)]
  by_cases hi' : 3 ≤ i
  · have a := hiCost true N (j+i)
    have b := hiCost true N (i+(N-j))
    simp only [cap_bound (by omega : 0 < j), cap_bound (by omega : 0 < i),
      cap_bound (by omega : 0 < N-j)]
    omega
  · have a := (W_large h (j+i) (by omega) (by omega)).2.2.1 (by omega)
    have b := (W_large h (i+(N-j)) (by omega) (by omega)).2.2.1 (by omega)
    simp only [cap_bound (by omega : 0 < j), cap_bound (by omega : 0 < i),
      cap_bound (by omega : 0 < N-j)]
    omega

theorem Q_stable {N i j : Nat} (h : 9 ≤ N) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ 3) :
    budget true N i j true = budget true 9 i j true := by
  have ws (t : Nat) (ht : t ≤ 6) : W true N t = W true 9 t := by
    simp only [W, if_true]; repeat' first | omega | split
  have wb (x y : Nat) (h1 : x ≤ y) (h2 : y ≤ 3) :
      W true N (x+(N-y)) = W true 9 (x+(9-y)) := by
    simp only [W, if_true]; repeat' first | omega | split
  have ha (x : Nat) (hx : 1 ≤ x) (hx' : x ≤ 3) : A N x = A 9 x := by
    have w := wb 0 x (by omega) hx'
    simp only [Nat.zero_add] at w
    unfold A
    rw [ws x (by omega), w]
    split <;> split <;> omega
  rw [budget_canonical hij (by omega), budget_canonical hij (by omega)]
  simp only [if_true, dp, pair, ha i hi (by omega), ha j (by omega) hj,
    ws (j+i) (by omega), wb i j hij hj]
  rw [far_zero (hiCost _ _ _) (by omega : 5 ≤ N-j),
      far_zero (hiCost _ _ _) (by omega : 5 ≤ 9-j)]
  have ax (x : Nat) (hx : x ≤ 3) : A 9 x ≤ 144 :=
    Int.le_trans (A_large (by decide : 7 ≤ 9) x (by omega)).2 (by decide)
  rw [far_zero (ax j hj) (by omega : 5 ≤ N-i), far_zero (ax j hj) (by omega : 5 ≤ 9-i),
    far_zero (ax i (by omega)) (by omega : 5 ≤ N-j),
    far_zero (ax i (by omega)) (by omega : 5 ≤ 9-j)]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem Q_finite (N : Nat) (hn : N ≤ 9) (h : 6 ≤ N) (i : Nat) (hi : i ≤ 3)
    (hii : 1 ≤ i) (j : Nat) (hj : j ≤ 3) (hij : i ≤ j) (hjj : j+j ≤ N) :
    budget true N i j true < 288 := by
  have test : ∀ N : Fin 10, ∀ i j : Fin 4, 6 ≤ N.val → 1 ≤ i.val → i.val ≤ j.val →
      j.val+j.val ≤ N.val → budget true N.val i.val j.val true < 288 := by decide
  exact test ⟨N, by omega⟩ ⟨i, by omega⟩ ⟨j, by omega⟩ h hii hij hjj

theorem Q_cost {N i j : Nat} (h : 6 ≤ N) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j+j ≤ N) :
    budget true N i j true < 288 := by
  by_cases hj' : 4 ≤ j
  · exact Q_large hi hij hj hj'
  by_cases hn : 9 ≤ N
  · rw [Q_stable hn hi hij (by omega)]
    exact Q_finite _ (by omega) (by omega) i (by omega) hi j (by omega) hij (by omega)
  exact Q_finite _ (by omega) h i (by omega) hi j (by omega) hij hj

end Border

namespace Border

def target (q : Bool) (N i j : Nat) : Int :=
  if border N i j then 0 else if q then 8 else 4

def goodAt (q : Bool) (N i j : Nat) (o : Bool) : Prop :=
    budget q N i j o ≤ 36 * target q N i j ∧
    (budget q N i j o = 36 * target q N i j → o = border N i j)

theorem goodAt_sorted {q : Bool} {N : Nat} (h : large q N) (i j : Nat) (o : Bool)
    (hi : i ≤ j) (hj : j+j ≤ N) : goodAt q N i j o := by
  have hp := h.1
  by_cases e : i = 0
  · subst i
    cases o with
    | false =>
      have := rim_empty h j hj
      simp [goodAt, target, border]; omega
    | true =>
      have := rim_full h j hj
      simp [goodAt, target, border]; omega
  have he : border N i j = false := by simp [border]; omega
  unfold goodAt target
  rw [he]
  cases o with
  | false =>
    rw [budget_canonical hi hj]
    cases q <;> simp [dp, pair, cap, e, show j ≠ 0 by omega, show N-i ≠ 0 by omega, show N-j ≠ 0 by omega]
  | true =>
    cases q with
    | false =>
      have := B_small hp (show 1 ≤ i by omega) hi hj
      simp; omega
    | true =>
      have := Q_cost (h.2 rfl) (show 1 ≤ i by omega) hi hj
      simp; omega

theorem border_swap (N i j : Nat) : border N i j = border N j i := by
  simp only [border]; apply decide_eq_decide.mpr; omega

theorem border_flip (N i j : Nat) (h : i ≤ N) : border N i j = border N (N-i) j := by
  simp only [border]; apply decide_eq_decide.mpr; omega

theorem goodAt_swap (q : Bool) (N i j : Nat) (o : Bool) :
    goodAt q N i j o ↔ goodAt q N j i o := by
  unfold goodAt target; rw [budget_swap q N i j, border_swap N i j]

theorem goodAt_flip (q : Bool) (N i j : Nat) (o : Bool) (h : i ≤ N) :
    goodAt q N i j o ↔ goodAt q N (N-i) j o := by
  unfold goodAt target; rw [budget_flip q N i j o h, border_flip N i j h]

theorem goodAt_all {q : Bool} {N : Nat} (h : large q N) (i j : Nat) (o : Bool)
    (hi : i ≤ N) (hj : j ≤ N) : goodAt q N i j o := by
  have a (x y : Nat) (hx : x+x ≤ N) (hy : y+y ≤ N) : goodAt q N x y o := by
    by_cases he : x ≤ y
    · exact goodAt_sorted h _ _ _ he hy
    · rw [goodAt_swap]
      exact goodAt_sorted h _ _ _ (by omega) hx
  have b (x y : Nat) (hx : x ≤ N) (hy : y+y ≤ N) : goodAt q N x y o := by
    by_cases he : x+x ≤ N
    · exact a x y he hy
    · rw [goodAt_flip q N x y o hx]
      exact a _ _ (by omega) hy
  rw [goodAt_swap]
  by_cases e : i+i ≤ N
  · exact b _ _ hj e
  rw [goodAt_swap, goodAt_flip q N i j o hi, goodAt_swap]
  exact b _ _ hj (by omega)

def accounting (q : Bool) (N : Nat) (b : Board) (i j : Nat) : Int :=
  four N (adjusted true (diagonal q N)) b i j +
  if q then cross N (adjusted false (axial N)) b i j else 0

theorem grid_accounting {q : Bool} {N : Nat} (h : large q N) (b : Board) :
    grid N (accounting q N b) = 36 * score q N b := by
  cases q with
  | false =>
    unfold accounting score
    simp only [Bool.false_eq_true, if_false, Int.add_zero, grid_four,
      adjusted_grid (diagonal_ok h)]
    omega
  | true =>
    unfold accounting score
    simp only [if_true, grid_add, grid_four, grid_cross, adjusted_grid (diagonal_ok h),
      adjusted_grid (axial_ok (h.2 rfl))]
    omega

theorem accounting_le {q : Bool} {N : Nat} (h : large q N) (b : Board)
    (i j : Nat) (hi : i ≤ N) (hj : j ≤ N) :
    accounting q N b i j ≤ budget q N i j (b i j) := by
  have hu : N-i ≤ N := by omega
  have hv : N-j ≤ N := by omega
  have vd := diagonal_ok h
  have d1 := adjusted_le vd b i j hi hj
  have d2 := adjusted_le vd (flipX N b) (N-i) j hu hj
  have d3 := adjusted_le vd (flipY N b) i (N-j) hi hv
  have d4 := adjusted_le vd (flipY N (flipX N b)) (N-i) (N-j) hu hv
  have eqX : flipX N b (N-i) j = b i j := by simp [flipX, Nat.sub_sub_self hi]
  have eqY : flipY N b i (N-j) = b i j := by simp [flipY, Nat.sub_sub_self hj]
  have eqZ : flipY N (flipX N b) (N-i) (N-j) = b i j := by
    simp [flipX, flipY, Nat.sub_sub_self hi, Nat.sub_sub_self hj]
  rw [eqX] at d2
  rw [eqY] at d3
  rw [eqZ] at d4
  have diagBound : four N (adjusted true (diagonal q N)) b i j ≤
      dp q N (min i j) (min (N-i) (N-j)) (b i j) +
      dp q N (min (N-i) j) (min i (N-j)) (b i j) := by
    simp only [dist, if_true, diagonal, Nat.sub_sub_self hi, Nat.sub_sub_self hj] at d1 d2 d3 d4
    rw [Nat.add_comm (min i (N-j)) (min (N-i) j)] at d3
    rw [Nat.add_comm (min (N-i) (N-j)) (min i j)] at d4
    unfold four dp pair
    omega
  unfold accounting budget
  apply Int.add_le_add diagBound
  split
  · next he =>
    have va := axial_ok (h.2 he)
    have a1 := adjusted_le va b i j hi hj
    have a2 := adjusted_le va (flipX N b) (N-i) j hu hj
    have a3 := adjusted_le va (swap b) j i hj hi
    have a4 := adjusted_le va (flipX N (swap b)) (N-j) i hv hi
    rw [eqX] at a2
    rw [show flipX N (swap b) (N-j) i = b i j by simp [flipX, swap, Nat.sub_sub_self hj]] at a4
    rw [show swap b j i = b i j by rfl] at a3
    simp only [dist, Bool.false_eq_true, if_false, axial] at a1 a2 a3 a4
    unfold cross pair
    omega
  · omega

end Border

namespace Border

def isBorder (N : Nat) (b : Board) : Prop :=
  ∀ i j, i ≤ N → j ≤ N → b i j = border N i j

theorem isBorder_swap {N : Nat} {b : Board} (h : isBorder N b) : isBorder N (swap b) := by
  intro i j hi hj; exact (h j i hj hi).trans (border_swap N j i)

theorem isBorder_flipX {N : Nat} {b : Board} (h : isBorder N b) : isBorder N (flipX N b) := by
  intro i j hi hj; exact (h (N-i) j (by omega) hj).trans (border_flip N i j hi).symm

theorem isBorder_flipY {N : Nat} {b : Board} (h : isBorder N b) : isBorder N (flipY N b) :=
  isBorder_swap (isBorder_flipX (isBorder_swap h))

theorem seen_border {N : Nat} {b : Board} (h : isBorder N b)
    (d : Bool) (i j : Nat) (hi : i ≤ N) (hj : j ≤ N) :
    (b i j || seen b d i j) = true := by
  induction i generalizing j with
  | zero => simp [h 0 j (by omega) hj, border]
  | succ i ih =>
    by_cases e : dist d (i+1) j = 0
    · cases d <;> simp [dist] at e
      have hj0 : j = 0 := by omega
      rw [h (i+1) j hi hj]; simp [border, hj0]
    · rw [seen_step b d (i+1) j (by omega)]
      have := ih (j-d.toNat) (by omega) (by omega)
      simp only [Nat.add_sub_cancel, this, Bool.or_true]

theorem incoming_border {N : Nat} {b : Board} (h : isBorder N b)
    (d : Bool) (i j : Nat) (hi : i ≤ N) (hj : j ≤ N) :
    incoming d b i j = if border N i j then 0 else 1 := by
  have e := seen_border h d i j hi hj
  unfold incoming
  rw [← h i j hi hj]
  cases ex : b i j <;> simp [ex] at e ⊢
  exact e

theorem grid_target {N : Nat} (hN : 1 ≤ N) (q : Bool) :
    grid N (target q N) =
    (if q then 8 else 4 : Int) * ((N - 1 : Nat) : Int)^2 := by
  have sumEdge (c : Int) : total (fun j => if j = 0 ∨ j = N then 0 else c) (N+1) =
      ((N-1 : Nat) : Int) * c := by
    cases N with
    | zero => omega
    | succ n =>
      rw [total_shift, tstep _ n]
      have he : total (fun i => if i+1 = 0 ∨ i+1 = n+1 then 0 else c) n =
          total (fun _ => c) n :=
        total_congr _ _ _ (fun i hi => by simp [show i ≠ n by omega])
      rw [he, total_const]
      simp
  have row (i : Nat) : total (target q N i) (N+1) =
      if i = 0 ∨ i = N then 0 else ((N-1 : Nat) : Int) * (if q then 8 else 4) := by
    by_cases he : i = 0 ∨ i = N
    · rw [if_pos he]
      have hu : target q N i = (fun _ => 0) := by
        funext j; simp only [target, border, decide_eq_true_eq]; split <;> omega
      rw [hu, total_const]; simp
    rw [if_neg he, ← sumEdge]
    apply total_congr
    intro j _
    simp only [target, border, decide_eq_true_eq]
    split <;> split <;> omega
  unfold grid
  simp only [row]
  rw [sumEdge, Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
  ac_rfl

theorem score_border {N : Nat} {b : Board} (h : isBorder N b) (q : Bool) :
    score q N b = grid N (target q N) := by
  have eq (d : Bool) (a : Board) (ha : isBorder N a) :
      grid N (incoming d a) = grid N (fun i j => if border N i j then 0 else 1) :=
    grid_congr N _ _ (fun i j hi hj => incoming_border ha d i j hi hj)
  have val : grid N (target q N) =
      (if q then 8 else 4 : Int) * grid N (fun i j => if border N i j then 0 else 1) := by
    rw [← grid_mul]
    apply grid_congr; intro i j _ _
    unfold target; split <;> simp
  rw [score, grid_four, eq _ b h, eq _ _ (isBorder_flipX h), eq _ _ (isBorder_flipY h),
    eq _ _ (isBorder_flipY (isBorder_flipX h)), val]
  cases q with
  | false => simp only [Bool.false_eq_true, if_false]; omega
  | true =>
    simp only [if_true, grid_cross, eq _ b h, eq _ _ (isBorder_flipX h),
      eq _ _ (isBorder_swap h), eq _ _ (isBorder_flipX (isBorder_swap h))]
    omega

/-- The optimum and the entire equality case. N is the last index, n = N+1. -/
theorem optimal {q : Bool} {N : Nat} (h : large q N) (b : Board) :
    score q N b ≤ (if q then 8 else 4 : Int) * ((N-1 : Nat) : Int)^2 ∧
    (score q N b = (if q then 8 else 4 : Int) * ((N-1 : Nat) : Int)^2 ↔ isBorder N b) := by
  have hN := h.1
  rw [← grid_target (by omega : 1 ≤ N)]
  let g := fun i j => 36 * target q N i j
  have hc : ∀ i j, i ≤ N → j ≤ N → accounting q N b i j ≤ g i j :=
    fun i j hi hj => Int.le_trans (accounting_le h b i j hi hj)
      (goodAt_all h i j (b i j) hi hj).1
  obtain ⟨h1,h2⟩ := grid_le N (accounting q N b) g hc
  have h3 : grid N g = 36 * grid N (target q N) := grid_mul N 36 (target q N)
  have h4 := grid_accounting h b
  refine ⟨by omega, ⟨?_, fun e => score_border e q⟩⟩
  intro e i j hi hj
  have he := h2 (by omega) i j hi hj
  have hs := goodAt_all h i j (b i j) hi hj
  have hb := accounting_le h b i j hi hj
  apply hs.2
  have hu := hs.1
  unfold g at he
  omega

/-- OEIS A278212 for every board of side at least six. -/
theorem bishops (n : Nat) (hn : 6 ≤ n) :
    score false (n-1) (border (n-1)) = 4 * ((n-2 : Nat) : Int)^2 ∧
    ∀ b : Board, score false (n-1) b ≤ 4 * ((n-2 : Nat) : Int)^2 ∧
      (score false (n-1) b = 4 * ((n-2 : Nat) : Int)^2 ↔ isBorder (n-1) b) := by
  have h : large false (n-1) := ⟨by omega, by simp⟩
  rw [show n-2 = n-1-1 by omega]
  exact ⟨(optimal h _).2.mpr (fun _ _ _ _ => rfl), optimal h⟩

/-- OEIS A275815 for every board of side at least seven. -/
theorem queens (n : Nat) (hn : 7 ≤ n) :
    score true (n-1) (border (n-1)) = 8 * ((n-2 : Nat) : Int)^2 ∧
    ∀ b : Board, score true (n-1) b ≤ 8 * ((n-2 : Nat) : Int)^2 ∧
      (score true (n-1) b = 8 * ((n-2 : Nat) : Int)^2 ↔ isBorder (n-1) b) := by
  have h : large true (n-1) := ⟨by omega, fun _ => by omega⟩
  rw [show n-2 = n-1-1 by omega]
  exact ⟨(optimal h _).2.mpr (fun _ _ _ _ => rfl), optimal h⟩

#print axioms bishops
#print axioms queens
end Border

namespace Border
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

theorem score_range (q : Bool) (N : Nat) (b : Board) (hN : N ≤ 5) : score q N b < 512 := by
  have one (d : Bool) (a : Board) (i j : Nat) : incoming d a i j ≤ 1 := by
    unfold incoming; split <;> omega
  have g (f : Grid) (h : ∀ i j, f i j ≤ 4) : grid N f ≤ 144 := by
    have hl := (grid_le N f (fun _ _ => 4) (fun i j _ _ => h i j)).1
    have he : grid N (fun _ _ => 4) ≤ 144 := by
      have : ∀ k ≤ 5, grid k (fun _ _ => 4) ≤ 144 := by decide
      exact this N hN
    omega
  have a := g (four N (incoming true) b) (fun i j => by
    unfold four
    have h := one true b i j
    have h1 := one true (flipX N b) (N-i) j
    have h2 := one true (flipY N b) i (N-j)
    have h3 := one true (flipY N (flipX N b)) (N-i) (N-j)
    omega)
  have c := g (cross N (incoming false) b) (fun i j => by
    unfold cross
    have h := one false b i j
    have h1 := one false (flipX N b) (N-i) j
    have h2 := one false (swap b) j i
    have h3 := one false (flipX N (swap b)) (N-j) i
    omega)
  unfold score
  split <;> omega

theorem lift_small (q : Bool) (N : Nat) (b : Board) (hN : N ≤ 5)
    (m : Nat) (h : BitVec.ofInt 9 (score q N b) ≤ BitVec.ofNat 9 m) :
    score q N b ≤ (m : Int) := by
  have hm := score_range q N b hN
  rw [BitVec.le_def, BitVec.toNat_ofInt, BitVec.toNat_ofNat] at h
  change (score q N b % 512).toNat ≤ m % 512 at h
  omega

def witness (N mask : Nat) : Board := fun i j => mask.testBit (i*(N+1)+j)

def IsBest (q : Bool) (N : Nat) (m : Int) : Prop :=
  (∃ b : Board, score q N b = m) ∧ ∀ b : Board, score q N b ≤ m

theorem of_if1 (a : Bool) : BitVec.ofInt 9 (if a then (1 : Int) else 0) =
    (if a then 1#9 else 0#9) := by cases a <;> rfl

-- Small-board results. Each witness is a binary encoding in row-major order.

theorem bishop1 : IsBest false 0 0 := by
  refine ⟨⟨witness 0 0, by decide⟩, ?_⟩
  intro b
  have h : BitVec.ofInt 9 (score false 0 b) ≤ 0#9 := by
    simp [score, grid, total, four, incoming, seen]
  exact lift_small false 0 b (by decide) 0 h

theorem bishop2 : IsBest false 1 2 := by
  refine ⟨⟨witness 1 12, by decide⟩, ?_⟩
  intro b
  have h : BitVec.ofInt 9 (score false 1 b) ≤ 2#9 := by
    simp only [BitVec.ofInt_add,score,grid,total,four,incoming,seen,flipX,flipY,Bool.false_eq_true,if_false,of_if1]
    simp
    bv_decide (config := { timeout := 120 })
  exact lift_small false 1 b (by decide) 2 h

theorem bishop3 : IsBest false 2 8 := by
  refine ⟨⟨witness 2 56, by decide⟩, ?_⟩
  intro b
  have h : BitVec.ofInt 9 (score false 2 b) ≤ 8#9 := by
    simp only [BitVec.ofInt_add,score,grid,total,four,incoming,seen,flipX,flipY,Bool.false_eq_true,if_false,of_if1]
    simp
    bv_decide (config := { timeout := 120 })
  exact lift_small false 2 b (by decide) 8 h

theorem bishop4 : IsBest false 3 20 := by
  refine ⟨⟨witness 3 39321, by decide⟩, ?_⟩
  intro b
  have h : BitVec.ofInt 9 (score false 3 b) ≤ 20#9 := by
    simp only [BitVec.ofInt_add,score,grid,total,four,incoming,seen,flipX,flipY,Bool.false_eq_true,if_false,of_if1]
    simp
    bv_decide (config := { timeout := 120 })
  exact lift_small false 3 b (by decide) 20 h

theorem bishop5 : IsBest false 4 38 := by
  refine ⟨⟨witness 4 28329649, by decide⟩, ?_⟩
  intro b
  have h : BitVec.ofInt 9 (score false 4 b) ≤ 38#9 := by
    simp only [BitVec.ofInt_add,score,grid,total,four,incoming,seen,flipX,flipY,Bool.false_eq_true,if_false,of_if1]
    simp
    bv_decide (config := { timeout := 120 })
  exact lift_small false 4 b (by decide) 38 h

theorem queen1 : IsBest true 0 0 := by
  refine ⟨⟨witness 0 0, by decide⟩, ?_⟩
  intro b
  have h : BitVec.ofInt 9 (score true 0 b) ≤ 0#9 := by
    simp [score, grid, total, four, incoming, seen, cross]
  exact lift_small true 0 b (by decide) 0 h

theorem queen2 : IsBest true 1 4 := by
  refine ⟨⟨witness 1 12, by decide⟩, ?_⟩
  intro b
  have h : BitVec.ofInt 9 (score true 1 b) ≤ 4#9 := by
    simp only [BitVec.ofInt_add,score,grid,total,four,cross,incoming,seen,flipX,flipY,swap,if_true,of_if1]
    simp
    bv_decide (config := { timeout := 120 })
  exact lift_small true 1 b (by decide) 4 h

theorem queen3 : IsBest true 2 17 := by
  refine ⟨⟨witness 2 396, by decide⟩, ?_⟩
  intro b
  have h : BitVec.ofInt 9 (score true 2 b) ≤ 17#9 := by
    simp only [BitVec.ofInt_add,score,grid,total,four,cross,incoming,seen,flipX,flipY,swap,if_true,of_if1]
    simp
    bv_decide (config := { timeout := 120 })
  exact lift_small true 2 b (by decide) 17 h

theorem queen4 : IsBest true 3 40 := by
  refine ⟨⟨witness 3 47124, by decide⟩, ?_⟩
  intro b
  have h : BitVec.ofInt 9 (score true 3 b) ≤ 40#9 := by
    simp only [BitVec.ofInt_add,score,grid,total,four,cross,incoming,seen,flipX,flipY,swap,if_true,of_if1]
    simp
    bv_decide (config := { timeout := 120 })
  exact lift_small true 3 b (by decide) 40 h

theorem queen5 : IsBest true 4 76 := by
  refine ⟨⟨witness 4 11064874, by decide⟩, ?_⟩
  intro b
  have h : BitVec.ofInt 9 (score true 4 b) ≤ 76#9 := by
    simp only [BitVec.ofInt_add,score,grid,total,four,cross,incoming,seen,flipX,flipY,swap,if_true,of_if1]
    simp
    bv_decide (config := { timeout := 120 })
  exact lift_small true 4 b (by decide) 76 h

end Border

namespace Border
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

def walk (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | k+1 => walk f k && f k

def same (N : Nat) (b : Board) : Bool :=
  walk (fun i => walk (fun j => b i j == border N i j) (N+1)) (N+1)

theorem walk_ok (f : Nat → Bool) (k : Nat) (h : walk f k = true) :
    ∀ i < k, f i = true := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [walk, Bool.and_eq_true] at h
    intro i hi
    by_cases e : i = k
    · subst i; exact h.2
    · exact ih h.1 i (by omega)

theorem same_ok (N : Nat) (b : Board) (h : same N b = true) : isBorder N b := by
  unfold same at h
  intro i j hi hj
  exact beq_iff_eq.mp (walk_ok _ _ (walk_ok _ _ h i (by omega)) j (by omega))

theorem of_ite (a : Bool) : BitVec.ofInt 9 (if a then (1 : Int) else 0) =
    (if a then 1#9 else 0#9) := by cases a <;> rfl

theorem six_search (b : Board) : BitVec.ofInt 9 (score true 5 b) ≤ 127#9 ∨ same 5 b = true := by
  simp only [BitVec.ofInt_add,score,grid,total,four,cross,incoming,seen,flipX,flipY,swap,if_true,of_ite,same,walk]
  simp [border]
  bv_decide (config := { timeout := 180 })

#print axioms six_search
end Border

namespace Border

/-- Maximum and unique maximizing configuration for all n ≥ 6. -/
theorem A275815 (n : Nat) (hn : 6 ≤ n) :
    score true (n-1) (border (n-1)) = 8 * ((n-2 : Nat) : Int)^2 ∧
    ∀ b : Board, score true (n-1) b ≤ 8 * ((n-2 : Nat) : Int)^2 ∧
      (score true (n-1) b = 8 * ((n-2 : Nat) : Int)^2 ↔ isBorder (n-1) b) := by
  by_cases e : n = 6
  · subst n
    have he (b : Board) (hb : isBorder 5 b) : score true 5 b = 128 := by
      rw [score_border hb true, grid_target (by decide : 1 ≤ 5) true]
      decide
    change score true 5 (border 5) = 128 ∧
      ∀ b : Board, score true 5 b ≤ 128 ∧ (score true 5 b = 128 ↔ isBorder 5 b)
    refine ⟨he _ (fun _ _ _ _ => rfl), ?_⟩
    intro b
    rcases six_search b with h|h
    · have hs := lift_small true 5 b (by decide) 127 h
      exact ⟨by omega, ⟨fun _ => by omega, he b⟩⟩
    · have hb := same_ok 5 b h
      rw [he b hb]
      exact ⟨Int.le_refl _, ⟨fun _ => hb, fun _ => rfl⟩⟩
  exact queens n (by omega)

/-- Peter Kagey's floor relation for every positive side length.
Both maxima are witnessed, so equality is not vacuous. -/
theorem A278212 (n : Nat) (hn : 1 ≤ n) :
    ∃ mB mQ : Int, IsBest false (n-1) mB ∧ IsBest true (n-1) mQ ∧ mB = mQ / 2 := by
  by_cases hx : 6 ≤ n
  · obtain ⟨b1,b2⟩ := bishops n hx
    obtain ⟨q1,q2⟩ := A275815 n hx
    exact ⟨_,_, ⟨⟨_, b1⟩, fun b => (b2 b).1⟩, ⟨⟨_, q1⟩, fun b => (q2 b).1⟩, by omega⟩
  have : n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,_,bishop1,queen1,by decide⟩
  · exact ⟨_,_,bishop2,queen2,by decide⟩
  · exact ⟨_,_,bishop3,queen3,by decide⟩
  · exact ⟨_,_,bishop4,queen4,by decide⟩
  · exact ⟨_,_,bishop5,queen5,by decide⟩

#print axioms A275815
#print axioms A278212

end Border
