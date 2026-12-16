import RunnerUp
/-!
# A single interior queen

Choose the line credits after locating the unique interior queen (x,y).
An internal row or column through it receives zero, and the others receive
five moves. A diagonal through the queen also receives zero, except on the
two main diagonals where we always allocate three moves. Other diagonals
receive the largest admissible credit. This choice protects each hole on the
border and bounds the total charge at the unique interior queen by three.
-/
namespace Border
/-- Both the single-queen proof and the finite certificates can assign a
different credit to each ray. The total remains 36 times the ordinary score. -/
theorem grid_eight {N : Nat} {a b c d e f g h : Grid}
    (ha : Valid N true a) (hb : Valid N true b) (hc : Valid N true c) (hd : Valid N true d)
    (he : Valid N false e) (hf : Valid N false f) (hg : Valid N false g) (hh : Valid N false h)
    (B : Board) :
    grid N (fun i j =>
      adjusted true a B i j + adjusted true b (flipX N B) (N-i) j +
      adjusted true c (flipY N B) i (N-j) +
      adjusted true d (flipY N (flipX N B)) (N-i) (N-j) +
      (adjusted false e B i j + adjusted false f (flipX N B) (N-i) j +
       adjusted false g (swap B) j i + adjusted false h (flipX N (swap B)) (N-j) i)) =
      36 * score true N B := by
  have flip1 (f : Grid) : grid N (fun i j => f (N-i) j) = grid N f := by
    exact reverseRow f N
  have flip2 (f : Grid) : grid N (fun i j => f i (N-j)) = grid N f := by
    simp only [grid, total_reverse]
  have flip3 (f : Grid) : grid N (fun i j => f (N-i) (N-j)) = grid N f := by
    simp only [grid, total_reverse, reverseRow]
  have swap1 (f : Grid) : grid N (fun i j => f j i) = grid N f := by
    exact (total_swap f _ _).symm
  have swap2 (f : Grid) : grid N (fun i j => f (N-j) i) = grid N f :=
    (swap1 (fun i j => f (N-i) j)).trans (flip1 f)
  simp only [score, grid_add, if_true, grid_four, grid_cross]
  rw [flip1 (adjusted true b _), flip2 (adjusted true c _), flip3 (adjusted true d _),
    flip1 (adjusted false f _), swap1 (adjusted false g _), swap2 (adjusted false h _)]
  rw [adjusted_grid ha, adjusted_grid hb, adjusted_grid hc, adjusted_grid hd,
    adjusted_grid he, adjusted_grid hf, adjusted_grid hg, adjusted_grid hh]
  omega

namespace Single

def D (N x y : Nat) : Grid := fun i j =>
  if i = j then 108 else if i+y = j+x then 0 else
  36 * ((min i j + min (N-i) (N-j) - 1 : Nat) : Int)

def A (N y j : Nat) : Int := if j = 0 ∨ j = N ∨ j = y then 0 else 180

def axial (N y : Nat) : Grid := fun _ j => A N y j

theorem diag_ok {N : Nat} (h : 7 ≤ N) (x y : Nat) : Valid N true (D N x y) := by
  constructor
  · intros; simp only [D]; repeat' first | omega | split
  · intros; simp only [D, dist, if_true]; repeat' first | omega | split
  · intro i j hi hj hd
    simp [dist] at hd
    simp only [D, Bool.toNat_true]; repeat' first | omega | split

theorem ax_ok {N : Nat} (h : 7 ≤ N) (y : Nat) : Valid N false (axial N y) := by
  constructor
  · intros; simp only [axial, A]; split <;> omega
  · intros; simp only [axial, A, dist, Bool.false_eq_true, if_false]; split <;> omega
  · intros; rfl

theorem Dswap (N x y i j : Nat) : D N x y i j = D N y x j i := by
  unfold D; rw [Nat.min_comm i j, Nat.min_comm (N-i) (N-j)]
  repeat' first | omega | split

theorem Dflip {N : Nat} (x y i j : Nat) (hx : x ≤ N) (hy : y ≤ N)
    (hi : i ≤ N) (hj : j ≤ N) :
    D N (N-x) (N-y) (N-i) (N-j) = D N x y i j := by
  unfold D
  rw [Nat.sub_sub_self hi, Nat.sub_sub_self hj, Nat.add_comm (min (N-i) (N-j))]
  repeat' first | omega | split

def budget (N x y i j : Nat) (o : Bool) : Int :=
  pair (D N x y i j) (min i j) (min (N-i) (N-j)) o +
  pair (D N (N-x) y (N-i) j) (min (N-i) j) (min i (N-j)) o +
  (pair (A N y j) i (N-i) o + pair (A N x i) j (N-j) o)

theorem bswap {N : Nat} (x y i j : Nat) (hx : x ≤ N) (hy : y ≤ N)
    (hi : i ≤ N) (hj : j ≤ N) (o : Bool) : budget N x y i j o = budget N y x j i o := by
  have hd := Dflip (N-x) y (N-i) j (by omega) hy (by omega) hj
  rw [Nat.sub_sub_self hx, Nat.sub_sub_self hi] at hd
  unfold budget
  rw [Dswap N x y i j, ← hd, Dswap N x (N-y) i (N-j),
    Nat.min_comm i j, Nat.min_comm (N-i) (N-j), Nat.min_comm (N-i) j, Nat.min_comm i (N-j),
    pair_symm _ (min j (N-i)), Int.add_comm (pair (A N y j) i (N-i) o)]

theorem bflip {N : Nat} (x y i j : Nat) (hx : x ≤ N) (hi : i ≤ N) (o : Bool) :
    budget N x y i j o = budget N (N-x) y (N-i) j o := by
  have ha : A N (N-x) (N-i) = A N x i := by unfold A; split <;> split <;> omega
  unfold budget
  rw [Nat.sub_sub_self hx, Nat.sub_sub_self hi, ha, pair_symm _ i (N-i),
    Int.add_comm (pair (D N x y i j) _ _ o)]

def accounting (N x y : Nat) (b : Board) (i j : Nat) : Int :=
  adjusted true (D N x y) b i j +
  adjusted true (D N (N-x) y) (flipX N b) (N-i) j +
  adjusted true (D N x (N-y)) (flipY N b) i (N-j) +
  adjusted true (D N (N-x) (N-y)) (flipY N (flipX N b)) (N-i) (N-j) +
  (adjusted false (axial N y) b i j +
   adjusted false (axial N y) (flipX N b) (N-i) j +
   adjusted false (axial N x) (swap b) j i +
   adjusted false (axial N x) (flipX N (swap b)) (N-j) i)

theorem grid_accounting {N : Nat} (h : 7 ≤ N) (x y : Nat) (b : Board) :
    grid N (accounting N x y b) = 36 * score true N b :=
  grid_eight (diag_ok h x y) (diag_ok h (N-x) y) (diag_ok h x (N-y))
    (diag_ok h (N-x) (N-y)) (ax_ok h y) (ax_ok h y) (ax_ok h x) (ax_ok h x) b

theorem accounting_le {N : Nat} (h : 7 ≤ N) (x y : Nat) (hx : x ≤ N) (hy : y ≤ N) (b : Board)
    (i j : Nat) (hi : i ≤ N) (hj : j ≤ N) :
    accounting N x y b i j ≤ budget N x y i j (b i j) := by
  have hu : N-i ≤ N := by omega
  have hv : N-j ≤ N := by omega
  have d1 := adjusted_le (diag_ok h x y) b i j hi hj
  have d2 := adjusted_le (diag_ok h (N-x) y) (flipX N b) (N-i) j hu hj
  have d3 := adjusted_le (diag_ok h x (N-y)) (flipY N b) i (N-j) hi hv
  have d4 := adjusted_le (diag_ok h (N-x) (N-y)) (flipY N (flipX N b)) (N-i) (N-j) hu hv
  simp only [flipX, flipY, Nat.sub_sub_self hi, Nat.sub_sub_self hj] at d2 d3 d4
  have hd := Dflip (N-x) y (N-i) j (by omega) hy (by omega) hj
  rw [Nat.sub_sub_self hx, Nat.sub_sub_self hi] at hd
  rw [hd] at d3
  rw [Dflip x y i j hx hy hi hj] at d4
  simp only [dist, if_true] at d1 d2 d3 d4
  unfold accounting budget pair
  have a1 := adjusted_le (ax_ok h y) b i j hi hj
  have a2 := adjusted_le (ax_ok h y) (flipX N b) (N-i) j hu hj
  have a3 := adjusted_le (ax_ok h x) (swap b) j i hj hi
  have a4 := adjusted_le (ax_ok h x) (flipX N (swap b)) (N-j) i hv hi
  simp only [flipX, swap, Nat.sub_sub_self hi, Nat.sub_sub_self hj] at a2 a3 a4
  simp only [dist, Bool.false_eq_true, if_false, axial] at a1 a2 a3 a4
  omega

theorem rim {N : Nat} (h : 7 ≤ N) (x y : Nat) (hx : 0 < x) (hx' : x < N)
    (j : Nat) (hj : j ≤ N) (o : Bool) : budget N x y 0 j o ≤ 0 := by
  have d1 := (diag_ok h x y).high 0 j (by omega) hj
  have d2 := (diag_ok h (N-x) y).high N j (by omega) hj
  have a := (ax_ok h y).high 0 j (by omega) hj
  have ne : N ≠ 0 := by omega
  simp only [dist, Bool.false_eq_true, if_true, if_false, axial,
    Nat.zero_min, Nat.sub_zero, Nat.sub_self, Nat.zero_add,
    Nat.add_zero, Nat.min_eq_right hj, Nat.min_eq_right (show N-j ≤ N by omega)] at d1 d2 a
  have az : A N x 0 = 0 := by simp [A]
  simp only [budget, az, Nat.zero_min, Nat.sub_zero, Nat.min_eq_right hj,
    Nat.min_eq_right (show N-j ≤ N by omega), pair, cap]
  cases o
  · simp only [Bool.false_eq_true, if_true, if_false]
    have k1 : 0 ≤ D N x y 0 j := (diag_ok h x y).low 0 j (by omega) hj
    have k2 : 0 ≤ D N (N-x) y N j := (diag_ok h (N-x) y).low N j (by omega) hj
    by_cases hz : j = 0
    · subst j
      have g : D N x y 0 0 = 108 := rfl
      simp [ne, g, A]; omega
    by_cases he : j = N
    · subst j
      have g : D N (N-x) y N N = 108 := by simp [D]
      simp [ne, g, A]; omega
    have hu : N-j ≠ 0 := by omega
    simp only [if_neg hz, if_neg hu, if_neg ne, A]
    by_cases heq : j = y
    · have e1 : D N x y 0 j = 36 * ((N-j-1 : Nat) : Int) := by
        simp only [D, Nat.zero_min, Nat.sub_zero, Nat.zero_add,
          Nat.min_eq_right (show N-j ≤ N by omega)]
        repeat' first | omega | split
      have e2 : D N (N-x) y N j = 36 * ((j-1 : Nat) : Int) := by
        simp only [D, Nat.min_eq_right hj, Nat.sub_self, Nat.zero_min, Nat.add_zero]
        repeat' first | omega | split
      split <;> omega
    split <;> omega
  · simp only [if_true]
    repeat' first | omega | split

theorem piece {N : Nat} (h : 7 ≤ N) (x y : Nat) (hx : 0 < x) (hx' : x < N)
    (hy : 0 < y) (hy' : y < N) : budget N x y x y true ≤ 108 := by
  have ax : A N x x = 0 := by simp [A]
  have ay : A N y y = 0 := by simp [A]
  simp only [budget, pair, ax, ay, D,
    cap_bound (by omega : 0 < x), cap_bound (by omega : 0 < y),
    cap_bound (by omega : 0 < N-x), cap_bound (by omega : 0 < N-y),
    cap_bound (by omega : 0 < min x y), cap_bound (by omega : 0 < min (N-x) (N-y)),
    cap_bound (by omega : 0 < min (N-x) y), cap_bound (by omega : 0 < min x (N-y))]
  repeat' first | omega | split

theorem locate {N : Nat} (b : Board) (hk : Gap.inside N b = 1) :
    ∃ x y, 0 < x ∧ x < N ∧ 0 < y ∧ y < N ∧
      ∀ i j, i ≤ N → j ≤ N → border N i j = false → b i j = true → i = x ∧ j = y := by
  let f : Grid := fun i j => Gap.inner (border N i j) (b i j)
  change grid N f = 1 at hk
  have point : ∃ i j, i ≤ N ∧ j ≤ N ∧ f i j ≠ 0 := by
    apply Classical.byContradiction
    intro hn
    have hz : grid N f = grid N (fun _ _ => 0) := by
      apply grid_congr
      intro i j hi hj
      exact Classical.byContradiction (fun hu => hn ⟨i,j,hi,hj,hu⟩)
    simp [grid, total_const] at hz
    unfold grid at hk
    omega
  obtain ⟨x,y,hx,hy,hxy⟩ := point
  have h1 : f x y = 1 ∧ border N x y = false := by
    cases e : border N x y <;> cases g : b x y <;> simp [f, Gap.inner, e, g] at hxy ⊢
  have he := h1.2
  simp [border] at he
  refine ⟨x,y,by omega,by omega,by omega,by omega,?_⟩
  let g : Grid := fun i j => if x = i then (if y = j then 1 else 0) else 0
  have hg : grid N g = 1 := by
    have hs (i : Nat) : total (g i) (N+1) = if x = i then 1 else 0 := by
      by_cases hi : x = i
      · simp [g, hi, total_one, show y < N+1 by omega]
      simp [g, hi, total_const]
    simp [grid, hs, total_one, show x < N+1 by omega]
  have hf (i j : Nat) (_ : i ≤ N) (_ : j ≤ N) : g i j ≤ f i j := by
    by_cases e : x = i ∧ y = j
    · obtain ⟨rfl,rfl⟩ := e; simp [g, h1.1]
    have hn : 0 ≤ f i j := by simp only [f, Gap.inner]; split <;> omega
    unfold g; split <;> try split
    all_goals omega
  intro i j hi hj hb hu
  have eq := (grid_le N g f hf).2 (hg.trans hk.symm) i j hi hj
  simp [f, Gap.inner, hb, hu, g] at eq
  omega

theorem many_side {N : Nat} (h : 7 ≤ N) (x y i j : Nat)
    (hx : 0 < x) (hx' : x < N) (hy : 0 < y) (hy' : y < N)
    (hi : i ≤ N) (hj : j ≤ N) (hb : border N i j = true) (o : Bool) :
    budget N x y i j o ≤ 0 := by
  have both (u v p r : Nat) (hu : 0 < u) (hu' : u < N) (hr : r ≤ N)
      (hp : p = 0 ∨ p = N) : budget N u v p r o ≤ 0 := by
    rcases hp with he | he
    · subst p; exact rim h u v hu hu' r hr o
    · subst p
      rw [bflip u v N r (by omega) (by omega), Nat.sub_self]
      exact rim h (N-u) v (by omega) (by omega) r hr o
  simp [border] at hb
  by_cases he : i = 0 ∨ i = N
  · exact both x y i j hx hx' hj he
  rw [bswap x y i j (by omega) (by omega) hi hj]
  exact both y x j i hy hy' hi (by omega)

theorem one_interior {N : Nat} (h : 7 ≤ N) (b : Board) (hk : Gap.inside N b = 1) :
    score true N b ≤ 8 * ((N-1 : Nat) : Int)^2 - 5 := by
  obtain ⟨x,y,hx,hx',hy,hy',loc⟩ := locate b hk
  have hc (i j : Nat) (hi : i ≤ N) (hj : j ≤ N) :
      accounting N x y b i j ≤
      36 * target true N i j - 180 * Gap.inner (border N i j) (b i j) := by
    apply Int.le_trans (accounting_le h x y (by omega) (by omega) b i j hi hj)
    cases hb : border N i j with
    | true =>
      simp [target, hb, Gap.inner]
      exact many_side h x y i j hx hx' hy hy' hi hj hb _
    | false =>
      cases hu : b i j with
      | true =>
        obtain ⟨rfl,rfl⟩ := loc i j hi hj hb hu
        simp [target, hb, Gap.inner]
        exact piece h _ _ hx hx' hy hy'
      | false =>
        simp [target, hb, Gap.inner]
        simp [border] at hb
        have he (a d : Nat) (ha : a ≠ 0) (hd : d ≠ 0) (K : Int) :
            pair K a d false = 72 := by simp [pair, cap, ha, hd]
        unfold budget
        rw [he _ _ (by omega) (by omega), he _ _ (by omega) (by omega),
          he _ _ (by omega) (by omega), he _ _ (by omega) (by omega)]
        decide
  have hs := (grid_le N _ _ hc).1
  unfold Gap.inside at hk
  rw [grid_accounting h, grid_sub, grid_mul, grid_mul, grid_target (show 1 ≤ N by omega), hk] at hs
  simp only [if_true] at hs
  omega

end Single

/-- The exhibited value occurs. The only score above it is the maximum. -/
def runnerUp (n : Nat) : Prop :=
  (∃ b : Board, score true (n-1) b = 8 * ((n-2 : Nat) : Int)^2 - min (n-5 : Nat) 5) ∧
  score true (n-1) (border (n-1)) = 8 * ((n-2 : Nat) : Int)^2 ∧
  ∀ b : Board, ¬isBorder (n-1) b →
    score true (n-1) b ≤ 8 * ((n-2 : Nat) : Int)^2 - min (n-5 : Nat) 5

theorem runnerUp_large (n : Nat) (hn : 12 ≤ n) : runnerUp n := by
  refine ⟨runner_attained n (by omega), (queens n (by omega)).1, ?_⟩
  intro b hb
  have hk : 0 ≤ Gap.inside (n-1) b := by
    exact (Gap.zero_test _ (by intros; simp only [Gap.inner]; split <;> omega)).1
  rw [show n-2 = n-1-1 by omega, show min (n-5) 5 = 5 by omega]
  by_cases hz : Gap.inside (n-1) b = 0
  · have := Gap.no_interior (N:=n-1) (by omega) b hz hb
    omega
  by_cases hu : Gap.inside (n-1) b = 1
  · exact Single.one_interior (by omega) b hu
  exact Gap.many_interior (by omega) b (by omega)

theorem runnerUp_six : runnerUp 6 := by
  refine ⟨runner_attained _ (by decide), (A275815 _ (by decide)).1, ?_⟩
  intro b hb
  obtain ⟨hl,he⟩ := (A275815 6 (by decide)).2 b
  have hn := mt he.mp hb
  omega

#print axioms Single.one_interior
#print axioms runnerUp_large
#print axioms runnerUp_six
end Border
