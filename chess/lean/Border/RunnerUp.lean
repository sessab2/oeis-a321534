import BorderFull
/-!
# Two near-optimal queen placements

We remove (0,0), optionally putting a queen at (1,1) instead. Every empty
interior square keeps all eight approach directions except where the
opening leaves a diagonal exposed. We count those exceptions explicitly.
-/
namespace Border

def trial (N : Nat) (slide : Bool) (i j : Nat) : Bool :=
  if i = 0 ∧ j = 0 then false
  else if slide ∧ i = 1 ∧ j = 1 then true
  else border N i j

theorem seen_source (b : Board) (d : Bool) (i j a : Nat)
    (ha : 0 < a) (hi : a ≤ i) (hj : d = true → a ≤ j)
    (h : b (i-a) (if d then j-a else j) = true) : seen b d i j = true := by
  induction a generalizing i j with
  | zero => omega
  | succ a ih =>
    rw [seen_step b d i j (by cases d <;> simp [dist] at * <;> omega)]
    by_cases hz : a = 0
    · subst a; cases d <;> simp at h ⊢ <;> simp [h]
    have ht := ih (i-1) (j-d.toNat) (by omega) (by omega)
        (by intro hd; subst d; simp at *; omega)
        (by cases d <;> simp only [Bool.toNat, Bool.false_eq_true, if_false, if_true,
          Nat.sub_sub] at h ⊢ <;> simpa [Nat.add_comm] using h)
    simp [ht]

theorem seen_diag (N i : Nat) (hi : i ≤ N) :
    seen (trial N false) true i i = false := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have e : trial N false i i = false := by
      by_cases h : i = 0
      · simp [trial, h]
      simp [trial, border, h, show i ≠ N by omega]
    simp [seen, ih (by omega), e]

theorem seen_trial {N i j : Nat} (s : Bool) (hi : 0 < i) (hj : 0 < j)
    (ui : i < N) (uj : j < N) (e : i ≠ j ∨ s = true ∧ i ≠ 1) :
    seen (trial N s) true i j = true := by
  by_cases h : i = j
  · subst j
    have hs : s = true := by simp at e; exact e.1
    have h1 : i ≠ 1 := by simp at e; exact e.2
    apply seen_source _ _ _ _ (i-1) (by omega) (by omega) (by omega)
    simp [trial, hs, show i-(i-1) = 1 by omega]
  apply seen_source _ _ _ _ (min i j) (by omega) (by omega) (by omega)
  simp only [trial, border, if_true]
  split
  · omega
  split
  · rfl
  simp only [decide_eq_true_eq]; omega

def delta (N : Nat) (s : Bool) (i : Nat) : Int :=
  if i = 0 then 3 else if i = N then 0 else if s then (if i = 1 then -8 else 0) else -1

def cell (N : Nat) (b : Board) (i j : Nat) : Int :=
  four N (incoming true) b i j + cross N (incoming false) b i j

theorem cell_occ {N i j : Nat} {b : Board} (hi : i ≤ N) (hj : j ≤ N)
    (h : b i j = true) : cell N b i j = 0 := by
  simp [cell, four, cross, incoming, flipX, flipY, swap,
    Nat.sub_sub_self hi, Nat.sub_sub_self hj, h]

theorem cell_corner {N : Nat} (h : 2 ≤ N) (s : Bool) :
    cell N (trial N s) 0 0 = 3 := by
  let b := trial N s
  have h1 : seen (flipY N (flipX N b)) true N N = true := by
    apply seen_source _ _ _ _ N (by omega) (by omega) (by omega)
    simp [flipY, flipX, b, trial, border, show N ≠ 0 by omega, show N ≠ 1 by omega]
  have h2 : seen (flipX N b) false N 0 = true := by
    apply seen_source _ _ _ _ N (by omega) (by omega) (by simp)
    simp [flipX, b, trial, border, show N ≠ 0 by omega, show N ≠ 1 by omega]
  have h3 : seen (flipX N (swap b)) false N 0 = true := by
    apply seen_source _ _ _ _ N (by omega) (by omega) (by simp)
    simp [flipX, swap, b, trial, border, show N ≠ 0 by omega]
  have h4 : seen (flipX N b) true N 0 = false := seen_zero _ _ _ _ (by simp [dist])
  have h5 : ∀ d b j, seen b d 0 j = false := fun _ _ _ => rfl
  change cell N b 0 0 = 3
  simp only [cell, four, cross, incoming, Nat.sub_zero, h1, h2, h3, h4, h5]
  simp [flipX, flipY, swap, b, trial]


theorem trial_edge {N i j : Nat} (s : Bool)
    (h : i = 0 ∨ i = N ∨ j = 0 ∨ j = N) (h' : i ≠ 0 ∨ j ≠ 0) :
    trial N s i j = true := by
  unfold trial
  split
  · omega
  split
  · rfl
  exact decide_eq_true h

theorem inside_cell {N i j : Nat} (s : Bool) (hi : 0 < i) (hj : 0 < j)
    (ui : i < N) (uj : j < N) (e : trial N s i j = false) :
    cell N (trial N s) i j = 7 + (if seen (trial N s) true i j then 1 else 0) := by
  let b := trial N s
  have a1 : seen b false i j = true := by
    apply seen_source _ _ _ _ i hi (by omega) (by simp)
    simp only [Bool.false_eq_true, if_false]
    exact trial_edge _ (by omega) (by omega)
  have a2 : seen (flipX N b) false (N-i) j = true := by
    apply seen_source _ _ _ _ (N-i) (by omega) (by omega) (by simp)
    simp only [flipX, Bool.false_eq_true, if_false]
    exact trial_edge _ (by omega) (by omega)
  have a3 : seen (swap b) false j i = true := by
    apply seen_source _ _ _ _ j hj (by omega) (by simp)
    simp only [swap, Bool.false_eq_true, if_false]
    exact trial_edge _ (by omega) (by omega)
  have a4 : seen (flipX N (swap b)) false (N-j) i = true := by
    apply seen_source _ _ _ _ (N-j) (by omega) (by omega) (by simp)
    simp only [flipX, swap, Bool.false_eq_true, if_false]
    exact trial_edge _ (by omega) (by omega)
  have d2 : seen (flipX N b) true (N-i) j = true := by
    apply seen_source _ _ _ _ (min (N-i) j) (by omega) (by omega) (by omega)
    simp only [flipX, if_true]
    exact trial_edge _ (by omega) (by omega)
  have d3 : seen (flipY N b) true i (N-j) = true := by
    apply seen_source _ _ _ _ (min i (N-j)) (by omega) (by omega) (by omega)
    simp only [flipY, if_true]
    exact trial_edge _ (by omega) (by omega)
  have d4 : seen (flipY N (flipX N b)) true (N-i) (N-j) = true := by
    apply seen_source _ _ _ _ (min (N-i) (N-j)) (by omega) (by omega) (by omega)
    simp only [flipY, flipX, if_true]
    exact trial_edge _ (by omega) (by omega)
  change cell N b i j = 7 + (if seen b true i j then 1 else 0)
  simp only [cell, four, cross, incoming, a1, a2, a3, a4, d2, d3, d4]
  simp [flipY, flipX, swap, b, e, Nat.sub_sub_self (Nat.le_of_lt ui), Nat.sub_sub_self (Nat.le_of_lt uj)]
  omega

theorem trial_cell {N i j : Nat} (s : Bool) (h : 2 ≤ N) (hi : i ≤ N) (hj : j ≤ N) :
    cell N (trial N s) i j = target true N i j + if i = j then delta N s i else 0 := by
  by_cases he : i = 0 ∨ i = N ∨ j = 0 ∨ j = N
  · have hb : border N i j = true := decide_eq_true he
    simp only [target, hb, if_true]
    by_cases hz : i = 0 ∧ j = 0
    · obtain ⟨rfl,rfl⟩ := hz; simp [cell_corner h, delta]
    rw [cell_occ hi hj (trial_edge s he (by omega))]
    unfold delta
    repeat' first | omega | split
  have hb : border N i j = false := decide_eq_false he
  simp only [target, hb, Bool.false_eq_true, if_true, if_false]
  by_cases hs : s = true ∧ i = 1 ∧ j = 1
  · obtain ⟨rfl,rfl,rfl⟩ := hs
    rw [cell_occ hi hj (show trial N true 1 1 = true by simp [trial])]
    simp [delta, show 1 ≠ N by omega]
  have hu : trial N s i j = false := by
    simp [trial, hb, hs, show i ≠ 0 by omega]
  rw [inside_cell s (by omega) (by omega) (by omega) (by omega) hu]
  by_cases hv : i ≠ j ∨ s = true ∧ i ≠ 1
  · rw [seen_trial s (by omega) (by omega) (by omega) (by omega) hv]
    rcases hv with hn | ⟨rfl,h1⟩
    · simp [hn]
    simp [delta, h1, show i ≠ 0 by omega]
  have e : i = j := by omega
  have f : s = false := by cases s <;> simp_all <;> omega
  subst j; subst s
  simp [seen_diag N i hi, delta, show i ≠ 0 by omega, show i ≠ N by omega]


theorem total_one (i k : Nat) (v : Int) :
    total (fun j => if i = j then v else 0) k = if i < k then v else 0 := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    rw [tstep, ih]
    repeat' first | omega | split

theorem total_delta (N : Nat) (s : Bool) (h : 2 ≤ N) :
    total (delta N s) (N+1) = if s then -5 else 4 - (N : Int) := by
  cases N with
  | zero => omega
  | succ n =>
    rw [tstep, total_shift]
    have e : total (fun i => delta (n+1) s (i+1)) n =
        total (fun i => if s then (if 0 = i then -8 else 0) else -1) n := by
      apply total_congr
      intro i hi
      simp [delta, show i ≠ n by omega, eq_comm]
    rw [e]
    cases s
    · simp [delta, total_const]; omega
    simp [delta, total_one, show 0 < n by omega]

theorem trial_score (N : Nat) (h : 2 ≤ N) (s : Bool) :
    score true N (trial N s) = 8 * ((N-1 : Nat) : Int)^2 +
      if s then -5 else 4 - (N : Int) := by
  have ht : score true N (trial N s) = grid N (cell N (trial N s)) := by
    unfold cell score; rw [grid_add]; rfl
  have h1 : grid N (fun i j => if i = j then delta N s i else 0) =
      total (delta N s) (N+1) := by
    apply total_congr
    intro i hi
    simp only [total_one, if_pos hi]
  rw [ht, grid_congr N _ _ (fun i j hi hj => trial_cell s h hi hj), grid_add, h1,
    total_delta N s h, grid_target (show 1 ≤ N by omega)]
  rfl

/-- Both constructions work for every n ≥ 6. Choose the better one. -/
theorem runner_attained (n : Nat) (hn : 6 ≤ n) :
    ∃ b : Board, score true (n-1) b = 8 * ((n-2 : Nat) : Int)^2 - min (n-5 : Nat) 5 := by
  refine ⟨trial (n-1) (decide (10 ≤ n)), ?_⟩
  rw [trial_score _ (by omega), show n-1-1 = n-2 by omega]
  simp only [decide_eq_true_eq]
  split <;> omega


/-!
Use the largest admissible credits on a board with no interior queens.
For a board with interior queens we instead use fixed credits chosen to
control the cost of each interior piece. All credits are in 36ths of a move.
-/
namespace Gap

def W (z : Bool) (N t : Nat) : Int :=
  if z then 36 * ((t-1 : Nat) : Int) else
  if t = 2 then 16 else if t+4 = N then 32 else if t+3 = N then 64
  else if t+2 = N then 96 else if t+1 = N then 144 else if t = N then 108 else 0

def A (z : Bool) (N j : Nat) : Int :=
  if j = 0 ∨ j = N then 0 else
  if z then 36 * ((N-1 : Nat) : Int)
  else 180 - W z N j - W z N (N-j)

def validOrder (z : Bool) (N : Nat) : Prop := 5 ≤ N ∧ (z = false → 11 ≤ N)

theorem W_range {z : Bool} {N : Nat} (h : validOrder z N) (t : Nat) (_ht : t ≤ N) :
    0 ≤ W z N t ∧ W z N t ≤ 36 * ((t-1 : Nat) : Int) := by
  obtain ⟨h1,h2⟩ := h
  cases z <;> simp at h2 <;> simp only [W, Bool.false_eq_true, if_false, if_true] <;>
    (repeat' first | omega | split)

theorem A_range {z : Bool} {N : Nat} (h : validOrder z N) (j : Nat) (hj : j ≤ N) :
    0 ≤ A z N j ∧ A z N j ≤ 36 * ((N-1 : Nat) : Int) := by
  obtain ⟨h1,h2⟩ := h
  cases z <;> simp at h2 <;> simp only [A, W, Bool.false_eq_true, if_false, if_true] <;>
    (repeat' first | omega | split)

def diagonal (q : Bool) (N : Nat) : Grid := fun i j =>
  W q N (min i j + min (N-i) (N-j))

def axial (q : Bool) (N : Nat) : Grid := fun _ j => A q N j

theorem A_flip (q : Bool) (N j : Nat) (h : j ≤ N) : A q N (N-j) = A q N j := by
  unfold A; rw [Nat.sub_sub_self h]; repeat' first | omega | split

theorem diagonal_ok {q : Bool} {N : Nat} (h : validOrder q N) :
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

theorem axial_ok {q : Bool} {N : Nat} (h : validOrder q N) :
    Valid N false (axial q N) := by
  constructor
  · exact fun _ j _ hj => (A_range h j hj).1
  · intro i j hi hj
    simp only [dist, Bool.false_eq_true, if_false, axial]
    rw [show i + (N-i) = N by omega]
    exact (A_range h j hj).2
  · intros; rfl

def dp (q : Bool) (N a b : Nat) (o : Bool) : Int := pair (W q N (a+b)) a b o

def budget (q : Bool) (N i j : Nat) (o : Bool) : Int :=
  dp q N (min i j) (min (N-i) (N-j)) o +
  dp q N (min (N-i) j) (min i (N-j)) o +
  (pair (A q N j) i (N-i) o + pair (A q N i) j (N-j) o)

theorem dp_symm (q : Bool) (N a b : Nat) (o : Bool) :
    dp q N a b o = dp q N b a o := by unfold dp; rw [Nat.add_comm a b, pair_symm]

theorem budget_swap (q : Bool) (N i j : Nat) (o : Bool) :
    budget q N i j o = budget q N j i o := by
  unfold budget
  rw [Nat.min_comm i j, Nat.min_comm (N-i) (N-j), Nat.min_comm (N-i) j,
      Nat.min_comm i (N-j), dp_symm q N (min j (N-i))]
  rw [Int.add_comm (pair (A q N j) i (N-i) o)]

theorem budget_flip (q : Bool) (N i j : Nat) (o : Bool) (h : i ≤ N) :
    budget q N i j o = budget q N (N-i) j o := by
  unfold budget
  rw [Nat.sub_sub_self h, A_flip q N i h, pair_symm (A q N j) i (N-i), Int.add_comm (dp q N (min i j) _ o)]

theorem budget_canonical {q : Bool} {N i j : Nat} (h : i ≤ j) (h' : j+j ≤ N) (o : Bool) :
    budget q N i j o =
    dp q N i (N-j) o + dp q N j i o +
    (pair (A q N j) i (N-i) o + pair (A q N i) j (N-j) o) := by
  unfold budget
  rw [Nat.min_eq_left h, Nat.min_eq_right (show N-j ≤ N-i by omega),
    Nat.min_eq_right (show j ≤ N-i by omega), Nat.min_eq_left (show i ≤ N-j by omega)]
def accounting (q : Bool) (N : Nat) (b : Board) (i j : Nat) : Int :=
  four N (adjusted true (diagonal q N)) b i j +
  cross N (adjusted false (axial q N)) b i j

theorem grid_accounting {q : Bool} {N : Nat} (h : validOrder q N) (b : Board) :
    grid N (accounting q N b) = 36 * score true N b := by
    unfold accounting score
    simp only [if_true, grid_add, grid_four, grid_cross, adjusted_grid (diagonal_ok h),
      adjusted_grid (axial_ok h)]
    omega

theorem accounting_le {q : Bool} {N : Nat} (h : validOrder q N) (b : Board)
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
  · have va := axial_ok h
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

theorem rim_full {q : Bool} {N : Nat} (h : validOrder q N)
    (j : Nat) (hj : j+j ≤ N) : budget q N 0 j true ≤ 0 := by
  rw [budget_canonical (by omega) hj]
  have hm := (W_range h (N-j) (by omega)).2
  have hn := (W_range h j (by omega)).2
  have hA : (pair (A q N j) 0 (N-0) true + pair (A q N 0) j (N-j) true) ≤ 0 := by
      have hu := (A_range h j (by omega)).2
      have e0 : A q N 0 = 0 := by simp [A]
      rw [e0]; simp only [pair, cap, if_true]
      repeat' first | omega | split
  simp only [dp, pair, Nat.zero_add, Nat.add_zero, cap, if_true] at *
  repeat' first | omega | split


theorem axial_max (N t : Nat) : A false N t ≤ 180 := by
  have g (x : Nat) : 0 ≤ W false N x := by
    unfold W; repeat' first | omega | split
  have := g t
  have := g (N-t)
  simp only [A, Bool.false_eq_true, if_false]; split <;> omega

theorem diag_max (N t : Nat) : W false N t ≤ 144 := by
  simp only [W, Bool.false_eq_true, if_false]; repeat' first | omega | split

theorem deep {N i j : Nat} (hi : 1 ≤ i) (hij : i ≤ j) (hj : j+j ≤ N) (hj' : 6 ≤ j) :
    budget false N i j true ≤ 212 := by
  have d (t : Nat) (h1 : 7 ≤ t) (h2 : t + 6 ≤ N + i) :
      W false N t + 36 ≤ 36 * (i : Int) := by
    simp only [W, Bool.false_eq_true, if_false]
    repeat' first | omega | split
  have d1 := d (i+(N-j)) (by omega) (by omega)
  have d2 := d (j+i) (by omega) (by omega)
  have ai := axial_max N i
  have aj := axial_max N j
  rw [budget_canonical hij hj]
  simp only [dp, pair, cap_bound (by omega : 0 < j), cap_bound (by omega : 0 < i),
    cap_bound (by omega : 0 < N-j), cap_bound (by omega : 0 < N-i)]
  omega

theorem small_stable {N i j : Nat} (h : 15 ≤ N) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ 5) :
    budget false N i j true = budget false 15 i j true := by
  have ws (t : Nat) (ht : t ≤ 10) : W false N t = W false 15 t := by
    simp only [W, Bool.false_eq_true, if_false]; repeat' first | omega | split
  have wb (x y : Nat) (h1 : x ≤ y) (h2 : y ≤ 5) :
      W false N (x+(N-y)) = W false 15 (x+(15-y)) := by
    simp only [W, Bool.false_eq_true, if_false]; repeat' first | omega | split
  have ha (x : Nat) (hx : 1 ≤ x) (hx' : x ≤ 5) : A false N x = A false 15 x := by
    have w := wb 0 x (by omega) hx'
    simp only [Nat.zero_add] at w
    unfold A
    rw [ws x (by omega), w]
    simp only [Bool.false_eq_true, if_false]; split <;> split <;> omega
  have za {x t : Nat} (ht : 6 ≤ t) : cap (A false 15 x) t true = 0 := by
    have := axial_max 15 x
    rw [cap_bound (by omega)]; omega
  rw [budget_canonical hij (by omega), budget_canonical hij (by omega)]
  simp only [dp, pair, ha i hi (by omega), ha j (by omega) hj,
    ws (j+i) (by omega), wb i j hij hj]
  rw [far_zero (diag_max _ _) (by omega : 5 ≤ N-j),
      far_zero (diag_max _ _) (by omega : 5 ≤ 15-j),
      za (by omega : 6 ≤ N-i), za (by omega : 6 ≤ 15-i),
      za (by omega : 6 ≤ N-j), za (by omega : 6 ≤ 15-j)]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem piece {N i j : Nat} (h : 11 ≤ N) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j+j ≤ N) :
    budget false N i j true ≤ 212 := by
  by_cases hj' : 6 ≤ j
  · exact deep hi hij hj hj'
  have test : ∀ n : Fin 16, ∀ a b : Fin 6, 11 ≤ n.val → 1 ≤ a.val → a.val ≤ b.val →
      budget false n.val a.val b.val true ≤ 212 := by decide
  by_cases hn : 15 ≤ N
  · rw [small_stable hn hi hij (by omega)]
    exact test ⟨15, by decide⟩ ⟨i, by omega⟩ ⟨j, by omega⟩ (by decide) hi hij
  exact test ⟨N, by omega⟩ ⟨i, by omega⟩ ⟨j, by omega⟩ h hi hij

def hole (edge o : Bool) : Int := if edge && !o then 1 else 0
def inner (edge o : Bool) : Int := if !edge && o then 1 else 0

def toll (z : Bool) (N : Nat) (edge o : Bool) : Int :=
  36 * (if edge then 0 else 8 : Int) -
    if z then 36 * ((N : Int) - 4) * hole edge o else 76 * inner edge o

def resultAt (z : Bool) (N i j : Nat) (o : Bool) : Prop :=
  (z = true → border N i j = false → o = false) →
    budget z N i j o ≤ toll z N (border N i j) o

theorem resultAt_sorted {z : Bool} {N : Nat} (h : validOrder z N) (i j : Nat) (o : Bool)
    (hi : i ≤ j) (hj : j+j ≤ N) : resultAt z N i j o := by
  have hn := h.1
  intro he
  by_cases e : i = 0
  · subst i
    cases o with
    | true =>
      have := rim_full h j hj
      cases z <;> simp [toll, hole, inner, border] <;> omega
    | false =>
      rw [budget_canonical (by omega) hj]
      have ne : N ≠ 0 := by omega
      by_cases hz : j = 0
      · subst j
        cases z
        · have hl := h.2 rfl
          have ew : W false N N = 108 := by simp only [W, Bool.false_eq_true, if_false, if_true]; repeat' first | omega | split
          have ex : W false N 0 = 0 := by unfold W; repeat' first | omega | split
          simp [toll, inner, border, dp, pair, cap, A, ne, ew, ex]
        · simp [toll, hole, border, dp, pair, cap, A, W, ne]; omega
      cases z <;> simp [toll, hole, inner, border, dp, pair, cap, A, ne, hz,
          show N-j ≠ 0 by omega, show j ≠ N by omega]
      all_goals first | omega | simp [W]; omega
  have hb : border N i j = false := by simp [border]; omega
  rw [hb]
  cases o with
  | false =>
    rw [budget_canonical hi hj]
    cases z <;> simp [toll, hole, inner, dp, pair, cap, e, show j ≠ 0 by omega,
      show N-i ≠ 0 by omega, show N-j ≠ 0 by omega]
  | true =>
    cases z
    · have := piece (h.2 rfl) (by omega : 1 ≤ i) hi hj
      simp [toll, inner]; omega
    · exact absurd (he rfl hb) (by decide)

theorem resultAt_swap (q : Bool) (N i j : Nat) (o : Bool) :
    resultAt q N i j o ↔ resultAt q N j i o := by
  unfold resultAt; rw [budget_swap q N i j, border_swap N i j]

theorem resultAt_flip (q : Bool) (N i j : Nat) (o : Bool) (h : i ≤ N) :
    resultAt q N i j o ↔ resultAt q N (N-i) j o := by
  unfold resultAt; rw [budget_flip q N i j o h, border_flip N i j h]

theorem resultAt_all {q : Bool} {N : Nat} (h : validOrder q N) (i j : Nat) (o : Bool)
    (hi : i ≤ N) (hj : j ≤ N) : resultAt q N i j o := by
  have a (x y : Nat) (hx : x+x ≤ N) (hy : y+y ≤ N) : resultAt q N x y o := by
    by_cases he : x ≤ y
    · exact resultAt_sorted h _ _ _ he hy
    · rw [resultAt_swap]
      exact resultAt_sorted h _ _ _ (by omega) hx
  have b (x y : Nat) (hx : x ≤ N) (hy : y+y ≤ N) : resultAt q N x y o := by
    by_cases he : x+x ≤ N
    · exact a x y he hy
    · rw [resultAt_flip q N x y o hx]
      exact a _ _ (by omega) hy
  rw [resultAt_swap]
  by_cases e : i+i ≤ N
  · exact b _ _ hj e
  rw [resultAt_swap, resultAt_flip q N i j o hi, resultAt_swap]
  exact b _ _ hj (by omega)


def inside (N : Nat) (b : Board) : Int :=
  grid N (fun i j => inner (border N i j) (b i j))

def holes (N : Nat) (b : Board) : Int :=
  grid N (fun i j => hole (border N i j) (b i j))

theorem zero_test {N : Nat} (f : Grid) (h : ∀ i j, 0 ≤ f i j) :
    0 ≤ grid N f ∧ (grid N f = 0 → ∀ i j, i ≤ N → j ≤ N → f i j = 0) := by
  have hz : grid N (fun _ _ => 0) = 0 := by simp [grid, total_const]
  obtain ⟨hl, he⟩ := grid_le N (fun _ _ => 0) f (fun i j _ _ => h i j)
  rw [hz] at hl he
  exact ⟨hl, fun ht i j hi hj => (he ht.symm i j hi hj).symm⟩

theorem board_bound {N : Nat} {z : Bool} (h : validOrder z N) (b : Board)
    (h0 : z = true → inside N b = 0) :
    36 * score true N b ≤ 36 * (8 * ((N-1 : Nat) : Int)^2) -
      if z then 36 * ((N : Int) - 4) * holes N b else 76 * inside N b := by
  have hc (i j : Nat) (hi : i ≤ N) (hj : j ≤ N) :
      accounting z N b i j ≤ toll z N (border N i j) (b i j) := by
    apply Int.le_trans (accounting_le h b i j hi hj)
    apply resultAt_all h i j (b i j) hi hj
    intro e he
    have hz := (zero_test (N:=N) (fun x y => inner (border N x y) (b x y))
      (by intros; simp only [inner]; split <;> omega)).2 (h0 e) i j hi hj
    cases ha : b i j <;> simp [inner, he, ha] at hz ⊢
  have hu := (grid_le N (accounting z N b) (fun i j => toll z N (border N i j) (b i j)) hc).1
  rw [grid_accounting h b] at hu
  have ht := grid_target (show 1 ≤ N by have := h.1; omega) true
  unfold target at ht; simp only [if_true] at ht
  cases z <;> simp only [toll, if_true, Bool.false_eq_true, if_false, grid_sub, grid_mul, ht]
      at hu <;> exact hu

/-- A board supported on the border loses at least n−5 per vacancy. -/
theorem no_interior {N : Nat} (h : 5 ≤ N) (b : Board)
    (h0 : inside N b = 0) (hb : ¬isBorder N b) :
    score true N b ≤ 8 * ((N-1 : Nat) : Int)^2 - ((N : Int)-4) := by
  have ht : 1 ≤ holes N b := by
    obtain ⟨hn,he⟩ := zero_test (N:=N) (fun x y => hole (border N x y) (b x y))
      (by intros; simp only [hole]; split <;> omega)
    change 0 ≤ holes N b at hn
    by_cases hs : holes N b = 0
    · exfalso
      apply hb
      intro i j hi hj
      have hz := (zero_test (N:=N) (fun x y => inner (border N x y) (b x y))
        (by intros; simp only [inner]; split <;> omega)).2 h0 i j hi hj
      have hh := he hs i j hi hj
      cases ha : b i j <;> cases hc : border N i j <;>
        simp [inner, hole, hc, ha] at hz hh ⊢
    omega
  have hu := board_bound (z:=true) ⟨h,by simp⟩ b (fun _ => h0)
  simp only [if_true] at hu
  have hl := Int.mul_le_mul_of_nonneg_left ht (show 0 ≤ 36 * ((N : Int)-4) by omega)
  omega

/-- At least two interior queens cost five moves for n ≥ 12. -/
theorem many_interior {N : Nat} (h : 11 ≤ N) (b : Board)
    (h2 : 2 ≤ inside N b) :
    score true N b ≤ 8 * ((N-1 : Nat) : Int)^2 - 5 := by
  have hu := board_bound (z:=false) ⟨by omega,fun _ => h⟩ b (by simp)
  simp only [Bool.false_eq_true, if_false] at hu
  omega

end Gap

#print axioms trial_score
#print axioms runner_attained
#print axioms Gap.no_interior
#print axioms Gap.many_interior
end Border
