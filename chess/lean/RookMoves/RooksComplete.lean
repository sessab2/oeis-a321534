import Std

/-!
# Maximum moves of friendly rooks

A standalone Lean 4.24.0 proof for OEIS A278211. Rows and columns start at
zero. In an order n board, set N = n - 2. Then there are N interior lines
in each orientation and each line uses the coordinates 0 through N + 1.

A move is counted by its destination and the direction it comes from.
In each direction the only possible source is the nearest rook.
-/
namespace RookMoves

abbrev Line := Nat → Bool
abbrev Grid := Nat → Line

/-! ## Elementary finite summation over 0, ..., n-1 -/

def total : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => total n f + f n

theorem total_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) :
    total n f = total n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total, total, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem total_le {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i ≤ g i) :
    total n f ≤ total n g := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [total, total]
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h n (by omega))

theorem total_add (n : Nat) (f g : Nat → Nat) :
    total n (fun i => f i + g i) = total n f + total n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [total, ih]
    omega

theorem total_const (n m : Nat) : total n (fun _ => m) = n * m := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, ih, Nat.succ_mul]

theorem total_head (n : Nat) (f : Nat → Nat) :
    total (n+1) f = f 0 + total n (fun i => f (i+1)) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total, ih]
    simp only [total]
    omega

theorem total_flip (n : Nat) (f : Nat → Nat) :
    total n (fun i => f (n-1-i)) = total n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total_head]
    conv => rhs; rw [total]
    have e : total n (fun i => f (n+1-1-(i+1))) =
        total n (fun i => f (n-1-i)) := by
      apply total_congr
      intro i _
      congr 1
      omega
    rw [e, ih]
    simp [Nat.add_comm]

theorem total_swap (n m : Nat) (f : Nat → Nat → Nat) :
    total n (fun i => total m (f i)) =
    total m (fun j => total n (fun i => f i j)) := by
  induction n with
  | zero => simp [total, total_const]
  | succ n ih =>
    rw [total, ih, ← total_add]
    rfl

/-! ## Rook moves on a line -/

/-- True when a rook in this line precedes the destination. -/
def seen (l : Line) : Nat → Bool
  | 0 => false
  | i+1 => seen l i || l i

def bit (b : Bool) : Nat := if b then 1 else 0
def hole (b : Bool) : Nat := if b then 0 else 1
def incoming (prior occupied : Bool) : Nat := if prior && !occupied then 1 else 0
def reach (l : Line) (i : Nat) : Nat := incoming (seen l i) (l i)

/-- The rook moves in the increasing direction to a vacant square,
without crossing any other rook. -/
def Legal (l : Line) (x y : Nat) : Prop :=
  x < y ∧ l x = true ∧ l y = false ∧ ∀ i, x < i → i < y → l i = false

theorem seen_iff (l : Line) (y : Nat) :
    seen l y = true ↔
      ∃ x, x < y ∧ l x = true ∧ ∀ i, x < i → i < y → l i = false := by
  induction y with
  | zero => simp [seen]
  | succ y ih =>
    rw [seen, Bool.or_eq_true_iff, ih]
    constructor
    · rintro (h|h)
      · by_cases e : l y = true
        · exact ⟨y, by omega, e, fun i h1 h2 => by omega⟩
        obtain ⟨x, hx, occ, H⟩ := h
        refine ⟨x, by omega, occ, ?_⟩
        intro i h1 h2
        by_cases hi : i = y
        · subst i
          simpa using e
        · exact H i h1 (by omega)
      · exact ⟨y, by omega, h, fun i h1 h2 => by omega⟩
    · rintro ⟨x, hx, occ, H⟩
      by_cases e : x = y
      · exact Or.inr (e ▸ occ)
      · exact Or.inl ⟨x, by omega, occ, fun i h1 h2 => H i h1 (by omega)⟩

theorem reach_iff (l : Line) (y : Nat) : reach l y = 1 ↔ ∃ x, Legal l x y := by
  have hh : reach l y = 1 ↔ seen l y = true ∧ l y = false := by
    unfold reach incoming
    cases seen l y <;> cases l y <;> decide
  rw [hh, seen_iff]
  constructor
  · rintro ⟨⟨x,hx,bx,H⟩,e⟩
    exact ⟨x,hx,bx,e,H⟩
  · rintro ⟨x,hx,bx,e,H⟩
    exact ⟨⟨x,hx,bx,H⟩,e⟩

theorem source_unique {l : Line} {x z y : Nat} (h : Legal l x y) (g : Legal l z y) :
    x = z := by
  obtain ⟨hx, bx, _, H⟩ := h
  obtain ⟨hz, bz, _, G⟩ := g
  by_cases e : x < z
  · rw [H z e hz] at bz
    contradiction
  by_cases f : z < x
  · rw [G x f hx] at bx
    contradiction
  omega

/-- The interior total excludes both endpoints. -/
def mid (N : Nat) (f : Nat → Nat) : Nat := total N (fun i => f (i+1))

/-- This reversal need only agree on indices from 0 to N+1. -/
def rev (N : Nat) (l : Line) : Line := fun x => l (N+1-x)

/-- The first square can never receive a move from the left. -/
def along (N : Nat) (l : Line) : Nat := mid N (reach l) + reach l (N+1)

def lineMoves (N : Nat) (l : Line) : Nat := along N l + along N (rev N l)

/-- Horizontal moves, then vertical moves. -/
def horizontal (N : Nat) (b : Grid) : Nat := lineMoves N (b 0) +
  lineMoves N (b (N+1)) + mid N (fun x => lineMoves N (b x))

def tr (b : Grid) : Grid := fun i j => b j i
def moves (N : Nat) (b : Grid) : Nat := horizontal N b + horizontal N (tr b)

theorem along_as_total (N : Nat) (l : Line) : along N l = total (N+2) (reach l) := by
  rw [total, total_head, along, mid]
  have h : reach l 0 = 0 := by simp [reach, incoming, seen]
  rw [h, Nat.zero_add]


theorem mid_congr {N : Nat} {f g : Nat → Nat}
    (h : ∀ x, 1 ≤ x → x ≤ N → f x = g x) : mid N f = mid N g := by
  apply total_congr
  intro i hi
  exact h (i+1) (by omega) (by omega)

theorem mid_le {N : Nat} {f g : Nat → Nat}
    (h : ∀ x, 1 ≤ x → x ≤ N → f x ≤ g x) : mid N f ≤ mid N g := by
  apply total_le
  intro i hi
  exact h (i+1) (by omega) (by omega)

theorem mid_add (N : Nat) (f g : Nat → Nat) :
    mid N (fun i => f i + g i) = mid N f + mid N g := total_add N _ _

theorem mid_const (N m : Nat) :
    mid N (fun _ => m) = N * m := total_const N m

theorem mid_flip (N : Nat) (f : Nat → Nat) :
    mid N (fun i => f (N+1-i)) = mid N f := by
  unfold mid
  conv => rhs; rw [← total_flip]
  apply total_congr
  intro i hi
  simp only
  congr 1
  omega

theorem mid_swap (N : Nat) (f : Nat → Nat → Nat) :
    mid N (fun x => mid N (f x)) = mid N (fun y => mid N (fun x => f x y)) :=
  total_swap N N (fun i j => f (i+1) (j+1))

theorem mid_step (N : Nat) (f : Nat → Nat) :
    mid (N+1) f = mid N f + f (N+1) := rfl

theorem bit_hole (b : Bool) : bit b + hole b = 1 := by cases b <;> rfl

theorem reach_le (l : Line) (x : Nat) : reach l x ≤ hole (l x) := by
  unfold reach
  cases seen l x <;> cases l x <;> decide

theorem first_one (l : Line) (x : Nat) (hx : 0 < x)
    (first : l 0 = true) (free : l x = false) : reach l x = 1 := by
  have h : ∀ i, seen l (i+1) = true := by
    intro i
    induction i with
    | zero => simp [seen, first]
    | succ i ih => rw [seen, ih]; rfl
  cases x with
  | zero => omega
  | succ i => simp [reach, h, free, incoming]

/-! ## Internal lines

The shortfall from a vacant endpoint is charged to its first rook.
The induction keeps a remaining allowance while no rook has appeared.
-/

def charge (a x : Nat) (b : Bool) : Nat := if b then a+2-x else 0

theorem potential (l : Line) (a t : Nat) :
    mid t (reach l) + mid t (fun x => bit (l x)) + (a+1) * hole (l 0)
    ≤ t + mid t (fun x => charge a x (l x)) + (a+1-t)*hole (seen l (t+1)) := by
  induction t with
  | zero => simp [mid, total, seen]
  | succ t ih =>
    rw [mid_step, mid_step, mid_step]
    have step :
        reach l (t+1) + bit (l (t+1)) + (a+1-t)*hole (seen l (t+1))
        ≤ 1 + charge a (t+1) (l (t+1)) + (a+1-(t+1))*hole (seen l (t+1+1)) := by
      rw [show seen l (t+1+1) = (seen l (t+1) || l (t+1)) by rfl] -- recurrence only at the new endpoint
      unfold reach
      cases seen l (t+1) <;> cases l (t+1) <;>
        simp [incoming, bit, hole, charge] <;> omega
    omega

theorem along_bound (N a : Nat) (l : Line) (h : a+1 ≤ N) :
    along N l + mid N (fun x => bit (l x)) + (a+1)*hole (l 0) ≤
      N + hole (l (N+1)) + mid N (fun x => charge a x (l x)) := by
  have P := potential l a N
  rw [Nat.sub_eq_zero_of_le h, Nat.zero_mul] at P
  have r := reach_le l (N+1)
  unfold along
  omega

def cost (N a x : Nat) (b : Bool) : Nat := charge a x b + charge a (N+1-x) b

theorem internal (N a : Nat) (l : Line) (h : a+1 ≤ N) :
    lineMoves N l + a * hole (l 0) + a * hole (l (N+1)) +
      mid N (fun x => bit (l x)) + mid N (fun x => bit (l x)) ≤
    2*N + mid N (fun x => cost N a x (l x)) := by
  have p := along_bound N a l h
  have q := along_bound N a (rev N l) h
  have flipBits :
      mid N (fun x => bit (rev N l x)) = mid N (fun x => bit (l x)) :=
    mid_flip N (fun x => bit (l x))
  have flipCharges :
      mid N (fun x => charge a x (rev N l x)) =
      mid N (fun x => charge a (N+1-x) (l x)) := by
    rw [← mid_flip N (fun x => charge a x (rev N l x))]
    apply mid_congr
    intro x _ hx
    simp only [rev, show N+1-(N+1-x)=x by omega]
  rw [flipBits, flipCharges] at q
  simp only [show rev N l 0 = l (N+1) by rfl, show rev N l (N+1) = l 0 by simp [rev],
    Nat.add_mul, Nat.one_mul] at p q
  unfold lineMoves cost
  rw [mid_add]
  omega


/-! ## Moves along the four outer sides -/

def weight (N x : Nat) : Nat := if x = 1 ∨ x = N then 1 else 2

theorem sideDirection (N : Nat) (l : Line) (h : 1 ≤ N) :
    along N l + hole (l 0) + hole (l 1) ≤
      mid N (fun x => hole (l x)) + hole (l (N+1)) + 1 := by
  have h1 : ∀ n, 1 ≤ n →
      mid n (reach l) + hole (l 0) + hole (l 1) ≤
      mid n (fun x => hole (l x)) + 1 := by
    intro n
    induction n with
    | zero => omega
    | succ n ih =>
      intro hn
      rw [mid_step, mid_step]
      cases n with
      | zero =>
        simp only [mid, total, reach, seen, Bool.false_or]
        cases l 0 <;> cases l 1 <;> decide
      | succ n =>
        have e := ih (by omega)
        have f := reach_le l (n+1+1)
        omega
  have e := h1 N h
  have f := reach_le l (N+1)
  unfold along
  omega

theorem weight_total (N : Nat) (f : Nat → Nat) (h : 2 ≤ N) :
    mid N (fun x => weight N x * f x) + f 1 + f N =
      mid N f + mid N f := by
  obtain ⟨m, rfl⟩ : ∃ m, N=m+2 := ⟨N-2, by omega⟩
  have e : total m (fun i => weight (m+2) (i+1+1) * f (i+1+1)) =
      total m (fun i => f (i+1+1)) + total m (fun i => f (i+1+1)) := by
    rw [← total_add]
    apply total_congr
    intro i hi
    have H : weight (m+2) (i+1+1) = 2 := by unfold weight; split <;> omega
    rw [H, Nat.two_mul]
  rw [mid_step, mid_step (m+1) f]
  unfold mid
  rw [total_head, total_head (f := fun i => f (i+1))]
  simp only
  rw [e, show weight (m+2) 1 = 1 by simp [weight],
    show weight (m+2) (m+1+1) = 1 by simp [weight],
    Nat.one_mul, Nat.one_mul, show 0+1=1 by rfl, show m+1+1=m+2 by rfl]
  omega

def bill (N : Nat) (l : Line) := mid N (fun x => weight N x * hole (l x))

theorem side (N : Nat) (l : Line) (h : 2 ≤ N) :
    lineMoves N l ≤ 2 + bill N l := by
  have p := sideDirection N l (by omega)
  have q := sideDirection N (rev N l) (by omega)
  have e : mid N (fun x => hole (rev N l x)) = mid N (fun x => hole (l x)) :=
    mid_flip N (fun x => hole (l x))
  rw [e, show rev N l 0 = l (N+1) by rfl, show rev N l 1 = l N by simp [rev],
    show rev N l (N+1) = l 0 by simp [rev]] at q
  have w := weight_total N (fun i => hole (l i)) h
  unfold lineMoves bill
  simp only at w
  omega

/-! ## Combining the line estimates -/

theorem cost_le {N x y : Nat} (hn : 5 ≤ N) (hx : 1 ≤ x) (hx' : x ≤ N)
    (hy : 1 ≤ y) (hy' : y ≤ N) (b : Bool) :
    cost N (weight N y) x b + cost N (weight N x) y b ≤
      bit b + bit b + (bit b + bit b) := by
  cases b with
  | false => simp [cost, charge, bit]
  | true =>
    simp [cost, charge, bit, weight]
    split <;> split <;> omega

def used (N : Nat) (b : Grid) : Nat :=
  mid N (fun x => mid N (fun y => bit (b x y) + bit (b x y)))

def charged (N : Nat) (b : Grid) : Nat :=
  mid N (fun x => mid N (fun y => cost N (weight N x) y (b x y)))

theorem charges (N : Nat) (hn : 5 ≤ N) (b : Grid) :
    charged N b + charged N (tr b) ≤ used N b + used N (tr b) := by
  unfold charged used tr
  rw [mid_swap N (fun x y => cost N (weight N x) y (b y x)),
      mid_swap N (fun x y => bit (b y x) + bit (b y x)), ← mid_add, ← mid_add]
  apply mid_le
  intro x hx hx'
  rw [← mid_add, ← mid_add]
  apply mid_le
  intro y hy hy'
  exact cost_le hn hy hy' hx hx' _

theorem axes (N : Nat) (hn : 5 ≤ N) (b : Grid) :
    horizontal N b + bill N (tr b 0) + bill N (tr b (N+1)) + used N b ≤
      4 + bill N (b 0) + bill N (b (N+1)) + N*(2*N) + charged N b := by
  have A := side N (b 0) (by omega)
  have B := side N (b (N+1)) (by omega)
  have C :
      mid N (fun x => lineMoves N (b x)) + bill N (tr b 0) +
        bill N (tr b (N+1)) + used N b ≤ N*(2*N) + charged N b := by
    unfold bill tr used charged
    rw [← mid_const N (2*N), ← mid_add, ← mid_add, ← mid_add, ← mid_add]
    apply mid_le
    intro x hx hx'
    have z : weight N x + 1 ≤ N := by unfold weight; split <;> omega
    rw [mid_add]
    have p := internal N (weight N x) (b x) z
    omega
  unfold horizontal
  omega

theorem grid_bound (N : Nat) (hn : 5 ≤ N) (b : Grid) :
    moves N b ≤ 4*N^2+8 := by
  have h := axes N hn b
  have g := axes N hn (tr b)
  have c := charges N hn b
  rw [show tr (tr b) = b by rfl] at g
  unfold moves
  rw [Nat.pow_two]
  rw [Nat.mul_left_comm N 2] at h g
  omega


/-! ## Attainment and the OEIS statement -/

theorem along_inside (N : Nat) (l : Line) (h0 : l 0 = true) (he : l (N+1) = true)
    (fi : ∀ i, 1 ≤ i → i ≤ N → l i = false) : along N l = N := by
  have e : mid N (reach l) = mid N (fun _ => 1) := by
    apply mid_congr
    intro x hx hx'
    exact first_one l x hx h0 (fi x hx hx')
  have en : reach l (N+1) = 0 := by simp [reach, he, incoming]
  rw [along, e, mid_const, Nat.mul_one, en, Nat.add_zero]

theorem along_outside (N : Nat) (hn : 1 ≤ N) (l : Line) (he : l (N+1) = false)
    (fi : ∀ i, 1 ≤ i → i ≤ N → l i = true) : along N l = 1 := by
  have e : mid N (reach l) = mid N (fun _ => 0) := by
    apply mid_congr
    intro x hx hx'
    simp [reach, incoming, fi x hx hx']
  have en : reach l (N+1) = 1 := by
    apply (reach_iff _ _).mpr
    exact ⟨N, by omega, fi N hn (by omega), he, fun _ h1 h2 => by omega⟩
  rw [along, e, mid_const, Nat.mul_zero, en]

def inside (N x : Nat) : Bool := decide (1 ≤ x ∧ x ≤ N)

/-- The noncorner part of the border, extended to a function on all indices. -/
def frame (N : Nat) : Grid := fun x y => inside N x != inside N y

theorem frame_tr (N : Nat) : tr (frame N) = frame N := by
  funext x y
  unfold tr frame
  cases inside N x <;> cases inside N y <;> rfl

theorem frame_outside (N x : Nat) (hn : 1 ≤ N) (hx : inside N x = false) :
    lineMoves N (frame N x) = 2 := by
  have f : ∀ y, 1 ≤ y → y ≤ N → frame N x y = true := by
    intro y h h'
    simp [frame, hx, show inside N y = true by simp [inside, h, h']]
  have z : frame N x 0 = false := by unfold frame; rw [hx]; simp [inside]
  have e : frame N x (N+1) = false := by unfold frame; rw [hx]; simp [inside]
  have a := along_outside N hn (frame N x) e f
  have b := along_outside N hn (rev N (frame N x)) (by simpa [rev] using z)
    (fun i hi hi' => f (N+1-i) (by omega) (by omega))
  rw [lineMoves, a, b]

theorem frame_inside (N x : Nat) (hx : inside N x = true) :
    lineMoves N (frame N x) = 2*N := by
  have f : ∀ y, 1 ≤ y → y ≤ N → frame N x y = false := by
    intro y h h'
    simp [frame, hx, show inside N y = true by simp [inside, h, h']]
  have z : frame N x 0 = true := by unfold frame; rw [hx]; simp [inside]
  have e : frame N x (N+1) = true := by unfold frame; rw [hx]; simp [inside]
  have a := along_inside N (frame N x) z e f
  have b := along_inside N (rev N (frame N x)) e (by simpa [rev] using z)
    (fun i hi hi' => f (N+1-i) (by omega) (by omega))
  rw [lineMoves, a, b, Nat.two_mul]

theorem frame_score (N : Nat) (hn : 1 ≤ N) : moves N (frame N) = 4*N^2+8 := by
  have h : mid N (fun x => lineMoves N (frame N x)) = mid N (fun _ => 2*N) := by
    apply mid_congr
    intro x hx hx'
    exact frame_inside N x (by simp [inside, hx, hx'])
  rw [moves, frame_tr, horizontal, frame_outside N 0 hn (by simp [inside]),
    frame_outside N (N+1) hn (by simp [inside]), h, mid_const, Nat.pow_two, Nat.mul_left_comm N 2]
  omega

abbrev Board (n : Nat) := Fin n → Fin n → Bool

/-- The entries outside the square are never used in counting moves. -/
def expand {n : Nat} (b : Board n) : Grid := fun i j =>
  if hi : i < n then if hj : j < n then b ⟨i, hi⟩ ⟨j, hj⟩ else false else false

def score {n : Nat} (b : Board n) := moves (n-2) (expand b)

def border (n : Nat) : Board n := fun i j => frame (n-2) i.val j.val

theorem along_congr {N : Nat} {f g : Line} (h : ∀ i, i ≤ N+1 → f i = g i) :
    along N f = along N g := by
  have a : ∀ i, i ≤ N+1 → seen f i = seen g i := by
    intro i
    induction i with
    | zero => exact fun _ => rfl
    | succ i ih =>
      intro hi
      rw [seen, seen, h i (by omega), ih (by omega)]
  rw [along_as_total, along_as_total]
  apply total_congr
  intro i hi
  rw [reach, reach, h i (by omega), a i (by omega)]

theorem horizontal_congr {N : Nat} {b c : Grid}
    (h : ∀ i j, i ≤ N+1 → j ≤ N+1 → b i j = c i j) :
    horizontal N b = horizontal N c := by
  have e : ∀ i, i ≤ N+1 → lineMoves N (b i) = lineMoves N (c i) := by
    intro i hi
    unfold lineMoves
    rw [along_congr (N := N) (f := b i) (g := c i) (fun j hj => h i j hi hj),
        along_congr (N := N) (f := rev N (b i)) (g := rev N (c i))
        (fun j _ => h i (N+1-j) hi (by omega))]
  rw [horizontal, horizontal, e 0 (by omega), e (N+1) (by omega)]
  congr 1
  apply mid_congr
  exact fun i _ hi => e i (by omega)

theorem border_score (n : Nat) (h : 3 ≤ n) :
    score (border n) = 4*(n-2)^2+8 := by
  have E : ∀ i j, i ≤ n-2+1 → j ≤ n-2+1 → expand (border n) i j = frame (n-2) i j := by
    intro i j hi hj
    simp [expand, border, show i < n by omega, show j < n by omega]
  have F : ∀ i j, i ≤ n-2+1 → j ≤ n-2+1 →
      tr (expand (border n)) i j = tr (frame (n-2)) i j :=
    fun i j hi hj => E j i hj hi
  rw [score, ← frame_score (n-2) (by omega), moves, moves,
    horizontal_congr E, horizontal_congr F]

/-- For every n ≥ 7 the indicated number is attained and is an upper bound
on the total number of rook moves for every subset of the n by n board. -/
theorem oeis_A278211 (n : Nat) (hn : 7 ≤ n) :
    score (border n) = 4*(n-2)^2+8 ∧
    ∀ b : Board n, score b ≤ 4*(n-2)^2+8 :=
  ⟨border_score n (by omega), fun b => grid_bound (n-2) (by omega) (expand b)⟩

#print axioms reach_iff
#print axioms source_unique
#print axioms oeis_A278211
end RookMoves

/-!
# Equality in the rook move bound

A complete local test for optimality. RookMoves uses N = n - 2.
-/
namespace RookMoves

theorem total_tight (n : Nat) (f g : Nat → Nat) (h : ∀ i, i < n → f i ≤ g i) :
    total n f = total n g ↔ ∀ i, i < n → f i = g i := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    constructor
    · intro e i hi
      rw [total, total] at e
      have hh : ∀ i, i < n → f i ≤ g i := fun j hj => h j (by omega)
      have H := total_le hh
      have G := h n (by omega)
      by_cases hi' : i=n
      · subst i; omega
      exact (ih hh).mp (by omega) i (by omega)
    · exact total_congr

theorem mid_tight {N : Nat} (f g : Nat → Nat) (h : ∀ x, 1 ≤ x → x ≤ N → f x ≤ g x) :
    mid N f = mid N g ↔ ∀ x, 1 ≤ x → x ≤ N → f x = g x := by
  unfold mid
  rw [total_tight N _ _ (fun i hi => h (i+1) (by omega) (by omega))]
  constructor
  · intro p x hx hx'
    cases x with
    | zero => omega
    | succ i => exact p i (by omega)
  · exact fun p i hi => p (i+1) (by omega) (by omega)

def missing (N : Nat) (l : Line) := mid (N+1) (fun i => hole (seen l (i+1)))
def placed (N : Nat) (l : Line) := mid N (fun i => bit (l i))
def paid (N a : Nat) (l : Line) := mid N (fun i => charge a i (l i))

theorem reach_ledger (l : Line) (x : Nat) :
    reach l x + bit (l x) + hole (seen l (x+1)) = 1 := by
  rw [seen]
  unfold reach
  cases seen l x <;> cases l x <;> rfl

theorem line_ledger (N : Nat) (l : Line) :
    along N l + placed N l + missing N l = N + hole (l (N+1)) := by
  have H : mid N (reach l) + mid N (fun i => bit (l i)) +
      mid N (fun i => hole (seen l (i+1))) = N := by
    rw [← mid_add, ← mid_add]
    simp only [reach_ledger, mid_const, Nat.mul_one]
  have E := reach_ledger l (N+1)
  have B := bit_hole (l (N+1))
  unfold along placed missing
  rw [mid_step]
  omega

theorem mid_mono (m n : Nat) (h : m ≤ n) (f : Nat → Nat) : mid m f ≤ mid n f := by
  induction n with
  | zero =>
    have : m=0 := by omega
    subst m
    exact Nat.le_refl _
  | succ n ih =>
    by_cases t : m=n+1
    · subst m; exact Nat.le_refl _
    have q := ih (by omega)
    rw [mid_step]
    omega

theorem mid_stop (m n : Nat) (h : m ≤ n) (f : Nat → Nat)
    (z : ∀ x, m < x → x ≤ n → f x = 0) : mid n f = mid m f := by
  induction n with
  | zero =>
    have : m=0 := by omega
    subst m
    rfl
  | succ n ih =>
    by_cases t : m=n+1
    · subst m; rfl
    rw [mid_step, z (n+1) (by omega) (by omega), Nat.add_zero]
    exact ih (by omega) (fun x hx hx' => z x hx (by omega))

theorem miss_count (N : Nat) (hn : 2 ≤ N) (l : Line) :
    (l 0 = true ∨ l 1 = true ∨ l 2 = true) →
    missing N l = hole (l 0 || l 1) := by
  intro e
  have z : ∀ i, 2 ≤ i → seen l (i+1) = true := by
    intro i hi
    induction i with
    | zero => omega
    | succ i ih =>
      by_cases g : i = 1
      · subst i
        simp [seen]
        grind
      · rw [show seen l (i+1+1) = (seen l (i+1) || l (i+1)) by rfl, ih (by omega)]
        rfl
  unfold missing
  rw [mid_stop 1 (N+1) (by omega) _ (fun i hi _ => by simp [z i hi, hole])]
  simp [mid, total, seen]

theorem miss_large (N : Nat) (hn : 6 ≤ N) (l : Line)
    (h0 : l 0 = false) (h1 : l 1 = false) (h2 : l 2 = false) :
    2 ≤ missing N l ∧ (l 3 = false → l 4 = false → 4 ≤ missing N l) := by
  unfold missing
  constructor
  · apply Nat.le_trans _ (mid_mono 2 (N+1) (by omega) _)
    simp [mid, total, seen, h0, h1, h2, hole]
  · intro h3 h4
    apply Nat.le_trans _ (mid_mono 4 (N+1) (by omega) _)
    simp [mid, total, seen, h0, h1, h2, h3, h4, hole]

def sideOk (l : Line) : Prop :=
  ¬ (l 0 = true ∧ l 1 = true) ∧ (l 0 = true ∨ l 1 = true ∨ l 2 = true)
def intOk (l : Line) : Prop := bit (l 0) + bit (l 1) + bit (l 2) = 1

theorem side_dir_exact (N : Nat) (hn : 6 ≤ N) (l : Line) :
    along N l + hole (l 0) + hole (l 1) =
    mid N (fun x => hole (l x)) + hole (l (N+1)) + 1 ↔ sideOk l := by
  have S : placed N l + mid N (fun x => hole (l x)) = N := by
    unfold placed
    rw [← mid_add]
    simp only [bit_hole, mid_const, Nat.mul_one]
  have T := line_ledger N l
  by_cases e : l 0 = true ∨ l 1 = true ∨ l 2 = true
  · have M := miss_count N (by omega) l e
    unfold sideOk
    rw [M] at T
    simp only [e, and_true]
    cases h0 : l 0 <;> cases h1 : l 1 <;>
      simp [h0, h1, hole] at T ⊢ <;> simp only [hole] at S <;> omega
  · obtain ⟨a,b,c⟩ : l 0 = false ∧ l 1 = false ∧ l 2 = false := by simpa using e
    have M := (miss_large N hn l a b c).1
    simp [sideOk, a, b, c, hole]
    simp only [hole] at T S
    omega


theorem side_exact (N : Nat) (hn : 6 ≤ N) (l : Line) :
    lineMoves N l = 2+bill N l ↔ sideOk l ∧ sideOk (rev N l) := by
  rw [← side_dir_exact N hn l, ← side_dir_exact N hn (rev N l)]
  have p := sideDirection N l (by omega)
  have q := sideDirection N (rev N l) (by omega)
  have e : mid N (fun x => hole (rev N l x)) = mid N (fun x => hole (l x)) :=
    mid_flip N (fun x => hole (l x))
  rw [e, show rev N l 0 = l (N+1) by rfl, show rev N l 1 = l N by simp [rev],
    show rev N l (N+1) = l 0 by simp [rev]] at q ⊢
  have w := weight_total N (fun i => hole (l i)) (by omega)
  unfold lineMoves bill
  simp only at w
  omega

theorem int_dir_exact (N a : Nat) (hn : 6 ≤ N) (ha : 1 ≤ a) (ha' : a ≤ 2)
    (l : Line) (h3 : l 3 = false) (h4 : l 4 = false) :
    along N l + placed N l + (a+1)*hole (l 0) =
    N + hole (l (N+1)) + paid N a l ↔ intOk l := by
  have E := line_ledger N l
  by_cases e : l 0 = true ∨ l 1 = true ∨ l 2 = true
  · have S : paid N a l = charge a 1 (l 1) + charge a 2 (l 2) := by
      unfold paid
      rw [mid_stop 2 N (by omega) _]
      · simp [mid, total]
      · intro x hx _
        by_cases eq : x=3
        · subst x; simp [charge, h3]
        simp [charge, Nat.sub_eq_zero_of_le (show a+2 ≤ x by omega)]
    rw [miss_count N (by omega) l e] at E
    rw [S]
    unfold intOk
    cases h0 : l 0 <;> cases h1 : l 1 <;> cases h2 : l 2 <;>
      simp [h0,h1,h2,hole,charge,bit] at e E ⊢ <;> omega
  · obtain ⟨a0,b,c⟩ : l 0 = false ∧ l 1 = false ∧ l 2 = false := by simpa using e
    have M := (miss_large N hn l a0 b c).2 h3 h4
    simp [intOk, a0, b, c, bit, hole]
    simp only [hole] at E
    omega

def lineExact (N a : Nat) (l : Line) :=
    lineMoves N l + a * hole (l 0) + a * hole (l (N+1)) +
      placed N l + placed N l =
    2*N + mid N (fun x => cost N a x (l x))

theorem int_exact (N a : Nat) (hn : 6 ≤ N) (ha : 1 ≤ a) (ha' : a ≤ 2)
    (l : Line) (z : ∀ j, 3 ≤ j → j+2 ≤ N → l j = false) :
    lineExact N a l ↔ intOk l ∧ intOk (rev N l) := by
  rw [← int_dir_exact N a hn ha ha' l (z 3 (by omega) (by omega)) (z 4 (by omega) (by omega)),
      ← int_dir_exact N a hn ha ha' (rev N l) (z (N+1-3) (by omega) (by omega))
      (z (N+1-4) (by omega) (by omega))]
  have p := along_bound N a l (by omega)
  have q := along_bound N a (rev N l) (by omega)
  have flipBits :
      mid N (fun x => bit (rev N l x)) = mid N (fun x => bit (l x)) :=
    mid_flip N (fun x => bit (l x))
  have flipCharges :
      mid N (fun x => charge a x (rev N l x)) =
      mid N (fun x => charge a (N+1-x) (l x)) := by
    rw [← mid_flip N (fun x => charge a x (rev N l x))]
    apply mid_congr
    intro x _ hx
    simp only [rev, show N+1-(N+1-x)=x by omega]
  unfold lineExact placed paid
  rw [flipBits, flipCharges] at q ⊢
  simp only [show rev N l 0 = l (N+1) by rfl, show rev N l (N+1) = l 0 by simp [rev],
    Nat.add_mul, Nat.one_mul] at p q ⊢
  unfold lineMoves cost
  rw [mid_add]
  omega


/-- No rook in an internal row uses any column farther than two from
both ends. This is required horizontally and vertically. -/
def clear (N : Nat) (b : Grid) : Prop :=
  ∀ i, 1 ≤ i → i ≤ N → ∀ j, 3 ≤ j → j+2 ≤ N → b i j = false

def tightAxes (N : Nat) (b : Grid) : Prop :=
    horizontal N b + bill N (tr b 0) + bill N (tr b (N+1)) + used N b =
      4 + bill N (b 0) + bill N (b (N+1)) + N*(2*N) + charged N b

def rowConditions (N : Nat) (b : Grid) : Prop :=
    clear N b ∧ sideOk (b 0) ∧ sideOk (rev N (b 0)) ∧
    sideOk (b (N+1)) ∧ sideOk (rev N (b (N+1))) ∧
    ∀ i, 1 ≤ i → i ≤ N → intOk (b i) ∧ intOk (rev N (b i))

theorem interior_exact (N : Nat) (hn : 6 ≤ N) (b : Grid) (hc : clear N b) :
    mid N (fun x => lineMoves N (b x)) + bill N (tr b 0) +
        bill N (tr b (N+1)) + used N b = N*(2*N) + charged N b ↔
      ∀ i, 1 ≤ i → i ≤ N → intOk (b i) ∧ intOk (rev N (b i)) := by
  unfold bill tr used charged
  rw [← mid_const N (2*N), ← mid_add, ← mid_add, ← mid_add, ← mid_add]
  have hw : ∀ i, 1 ≤ weight N i ∧ weight N i ≤ 2 := by
    intro i
    unfold weight
    split <;> omega
  rw [mid_tight]
  · apply forall_congr'
    intro i
    apply forall_congr'
    intro h
    apply forall_congr'
    intro h'
    rw [mid_add, ← int_exact N _ hn (hw i).1 (hw i).2 _ (hc i h h')]
    unfold lineExact placed
    rw [Nat.add_assoc (_ + _ + _) _ _]
  · intro i _ _
    rw [mid_add]
    have hi := (hw i).2
    have g := internal N (weight N i) (b i) (by omega)
    omega

theorem axes_exact (N : Nat) (hn : 6 ≤ N) (b : Grid) :
    rowConditions N b ↔ clear N b ∧ tightAxes N b := by
  unfold rowConditions tightAxes
  by_cases hc : clear N b
  · have A := side N (b 0) (by omega)
    have B := side N (b (N+1)) (by omega)
    have C :
        mid N (fun x => lineMoves N (b x)) + bill N (tr b 0) +
          bill N (tr b (N+1)) + used N b ≤ N*(2*N) + charged N b := by
      unfold bill tr used charged
      rw [← mid_const N (2*N), ← mid_add, ← mid_add, ← mid_add, ← mid_add]
      apply mid_le
      intro x _ _
      have z : weight N x + 1 ≤ N := by unfold weight; split <;> omega
      rw [mid_add]
      have p := internal N (weight N x) (b x) z
      omega
    rw [← interior_exact N hn b hc, ← @and_assoc (sideOk (b 0)) _ _,
      ← @and_assoc (sideOk (b (N+1))) _ _, ← side_exact N hn _, ← side_exact N hn _]
    unfold horizontal
    simp only [hc, true_and]
    omega
  · simp [hc]

theorem cell_exact (N : Nat) (hn : 6 ≤ N) (x y : Nat) (hx : 1 ≤ x) (hx' : x ≤ N)
    (hy : 1 ≤ y) (hy' : y ≤ N) (b : Bool) :
    cost N (weight N x) y b + cost N (weight N y) x b =
      bit b + bit b + (bit b + bit b) ↔
    (3 ≤ x → x+2 ≤ N → b = false) ∧ (3 ≤ y → y+2 ≤ N → b = false) := by
  cases b with
  | false => simp [cost, charge, bit]
  | true =>
    simp [cost, charge, bit, weight]
    split <;> split <;> omega

theorem charges_exact (N : Nat) (hn : 6 ≤ N) (b : Grid) :
    charged N b + charged N (tr b) = used N b + used N (tr b) ↔
    clear N b ∧ clear N (tr b) := by
  unfold charged used tr
  rw [mid_swap N (fun x y => cost N (weight N x) y (b y x)),
      mid_swap N (fun x y => bit (b y x) + bit (b y x)), ← mid_add, ← mid_add]
  rw [mid_tight]
  · constructor
    · intro H
      have E : ∀ i, 1 ≤ i → i ≤ N → ∀ j, 1 ≤ j → j ≤ N →
         (3 ≤ i → i+2 ≤ N → b i j = false) ∧ (3 ≤ j → j+2 ≤ N → b i j = false) := by
        intro i hi hi' j hj hj'
        have h := H i hi hi'
        rw [← mid_add, ← mid_add, mid_tight] at h
        · exact (cell_exact N hn i j hi hi' hj hj' _).mp (h j hj hj')
        · intro y hy hy'
          exact cost_le (by omega) hy hy' hi hi' _
      exact ⟨fun i h h' j a a' => (E i h h' j (by omega) (by omega)).2 a a',
             fun i h h' j a a' => (E j (by omega) (by omega) i h h').1 a a'⟩
    · rintro ⟨c,d⟩ x hx hx'
      rw [← mid_add, ← mid_add, mid_tight]
      · intro y hy hy'
        exact (cell_exact N hn x y hx hx' hy hy' _).mpr ⟨d y hy hy' x, c x hx hx' y⟩
      · intro y hy hy'
        exact cost_le (by omega) hy hy' hx hx' _
  · intro x hx hx'
    rw [← mid_add, ← mid_add]
    apply mid_le
    intro y hy hy'
    exact cost_le (by omega) hy hy' hx hx' _

theorem grid_exact (N : Nat) (hn : 6 ≤ N) (b : Grid) :
    moves N b = 4*N^2+8 ↔ rowConditions N b ∧ rowConditions N (tr b) := by
  rw [axes_exact N hn b, axes_exact N hn (tr b)]
  have A := axes N (by omega) b
  have B := axes N (by omega) (tr b)
  have C := charges N (by omega) b
  have D := charges_exact N hn b
  unfold tightAxes moves
  rw [Nat.pow_two]
  rw [show tr (tr b) = b by rfl] at B ⊢
  rw [Nat.mul_left_comm N 2] at A B ⊢
  constructor
  · intro h
    have e := D.mp (by omega)
    exact ⟨⟨e.1, by omega⟩, e.2, by omega⟩
  · rintro ⟨⟨a,b⟩,c,d⟩
    have e := D.mpr ⟨a,c⟩
    omega


#print axioms grid_exact
end RookMoves

/-!
# Corner patterns and the number of maximizing placements
-/
namespace RookMoves

structure Patch where
  a : Bool
  b : Bool
  c : Bool
  d : Bool
  e : Bool
  f : Bool
  g : Bool
  h : Bool
  i : Bool
  deriving DecidableEq

def pick (x y z : Bool) (i : Nat) := if i = 0 then x else if i = 1 then y else z
def draw (p : Patch) : Grid := fun i j =>
  pick (pick p.a p.b p.c j) (pick p.d p.e p.f j) (pick p.g p.h p.i j) i
def capture (b : Grid) : Patch :=
  ⟨b 0 0, b 0 1, b 0 2, b 1 0, b 1 1, b 1 2, b 2 0, b 2 1, b 2 2⟩
def localRows (b : Grid) : Prop := sideOk (b 0) ∧ intOk (b 1) ∧ intOk (b 2)
def valid (p : Patch) : Prop := localRows (draw p) ∧ localRows (tr (draw p))
instance (p : Patch) : Decidable (valid p) := by
  unfold valid localRows sideOk intOk
  infer_instance

theorem draw_capture (b : Grid) (i j : Nat) (hi : i ≤ 2) (hj : j ≤ 2) :
    draw (capture b) i j = b i j := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have g : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases h with rfl|rfl|rfl <;> rcases g with rfl|rfl|rfl <;> rfl

/-- Ordered as in the eight illustrations in the proof. -/
def pattern : Fin 8 → Patch
  | 0 => ⟨false,true,true,  true,false,false,  true,false,false⟩
  | 1 => ⟨false,false,true, false,true,false,  true,false,false⟩
  | 2 => ⟨true,false,true,  false,true,false,  true,false,false⟩
  | 3 => ⟨false,false,true, true,false,false,  false,true,false⟩
  | 4 => ⟨false,true,false, false,false,true,  true,false,false⟩
  | 5 => ⟨false,true,false, true,false,false,  false,false,true⟩
  | 6 => ⟨true,false,false, false,true,false,  false,false,true⟩
  | 7 => ⟨true,false,false, false,false,true,  false,true,false⟩

set_option maxHeartbeats 4000000 in
theorem eight (p : Patch) : valid p ↔ ∃ t : Fin 8, pattern t = p := by
  have E : ∀ a b c d e f g h i : Bool,
      valid ⟨a,b,c,d,e,f,g,h,i⟩ ↔ ∃ t : Fin 8, pattern t = ⟨a,b,c,d,e,f,g,h,i⟩ := by
    decide +kernel
  exact E p.a p.b p.c p.d p.e p.f p.g p.h p.i

theorem pattern_inj : Function.Injective pattern := by
  have h : ∀ i j : Fin 8, pattern i = pattern j → i = j := by decide +kernel
  exact fun i j => h i j

def coord (N : Nat) (u : Bool) (i : Nat) := if u then N+1-i else i
def corner (N : Nat) (b : Grid) (u v : Bool) : Grid :=
  fun i j => b (coord N u i) (coord N v j)
def clearRows (N : Nat) (b : Grid) : Prop :=
  ∀ i, 3 ≤ i → i+2 ≤ N → ∀ j, j ≤ N+1 → b i j = decide (j=0 ∨ j=N+1)
def cornersOk (N : Nat) (b : Grid) : Prop :=
  ∀ u v, valid (capture (corner N b u v))

theorem rows_at_corners {N : Nat} (hn : 6 ≤ N) (b : Grid) (H : rowConditions N b) :
    ∀ u v, localRows (corner N b u v) := by
  obtain ⟨_,p,q,r,s,t⟩ := H
  intro u v
  cases u <;> cases v
  · exact ⟨p, (t 1 (by omega) (by omega)).1, (t 2 (by omega) (by omega)).1⟩
  · exact ⟨q, (t 1 (by omega) (by omega)).2, (t 2 (by omega) (by omega)).2⟩
  · exact ⟨r, (t (N+1-1) (by omega) (by omega)).1, (t (N+1-2) (by omega) (by omega)).1⟩
  · exact ⟨s, (t (N+1-1) (by omega) (by omega)).2, (t (N+1-2) (by omega) (by omega)).2⟩

theorem rows_empty {N : Nat} (hn : 6 ≤ N) (b : Grid)
    (H : rowConditions N b) (G : rowConditions N (tr b)) : clearRows N b := by
  intro i a c j hj
  have P := H.2.2.2.2.2 i (by omega) (by omega)
  have E : ∀ j, 1 ≤ j → j ≤ N → b i j = false :=
    fun j h h' => G.1 j h h' i a c
  have L := E 1 (by omega) (by omega)
  have M := E 2 (by omega) (by omega)
  have R := E (N+1-1) (by omega) (by omega)
  have S := E (N+1-2) (by omega) (by omega)
  by_cases e : j = 0
  · subst j
    have h := P.1
    unfold intOk at h
    rw [L,M] at h
    cases p : b i 0 <;> simp [p,bit] at h ⊢
  by_cases e' : j = N+1
  · subst j
    have h := P.2
    unfold intOk rev at h
    rw [R,S, Nat.sub_zero] at h
    cases p : b i (N+1) <;> simp [p,bit] at h ⊢
  simp [E j (by omega) (by omega), e, e']


theorem rows_given {N : Nat} (hn : 6 ≤ N) (b : Grid) (H : clearRows N b)
    (G : clearRows N (tr b)) (C : ∀ u v, localRows (corner N b u v)) : rowConditions N b := by
  have cl : clear N b := by
    intro i hi hi' j hj hj'
    have e : b i j = decide (i=0 ∨ i=N+1) := G j hj hj' i (by omega)
    rw [e]
    simp [show i ≠ 0 by omega, show i ≠ N+1 by omega]
  have c0 := C false false
  have c1 := C false true
  have c2 := C true false
  have c3 := C true true
  refine ⟨cl, c0.1, c1.1, c2.1, c3.1, ?_⟩
  intro i hi hi'
  by_cases e : i=1
  · subst i
    exact ⟨c0.2.1,c1.2.1⟩
  by_cases f : i=2
  · subst i
    exact ⟨c0.2.2,c1.2.2⟩
  by_cases g : i=N+1-1
  · subst i
    exact ⟨c2.2.1,c3.2.1⟩
  by_cases h : i=N+1-2
  · subst i
    exact ⟨c2.2.2,c3.2.2⟩
  have p := H i (by omega) (by omega)
  unfold intOk rev
  rw [p 0 (by omega), p 1 (by omega), p 2 (by omega), Nat.sub_zero,
    p (N+1) (by omega), p (N+1-1) (by omega), p (N+1-2) (by omega)]
  have r : (2 : Nat) ≠ N+1 := by omega
  have s : (N+1-1=0 ∨ N+1-1=N+1) ↔ False := by simp only [iff_false]; omega
  have t : (N+1-2=0 ∨ N+1-2=N+1) ↔ False := by simp only [iff_false]; omega
  simp only [s,t]
  simp [bit, r]; omega

theorem corners_exact (N : Nat) (hn : 6 ≤ N) (b : Grid) :
    moves N b = 4*N^2+8 ↔ clearRows N b ∧ clearRows N (tr b) ∧ cornersOk N b := by
  rw [grid_exact N hn]
  constructor
  · rintro ⟨H,G⟩
    refine ⟨rows_empty hn b H G, rows_empty hn (tr b) G H, ?_⟩
    intro u v
    exact ⟨rows_at_corners hn b H u v, rows_at_corners hn (tr b) G v u⟩
  · rintro ⟨H,G,C⟩
    exact ⟨rows_given hn b H G (fun u v => (C u v).1),
      rows_given hn (tr b) G H (fun u v => (C v u).2)⟩

abbrev Choices := Bool → Bool → Fin 8
def central (N x : Nat) : Prop := 3 ≤ x ∧ x+2 ≤ N
instance (N x : Nat) : Decidable (central N x) := by unfold central; infer_instance
def far (i : Nat) := decide (2 < i)
def offset (N i : Nat) := coord N (far i) i

def build (N : Nat) (w : Choices) : Grid := fun i j =>
  if central N i then decide (j=0 ∨ j=N+1)
  else if central N j then decide (i=0 ∨ i=N+1)
  else draw (pattern (w (far i) (far j))) (offset N i) (offset N j)

theorem outer_coord {N i : Nat} (hn : 6 ≤ N) (u : Bool) (hi : i ≤ 2) :
    ¬central N (coord N u i) ∧ far (coord N u i) = u ∧
    offset N (coord N u i) = i ∧ coord N u i ≤ N+1 := by
  cases u <;> simp [central, coord, far, offset]
  · omega
  · split <;> omega

theorem interior_coord {N i : Nat} (hi : i ≤ N+1) (h : ¬central N i) :
    offset N i ≤ 2 ∧ coord N (far i) (offset N i) = i := by
  unfold central at h
  simp [offset, coord, far]
  split <;> omega

theorem build_corner {N : Nat} (hn : 6 ≤ N) (w : Choices) (u v : Bool) :
    capture (corner N (build N w) u v) = pattern (w u v) := by
  have e : ∀ i j, i ≤ 2 → j ≤ 2 →
      corner N (build N w) u v i j = draw (pattern (w u v)) i j := by
    intro i j hi hj
    obtain ⟨a,b,c,_⟩ := outer_coord hn u hi
    obtain ⟨d,f,g,_⟩ := outer_coord hn v hj
    unfold corner build
    simp only [a,b,c,d,f,g,if_false]
  unfold capture
  rw [e 0 0 (by omega) (by omega), e 0 1 (by omega) (by omega), e 0 2 (by omega) (by omega),
      e 1 0 (by omega) (by omega), e 1 1 (by omega) (by omega), e 1 2 (by omega) (by omega),
      e 2 0 (by omega) (by omega), e 2 1 (by omega) (by omega), e 2 2 (by omega) (by omega)]
  rfl


theorem build_optimal (N : Nat) (hn : 6 ≤ N) (w : Choices) :
    moves N (build N w) = 4*N^2+8 := by
  apply (corners_exact N hn _).mpr
  refine ⟨?_, ?_, ?_⟩
  · intro i hi hi' j _
    simp [build, show central N i from ⟨hi,hi'⟩]
  · intro i hi hi' j _
    unfold tr build
    by_cases h : central N j
    · rw [if_pos h]
      unfold central at h
      simp [show i ≠ 0 by omega, show i ≠ N+1 by omega, show j ≠ 0 by omega,
        show j ≠ N+1 by omega]
    · simp [h, show central N i from ⟨hi,hi'⟩]
  · intro u v
    rw [eight, build_corner hn]
    exact ⟨w u v,rfl⟩

theorem build_complete {N : Nat} (hn : 6 ≤ N) (b : Grid)
    (h : moves N b = 4*N^2+8) :
    ∃ w : Choices, ∀ i j, i ≤ N+1 → j ≤ N+1 → build N w i j = b i j := by
  obtain ⟨A,B,C⟩ := (corners_exact N hn b).mp h
  have E : ∀ u v, ∃ t : Fin 8, pattern t = capture (corner N b u v) :=
    fun u v => (eight _).mp (C u v)
  let w : Choices := fun u v => Classical.choose (E u v)
  refine ⟨w, ?_⟩
  intro i j hi hj
  unfold build
  split
  · next h => exact (A i h.1 h.2 j hj).symm
  · next p =>
    split
    · next h => exact (B j h.1 h.2 i hi).symm
    · next q =>
      have W : pattern (w (far i) (far j)) = capture (corner N b (far i) (far j)) :=
        Classical.choose_spec (E (far i) (far j))
      obtain ⟨s,t⟩ := interior_coord hi p
      obtain ⟨u,v⟩ := interior_coord hj q
      rw [W, draw_capture _ _ _ s u, corner, t, v]

theorem build_unique {N : Nat} (hn : 6 ≤ N) (w w' : Choices)
    (e : ∀ i j, i ≤ N+1 → j ≤ N+1 → build N w i j = build N w' i j) : w = w' := by
  funext u v
  apply pattern_inj
  rw [← build_corner hn w u v, ← build_corner hn w' u v]
  have eq : ∀ i j, i ≤ 2 → j ≤ 2 →
      corner N (build N w) u v i j = corner N (build N w') u v i j :=
    fun i j hi hj => e _ _ (outer_coord hn u hi).2.2.2 (outer_coord hn v hj).2.2.2
  unfold capture
  rw [eq 0 0 (by omega) (by omega), eq 0 1 (by omega) (by omega), eq 0 2 (by omega) (by omega),
      eq 1 0 (by omega) (by omega), eq 1 1 (by omega) (by omega), eq 1 2 (by omega) (by omega),
      eq 2 0 (by omega) (by omega), eq 2 1 (by omega) (by omega), eq 2 2 (by omega) (by omega)]

def decode (z : Fin 4096) : Choices
  | false, false => ⟨z.val % 8, by omega⟩
  | false, true  => ⟨z.val / 8 % 8, by omega⟩
  | true,  false => ⟨z.val / 64 % 8, by omega⟩
  | true,  true  => ⟨z.val / 512, by omega⟩

def encode (w : Choices) : Fin 4096 :=
  ⟨(w false false).val + 8*(w false true).val +
    64*(w true false).val + 512*(w true true).val, by omega⟩

theorem decode_encode (w : Choices) : decode (encode w) = w := by
  funext u v
  apply Fin.ext
  cases u <;> cases v <;> simp only [decode, encode] <;> omega

theorem encode_decode (z : Fin 4096) : encode (decode z) = z := by
  apply Fin.ext
  simp only [encode, decode]
  omega

def arrangement (n : Nat) (z : Fin 4096) : Board n :=
  fun i j => build (n-2) (decode z) i.val j.val

theorem arrangement_optimal (n : Nat) (hn : 8 ≤ n) (z : Fin 4096) :
    score (arrangement n z) = 4*(n-2)^2+8 := by
  have E : ∀ i j, i ≤ n-2+1 → j ≤ n-2+1 →
      expand (arrangement n z) i j = build (n-2) (decode z) i j := by
    intro i j hi hj
    simp [expand, arrangement, show i < n by omega, show j < n by omega]
  have F : ∀ i j, i ≤ n-2+1 → j ≤ n-2+1 →
      tr (expand (arrangement n z)) i j = tr (build (n-2) (decode z)) i j :=
    fun i j hi hj => E j i hj hi
  rw [score, ← build_optimal (n-2) (by omega) (decode z), moves, moves,
    horizontal_congr E, horizontal_congr F]

theorem arrangement_inj (n : Nat) (hn : 8 ≤ n) : Function.Injective (arrangement n) := by
  intro x y h
  have e : decode x = decode y := by
    apply build_unique (N := n-2) (by omega)
    intro i j hi hj
    exact congrFun (congrFun h ⟨i,by omega⟩) ⟨j,by omega⟩
  rw [← encode_decode x, ← encode_decode y, e]

/-- An explicit enumeration without omissions or duplicates, indexed by
the 4096 possible integers with four octal digits. -/
theorem exactly_4096 (n : Nat) (hn : 8 ≤ n) :
    Function.Injective (arrangement n) ∧
    ∀ b : Board n, score b = 4*(n-2)^2+8 ↔ ∃ z : Fin 4096, arrangement n z = b := by
  refine ⟨arrangement_inj n hn, ?_⟩
  intro b
  constructor
  · intro h
    obtain ⟨w,E⟩ := build_complete (N := n-2) (by omega) (expand b) h
    refine ⟨encode w, ?_⟩
    funext i j
    unfold arrangement
    rw [decode_encode, E i.val j.val (by omega) (by omega)]
    simp [expand]
  · rintro ⟨z,rfl⟩
    exact arrangement_optimal n hn z

#print axioms corners_exact
#print axioms exactly_4096
end RookMoves
