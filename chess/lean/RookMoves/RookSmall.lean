import RooksComplete

/-!
# The first six orders of A278211

For each order use a potential v(i) for each line. Every rook at (i,j)
adds v(j)-v(i) to twice its row score and v(i)-v(j) to twice its column
score. These changes cancel on every board. The adjusted line bounds
are checked exhaustively on binary strings of at most six bits.
-/
namespace RookMoves.Small

def transfer (n : Nat) (v : Nat → Nat) (b : Grid) :=
  total n (fun i => total n (fun j => v j * bit (b i j)))

def adjusted (n : Nat) (v c : Nat → Nat) (i : Nat) (l : Line) : Prop :=
  2*lineMoves (n-2) l + total n (fun j => v j * bit (l j)) ≤
    2*c i + total n (fun j => v i * bit (l j))

instance (n : Nat) (v c : Nat → Nat) (i : Nat) (l : Line) :
    Decidable (adjusted n v c i l) := by unfold adjusted; infer_instance

theorem horizontal_eq (n : Nat) (hn : 2 ≤ n) (b : Grid) :
    horizontal (n-2) b = total n (fun i => lineMoves (n-2) (b i)) := by
  obtain ⟨m,rfl⟩ : ∃ m, n=m+2 := ⟨n-2, by omega⟩
  simp only [show m+2-2=m by omega, horizontal, mid]
  rw [total, total_head]
  omega

theorem twice (n : Nat) (f : Nat → Nat) :
    total n (fun i => 2*f i) = 2*total n f := by
  simp only [Nat.two_mul, total_add]

theorem adjusted_total (n : Nat) (hn : 2 ≤ n) (v c : Nat → Nat)
    (H : ∀ i, i < n → ∀ l, adjusted n v c i l) (b : Grid) :
    2 * horizontal (n-2) b + transfer n v b ≤
    2 * total n c + transfer n v (tr b) := by
  rw [horizontal_eq n hn b, ← twice, ← twice]
  unfold transfer
  rw [total_swap n n (fun i j => v j * bit (tr b i j)), ← total_add, ← total_add]
  exact total_le (fun i hi => H i hi (b i))

def potential (n i : Nat) : Nat :=
  let d := min i (n-1-i)
  match n with
  | 4 => if d = 0 then 0 else 1
  | 5 => if d = 0 then 0 else 2
  | 6 => if d = 0 then 0 else if d = 1 then 2 else 3
  | _ => 0

def cap (n i : Nat) : Nat :=
  let d := min i (n-1-i)
  match n with
  | 2 => 1
  | 3 => 2
  | 4 => if d = 0 then 4 else 3
  | 5 => if d = 0 then 6 else 4
  | 6 => if d = 0 then 8 else if d = 1 then 6 else 5
  | _ => 0

def bits (a b c d e f : Bool) : Line
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | _ => f

set_option maxHeartbeats 2000000 in
theorem table :
    ∀ m : Fin 5, ∀ i : Fin (m.val+2), ∀ a b c d e f : Bool,
      adjusted (m.val+2) (potential (m.val+2)) (cap (m.val+2)) i.val
        (bits a b c d e f) := by
  decide +kernel


theorem certified (n : Nat) (hn : 2 ≤ n) (h6 : n ≤ 6)
    (i : Nat) (hi : i < n) (l : Line) : adjusted n (potential n) (cap n) i l := by
  obtain ⟨m,rfl⟩ : ∃ m, n=m+2 := ⟨n-2, by omega⟩
  let g := bits (l 0) (l 1) (l 2) (l 3) (l 4) (l 5)
  have E : ∀ j, j < m+2 → g j = l j := by
    intro j hj
    have e : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by omega
    rcases e with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  have P : adjusted (m+2) (potential (m+2)) (cap (m+2)) i g :=
    table ⟨m,by omega⟩ ⟨i,hi⟩ _ _ _ _ _ _
  have Q : lineMoves (m+2-2) g = lineMoves (m+2-2) l := by
    unfold lineMoves
    rw [along_congr (N := m+2-2) (f := g) (g := l) (fun x hx => E x (by omega)),
        along_congr (N := m+2-2) (f := rev (m+2-2) g) (g := rev (m+2-2) l)
        (fun x _ => E _ (by omega))]
  have R : ∀ w : Nat → Nat,
      total (m+2) (fun j => w j * bit (g j)) =
      total (m+2) (fun j => w j * bit (l j)) := by
    intro w
    apply total_congr
    intro j hj
    rw [E j hj]
  unfold adjusted at P ⊢
  rw [Q, R (potential (m+2)), R (fun _ => potential (m+2) i)] at P
  exact P

def answer (n : Nat) : Nat :=
  match n with
  | 0 | 1 => 0
  | 2 => 4
  | 3 => 12
  | 4 => 28
  | 5 => 48
  | 6 => 76
  | _ => 4*(n-2)^2 + 8

def sample (n : Nat) : Grid := fun x y =>
  match n with
  | 2 | 3 => decide (x+y=n-1)
  | 4 => decide ((x = 0 ∨ x = 3) ∧ (y = 0 ∨ y = 3) ∨ x+y=3)
  | 5 => match x with
    | 0 => decide (y=1 ∨ y=4)
    | 1 => decide (y=0 ∨ y=3)
    | 2 => decide (y=2)
    | 3 => decide (y=1)
    | _ => decide (y=0 ∨ y=4)
  | 6 => match x with
    | 0 | 4 => decide (y=1 ∨ y=5)
    | 1 | 5 => decide (y=0 ∨ y=4)
    | 2 => decide (y=3)
    | _ => decide (y=2)
  | _ => false

def witness (n : Nat) : Board n := fun i j => sample n i.val j.val

theorem small_max (n : Nat) (hn : 2 ≤ n) (h6 : n ≤ 6) :
    score (witness n) = answer n ∧ ∀ b : Board n, score b ≤ answer n := by
  have H : score (witness n) = answer n ∧ 2 * total n (cap n) = answer n := by
    have g : n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 := by omega
    rcases g with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  refine ⟨H.1, ?_⟩
  intro b
  have A := adjusted_total n hn _ _ (certified n hn h6) (expand b)
  have B := adjusted_total n hn _ _ (certified n hn h6) (tr (expand b))
  rw [show tr (tr (expand b)) = expand b by rfl] at B
  rw [score, moves, ← H.2]
  omega

/-- A one-square or empty board admits no moves. For all larger orders
the line scan in RooksComplete applies directly. -/
def legalMoves {n : Nat} (b : Board n) := if n < 2 then 0 else score b

def champion (n : Nat) : Board n := if n ≤ 6 then witness n else border n

/-- A278211 for every order, including the first six. -/
theorem all_orders (n : Nat) :
    legalMoves (champion n) = answer n ∧ ∀ b : Board n, legalMoves b ≤ answer n := by
  by_cases h : n < 2
  · have e : n=0 ∨ n=1 := by omega
    rcases e with rfl|rfl <;> simp [legalMoves, answer]
  simp only [legalMoves, h, if_false, champion]
  split
  · next h6 => exact small_max n (by omega) h6
  · next h6 =>
    have E : answer n = 4*(n-2)^2 + 8 := by
      obtain ⟨m,rfl⟩ : ∃ m, n=m+7 := ⟨n-7,by omega⟩
      rfl
    rw [E]
    exact oeis_A278211 n (by omega)

#print axioms table
#print axioms all_orders
end RookMoves.Small
