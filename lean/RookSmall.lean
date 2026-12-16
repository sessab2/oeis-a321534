import Std

/-!
# The finite base cases of the rook asymmetry problem

The order is the actual side length. Rows and columns start at 0.
All seven nonidentity symmetries are tested by requiring eight pairwise distinct images.
The closed computations below use Lean's native_decide and therefore rely
on the Lean compiler and runtime. The permutation completeness proof is
independent of these computations.
-/

namespace RookSmall

/-- Column i contains the rook in row p[i]. -/
def Board (n : Nat) (p : List Nat) : Prop := p.Perm (List.range n)

/-- Place the remaining rows in the next k columns, exhausting the rows. -/
def arrange : Nat → List Nat → List (List Nat)
  | 0, [] => [[]]
  | 0, _ :: _ => []
  | k+1, rows =>
      rows.flatMap fun a => (arrange k (rows.erase a)).map (fun t => a :: t)

theorem mem_arrange (k : Nat) (rows p : List Nat) :
    p ∈ arrange k rows ↔ p.length = k ∧ p.Perm rows := by
  induction k generalizing rows p with
  | zero =>
    cases rows <;> cases p <;> simp [arrange]
  | succ k ih =>
    cases p with
    | nil => simp [arrange, List.mem_flatMap]
    | cons a t =>
      rw [arrange, List.mem_flatMap, List.cons_perm_iff_perm_erase]
      constructor
      · rintro ⟨x, hx, h⟩
        obtain ⟨u, hu, e⟩ := List.mem_map.mp h
        obtain ⟨ex, eu⟩ := List.cons.inj e
        subst x u
        obtain ⟨hl, hp⟩ := (ih _ _).mp hu
        exact ⟨by rw [List.length_cons, hl], hx, hp⟩
      · rintro ⟨hl, ha, hp⟩
        rw [List.length_cons] at hl
        exact ⟨a, ha, List.mem_map.mpr ⟨t, (ih _ _).mpr ⟨by omega, hp⟩, rfl⟩⟩

def boards (n : Nat) := arrange n (List.range n)

/-- No invalid placement is admitted, and no valid placement is skipped. -/
theorem mem_boards (n : Nat) (p : List Nat) :
    p ∈ boards n ↔ Board n p := by
  unfold boards Board
  rw [mem_arrange]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨h.length_eq.trans (List.length_range), h⟩

def direction (dx dy : Nat) : Nat × Nat :=
  let g := Nat.gcd dx dy
  (min dx dy / g, max dx dy / g)

/-- The loops visit all column pairs j < i exactly once. -/
def directionList (p : List Nat) : List (Nat × Nat) :=
  (List.range p.length).flatMap fun i =>
    (List.range i).map fun j =>
      direction (i-j) ((p[i]! - p[j]!) + (p[j]! - p[i]!))

/-- Distinct directions, ignoring sign, coordinate order and common scaling. -/
def score (p : List Nat) : Nat := (Std.HashSet.ofList (directionList p)).size

def Optimal (n : Nat) (p : List Nat) : Prop :=
  Board n p ∧ ∀ z, Board n z → score z ≤ score p

def flipRows (p : List Nat) : List Nat := p.map fun y => p.length - 1 - y

/-- The four choices of axis reversals, with and without transposition. -/
def images (p : List Nat) : List (List Nat) :=
  let t := (List.range p.length).map fun y => p.idxOf y
  [p, p.reverse, flipRows p, (flipRows p).reverse,
   t, t.reverse, flipRows t, (flipRows t).reverse]

/-- The conjectured pointwise property, without any size restriction. -/
def AsymmetricOptima (n : Nat) : Prop :=
  ∀ p, Optimal n p → (images p).Nodup

def audit (n hi : Nat) : Bool :=
  let bs := boards n
  (bs.any fun p => decide (score p = hi)) &&
  (bs.all fun p => decide (score p ≤ hi ∧
    (score p = hi → (images p).Nodup)))

theorem audit_sound {n hi : Nat} (h : audit n hi = true) :
    AsymmetricOptima n := by
  unfold audit at h
  obtain ⟨hex, hall⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨w, hw, he⟩ := List.any_eq_true.mp hex
  have eq : score w = hi := of_decide_eq_true he
  intro p hp
  have hb := hp.2 w ((mem_boards n w).mp hw)
  have hs : score p ≤ hi ∧ (score p = hi → (images p).Nodup) :=
    of_decide_eq_true ((List.all_eq_true.mp hall) p ((mem_boards n p).mpr hp.1))
  exact hs.2 (Nat.le_antisymm hs.1 (eq ▸ hb))

theorem order4 : audit 4 4 = true := by native_decide
theorem order5 : audit 5 6 = true := by native_decide
theorem order6 : audit 6 8 = true := by native_decide
theorem order7 : audit 7 11 = true := by native_decide
theorem order8 : audit 8 14 = true := by native_decide

theorem small_asymmetry (n : Nat) (lo : 4 ≤ n) (hi : n ≤ 8) :
    AsymmetricOptima n := by
  have hn : n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 := by omega
  rcases hn with h | h | h | h | h
  · subst n
    exact audit_sound order4
  · subst n
    exact audit_sound order5
  · subst n
    exact audit_sound order6
  · subst n
    exact audit_sound order7
  · subst n
    exact audit_sound order8

def uniqueBoards : List (List Nat) → List (List Nat)
  | [] => []
  | x :: xs => if x ∈ xs then uniqueBoards xs else x :: uniqueBoards xs

def scoredBoards (n : Nat) := (boards n).map fun p => (p, score p)

def maximum (n : Nat) : Nat :=
  (scoredBoards n).foldl (fun m x => max m x.2) 0

def winners (n : Nat) : List (List Nat) :=
  let hi := maximum n
  uniqueBoards (((scoredBoards n).filter fun x => x.2 == hi).map Prod.fst)

/-- Compute the three OEIS entries directly. For orbit counting, retain
    exactly the lexicographically least placement of each orbit. -/
def counts (n : Nat) : Nat × Nat × Nat :=
  let ws := winners n
  let reps := ws.filter fun p => (images p).all fun z => decide (p ≤ z)
  (maximum n, ws.length, reps.length)

theorem small_counts :
    (List.range 5).map (fun i => counts (i+4)) =
      [(4,8,1), (6,16,2), (8,168,21), (11,88,11), (14,592,74)] := by
  native_decide

#print axioms mem_boards
#print axioms audit_sound
#print axioms small_asymmetry
#print axioms small_counts

end RookSmall
