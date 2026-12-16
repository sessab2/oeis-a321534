import Std

/-!
# Order 19 witnesses for OEIS A321531 and A321532

This small file uses the same Board, direction, directionList, score,
Optimal, flipRows and images definitions as the all-orders symmetry project.
https://github.com/sessab2/oeis-a321534/blob/2594743/lean/RookSmall.lean

It certifies 24 different legal boards with score 80, using native_decide.
The upper bound and completeness of the list are separate C++ computations.
-/

namespace RookSmall

/-- Column i contains the rook in row p[i]. -/
def Board (n : Nat) (p : List Nat) : Prop := p.Perm (List.range n)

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

/-- The rows are zero-based, in increasing order of column. -/
def representatives : List (List Nat) := [
  [0, 11, 2, 17, 4, 18, 10, 16, 8, 14, 13, 12, 5, 3, 15, 7, 9, 6, 1],
  [1, 5, 7, 15, 14, 0, 3, 13, 9, 17, 18, 10, 11, 6, 12, 4, 16, 2, 8],
  [2, 5, 4, 15, 8, 14, 9, 17, 11, 3, 0, 18, 13, 10, 6, 16, 1, 12, 7]]

def placements := representatives.flatMap images

def audit19 : Bool :=
  decide (placements.length = 24 ∧ placements.Nodup) &&
  placements.all fun p => p.isPerm (List.range 19) && decide (score p = 80)

theorem checked19 : audit19 = true := by native_decide

theorem twenty_four :
    placements.length = 24 ∧ placements.Nodup ∧
    ∀ p ∈ placements, Board 19 p ∧ score p = 80 := by
  obtain ⟨h, hall⟩ := Bool.and_eq_true_iff.mp checked19
  have hh : placements.length = 24 ∧ placements.Nodup := of_decide_eq_true h
  refine ⟨hh.1, hh.2, ?_⟩
  intro p hp
  obtain ⟨legal, sc⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hall p hp)
  exact ⟨List.isPerm_iff.mp legal, of_decide_eq_true sc⟩

theorem lower_bound (p : List Nat) (opt : Optimal 19 p) : 80 ≤ score p := by
  have h : representatives.head! ∈ placements := by native_decide
  obtain ⟨legal, sc⟩ := twenty_four.2.2 _ h
  exact sc ▸ opt.2 _ legal

#check twenty_four
#check lower_bound
#print axioms twenty_four
#print axioms lower_bound

end RookSmall
