import Uncrossed

/-!
A finite verifier for the open knight paths in A003192.
An independent beam search recovered the 61-move path attributed to
Bernard Lemaire (1976). See literature/knight.md for the coordinate match.
This file verifies one path. The exhaustive search runs separately in C++.
-/
namespace Uncrossed

private abbrev Strip := Nat × Nat × Nat

/-- Split a rightward move into one or two pieces, recording doubled heights. -/
private def splitMove (p q : Point) : List Strip :=
  if p.1 + 1 = q.1 then [(p.1, 2*p.2, 2*q.2)]
  else if p.1 + 2 = q.1 then
    [(p.1, 2*p.2, p.2+q.2), (p.1+1, p.2+q.2, 2*q.2)]
  else []

private theorem covers {p q : Point} {x a b : Nat} (h : Forward p q x a b) :
    (x, a, b) ∈ splitMove p q := by
  rcases h with ⟨h, rfl, rfl, rfl⟩ | ⟨h, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩
  all_goals simp [splitMove, ← h]

private def strips (p : Nat → Point) (k : Nat) :=
  (List.range k).flatMap fun i =>
    splitMove (p i) (p (i+1)) ++ splitMove (p (i+1)) (p i)

private theorem recorded {p : Nat → Point} {k i x a b : Nat} (hi : i < k)
    (h : Piece (p i) (p (i+1)) x a b) : (x, a, b) ∈ strips p k := by
  apply List.mem_flatMap.mpr
  refine ⟨i, List.mem_range.mpr hi, List.mem_append.mpr ?_⟩
  exact Or.imp covers covers h

private def ordered (s t : Strip) : Bool :=
  let (x, a, b) := s
  let (y, c, d) := t
  if x = y then
    decide (((a ≤ c ∧ b ≤ d) ∨ (c ≤ a ∧ d ≤ b)) ∧ (a = c → a%2 = 1 → b = d))
  else true

private instance (p q : Point) : Decidable (Knight p q) := by
  unfold Knight
  infer_instance

def checkPath (n k : Nat) (p : Nat → Point) : Bool :=
  let visits := List.range (k+1)
  let parts := strips p k
  (visits.all fun i => decide ((p i).1 < n ∧ (p i).2 < n)) &&
  (visits.all fun i => visits.all fun j => decide (p i = p j → i = j)) &&
  ((List.range k).all fun i => decide (Knight (p i) (p (i+1)))) &&
  (parts.all fun s => parts.all (ordered s))

theorem of_checkPath {n k : Nat} {p : Nat → Point} (h : checkPath n k p = true) :
    Path n k p := by
  simp only [checkPath, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    Nat.lt_succ_iff, decide_eq_true_eq] at h
  obtain ⟨⟨⟨inside, simple⟩, move⟩, order⟩ := h
  refine ⟨inside, fun i j hi hj => simple i hi j hj, move, ?_⟩
  intro i j hi hj x a b c d h₁ h₂
  simpa only [ordered, if_true, decide_eq_true_eq] using order _ (recorded hi h₁) _ (recorded hj h₂)

/-- A 61-move example. Each entry is a (column, row), starting from zero. -/
def tenSquares : List Point :=
  [(1,4), (0,6), (2,5), (1,7), (0,9), (2,8), (4,9), (3,7),
   (1,8), (2,6), (3,4), (1,5), (2,3), (0,4), (1,2), (0,0),
   (2,1), (1,3), (3,2), (2,4), (4,3), (3,5), (5,4), (4,6),
   (6,5), (5,7), (3,6), (4,8), (6,9), (7,7), (5,8), (6,6),
   (7,4), (5,5), (6,3), (4,4), (5,2), (3,3), (4,1), (2,2),
   (3,0), (5,1), (7,0), (6,2), (8,1), (7,3), (9,2), (8,4),
   (7,6), (9,5), (8,7), (9,9), (7,8), (8,6), (6,7), (7,5),
   (8,3), (6,4), (7,2), (5,3), (6,1), (4,2)]

def tenPath (i : Nat) := tenSquares.getD i (0,0)

set_option maxHeartbeats 8000000 in
theorem ten : Path 10 61 tenPath := by
  apply of_checkPath
  decide +kernel

#print axioms of_checkPath
#print axioms ten
end Uncrossed
