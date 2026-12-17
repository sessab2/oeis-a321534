import MonoQueens

/-!
# Nonattacking queens on squares of one color

Files and ranks start at zero. The color is the parity of their sum,
with black = 0 (OEIS A352241) and white = 1 (OEIS A352426).
-/
namespace MonoQueens

abbrev Cell := Nat × Nat

structure Legal (n color : Nat) (ps : List Cell) : Prop where
  squares : ∀ p ∈ ps, p.1 < n ∧ p.2 < n ∧ (p.1 + p.2) % 2 = color
  safe : ps.Pairwise (fun p q =>
    p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ p.1 + p.2 ≠ q.1 + q.2 ∧ p.1 + q.2 ≠ q.1 + p.2)

variable {n color : Nat} {ps : List Cell}

/-- Center the coordinates and double the axes. The diagonal indices already
differ by at least two since all occupied squares have the same color. -/
theorem queen_bound (h : Legal n color ps) :
    19*n*ps.length ≤ 15*n*n + 28 := by
  let x (p : Cell) : Int := 2*(p.1 : Int) + 1 - n
  let y (p : Cell) : Int := 2*(p.2 : Int) + 1 - n
  let d (p : Cell) : Int := (p.1 : Int) + p.2 + 1 - n
  let e (p : Cell) : Int := (p.1 : Int) - p.2
  have b : 19*(n : Int)*ps.length ≤ 15*(n : Int)*n + 28 := by
    refine weight_bound n ps x y d e (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro p hp; have := h.squares p hp; unfold x; omega
    · intro p hp; have := h.squares p hp; unfold y; omega
    · intro p _; unfold x y d; omega
    · intro p _; unfold x y e; omega
    all_goals
      rw [List.pairwise_map]
      apply h.safe.imp_of_mem
      intro p q hp hq hpq
      have a := h.squares p hp
      have b := h.squares q hq
      simp only [separated, x, y, d, e]
      omega
  exact Int.ofNat_le.mp (by simpa using b)

/-- From side 25 the error term is too small to affect integer rounding. -/
theorem queen_floor (hn : 25 ≤ n) (h : Legal n color ps) :
    ps.length ≤ 15*n / 19 := by
  have b := queen_bound h
  have f : n * (19 * ps.length) ≤ n * (15 * n) + 28 := by
    simpa [Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_comm] using b
  by_cases ok : 19*ps.length ≤ 15*n
  · omega
  have low : 15*n+1 ≤ 19*ps.length := by omega
  have c := Nat.mul_le_mul_left n low
  rw [Nat.mul_add, Nat.mul_one] at c
  -- A gap of one would require n = 5 modulo 19 and n ≤ 28.
  have high : 15*n+2 ≤ 19*ps.length := by omega
  have d := Nat.mul_le_mul_left n high
  rw [Nat.mul_add] at d
  omega

/-- The prediction printed in A352241, already refuted at sides 52 and 57. -/
def prediction (n : Nat) : Nat :=
  let q := 4*(n/5)
  if n%5 = 0 then q-1 else if n%5 = 1 then q else if n%5 = 4 then q+2 else q+1

theorem refute_by_residue (h : Legal n 0 ps)
    (hn : (n%5 = 0 ∧ 100 ≤ n) ∨ (n%5 = 1 ∧ 81 ≤ n) ∨ (n%5 = 2 ∧ 62 ≤ n) ∨
          (n%5 = 3 ∧ 138 ≤ n) ∨ (n%5 = 4 ∧ 119 ≤ n)) :
    ps.length < prediction n := by
  have := queen_floor (by omega) h
  dsimp [prediction]
  repeat first | split | omega

theorem refute_formula (hn : 134 ≤ n) (h : Legal n 0 ps) :
    ps.length < prediction n :=
  refute_by_residue h (by omega)

#print axioms queen_bound
#print axioms queen_floor
#print axioms refute_by_residue
#print axioms refute_formula

end MonoQueens
