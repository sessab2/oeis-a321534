import Std

/-!
# Summing weights on separated diagonal lines

Each offset x gets an interval [x−1,x+1]. Their interiors are disjoint.
Sort the offsets and charge each weight to a monotone potential's increase
across its interval. The increases telescope. The second lemma computes
the error in using squared positive parts for this potential.
-/
namespace MonoQueens

def separated (x y : Int) : Prop := x + 2 ≤ y ∨ y + 2 ≤ x

private theorem same_sum {xs ys : List Int} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap x y zs => simp [Int.add_left_comm]
  | trans _ _ a b => exact a.trans b

theorem telescope (xs : List Int) (P w : Int → Int) (C : Int)
    (h : xs.Pairwise separated) (hC : 0 ≤ C)
    (range : ∀ x ∈ xs, 0 ≤ P (x-1) ∧ P (x+1) ≤ C)
    (cost : ∀ x ∈ xs, 56 * w x ≤ P (x+1) - P (x-1))
    (mono : ∀ x ∈ xs, ∀ y ∈ xs, x+2 ≤ y → P (x+1) ≤ P (y-1)) :
    56 * (xs.map w).sum ≤ C := by
  let le := fun i j : Int => decide (i ≤ j)
  have p := List.mergeSort_perm xs le
  have sorted := List.sorted_mergeSort (le:=le)
    (by simp [le]; omega) (by simp [le]; omega) xs
  have hs := (p.pairwise_iff (fun h => Or.symm h)).mpr h
  have order : (xs.mergeSort le).Pairwise fun i j => i + 2 ≤ j :=
    (sorted.and hs).imp (by simp [le]; omega)
  rw [← same_sum (p.map w), ← Int.add_zero (56 * _)]
  -- L is the potential at the end of the preceding interval.
  suffices aux : ∀ (ys : List Int) (L : Int), ys ⊆ xs →
      (ys.Pairwise fun i j => i + 2 ≤ j) → L ≤ C →
      (∀ x ∈ ys, L ≤ P (x-1)) → 56 * (ys.map w).sum + L ≤ C by
    exact aux _ 0 p.subset order hC (fun x hx => (range x (p.subset hx)).1)
  intro ys
  induction ys with
  | nil => simp
  | cons x ys ih =>
    intro L sub ho _ hl
    have xm : x ∈ xs := sub (by simp)
    have sub' : ys ⊆ xs := fun _ hy => sub (List.mem_cons_of_mem _ hy)
    obtain ⟨hx,hy⟩ := List.pairwise_cons.mp ho
    have tail := ih _ sub' hy (range x xm).2 (fun y hm => mono x xm y (sub' hm) (hx y hm))
    have start := hl x (by simp)
    have jump := cost x xm
    rw [List.map_cons, List.sum_cons]
    omega

/-- Only an interval crossing the bend can contribute an error, at most 14². -/
theorem hinge_estimate (t : Int) :
    56 * max 0 t ≤ max 0 (t+14)^2 - max 0 (t-14)^2 ∧
    max 0 (t+14)^2 - max 0 (t-14)^2 ≤ 56 * max 0 t + if t < 14 ∧ -14 < t then 196 else 0 := by
  have zero : (0:Int)^2 = 0 := by decide
  have delta : (t+14)^2 - (t-14)^2 = 56*t := by grind
  have mid : ∀ z : Int, 0 ≤ z → z ≤ 14 → 0 ≤ z^2 ∧ z^2 ≤ 196 := by
    intro z a b
    rw [show z^2 = z*z by grind]
    exact ⟨Int.mul_nonneg a a, Int.mul_le_mul b b a (by decide)⟩
  by_cases inside : t < 14 ∧ -14 < t
  · rw [if_pos inside, Int.max_eq_right (by omega : 0 ≤ t+14),
      Int.max_eq_left (by omega : t-14 ≤ 0)]
    by_cases h : t ≤ 0
    · have := mid (t+14) (by omega) (by omega)
      omega
    have := mid (14-t) (by omega) (by omega)
    have : (14-t)^2 = (t-14)^2 := by grind
    omega
  rw [if_neg inside]
  by_cases h : t ≤ -14
  · rw [Int.max_eq_left (by omega : t+14 ≤ 0), Int.max_eq_left (by omega : t-14 ≤ 0)]
    omega
  rw [Int.max_eq_right (by omega : 0 ≤ t+14), Int.max_eq_right (by omega : 0 ≤ t-14)]
  omega

#print axioms telescope
#print axioms hinge_estimate

end MonoQueens
