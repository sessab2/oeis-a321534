import RookCount
import RookDiagonal

/-!
# Optimal rook placements have eight distinct images for every n ≥ 4
-/

namespace RookTheorem

open RookSmall RookSwap

/-- A legal maximizer exists at every order. -/
theorem optimum_exists (n : Nat) : ∃ p, Optimal n p := by
  have idBoard : Board n (List.range n) := List.Perm.refl _
  have hi := (maximum_le_iff n (maximum n)).mp (Nat.le_refl _)
  by_cases zero : maximum n = 0
  · exact ⟨List.range n, idBoard, fun z hz => by have := hi z hz; omega⟩
  · by_cases attained : ∃ p, Board n p ∧ score p = maximum n
    · obtain ⟨p, hp, eq⟩ := attained
      exact ⟨p, hp, fun z hz => by rw [eq]; exact hi z hz⟩
    · have smaller : maximum n ≤ maximum n - 1 := by
        apply (maximum_le_iff _ _).mpr
        intro z hz
        have ne : score z ≠ maximum n := fun e => attained ⟨z, hz, e⟩
        have := hi z hz
        omega
      omega

/-- The statement concerns each optimal placement, including all ties. -/
theorem asymmetric (n : Nat) (hn : 4 ≤ n) : AsymmetricOptima n := by
  by_cases hi : n ≤ 8
  · exact small_asymmetry n hn hi
  · have h : 9 ≤ n := by omega
    exact Images.large_asymmetry n h
      (fun _ opt symm => Diagonal.half_excluded h opt symm)
      (fun _ opt inv => Diagonal.excluded h opt inv)

/-- Each of the eight images is optimal and all eight are different. -/
theorem eight_images (n : Nat) (hn : 4 ≤ n) (p : List Nat) (hp : Optimal n p) :
    (images p).length = 8 ∧ (images p).Nodup ∧ ∀ q ∈ images p, Optimal n q :=
  ⟨rfl, asymmetric n hn p hp, fun _ hq => (Images.images_closed hp hq).1⟩

/-- Count all optimal placements. -/
abbrev A321532 (n : Nat) : Nat := (counts n).2.1

/-- Count optimal placements that are least among their eight images. -/
abbrev A321534 (n : Nat) : Nat := (counts n).2.2

/-- A321532(n) = 8 A321534(n) at every order n ≥ 4. -/
theorem count_relation (n : Nat) (hn : 4 ≤ n) : A321532 n = 8 * A321534 n :=
  Count.counts_eq n (asymmetric n hn)

/-- The quotient formula in the OEIS conjecture. -/
theorem oeis_A321534 (n : Nat) (hn : 4 ≤ n) : A321534 n = A321532 n / 8 := by
  have := count_relation n hn
  omega

#check eight_images
#check count_relation
#check oeis_A321534
#print axioms optimum_exists
#print axioms asymmetric
#print axioms eight_images
#print axioms count_relation
#print axioms oeis_A321534

end RookTheorem
