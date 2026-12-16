import Counts

/-!
# Generating functions for short tours

Multiplying a formal series by (1-X)^3 takes the third backward difference
of its coefficients. In Knight.GF the numerator is a list in ascending
degree, starting at degree zero.
-/

namespace Walks
open Knight

def shortMoves (ds : List Pt) : Prop :=
  ∀ d ∈ ds, -2 ≤ d.1 ∧ d.1 ≤ 2 ∧ -2 ≤ d.2 ∧ d.2 ≤ 2

theorem left_short : shortMoves leftDirs := by
  simp [shortMoves, leftDirs]

theorem combined_short : shortMoves allDirs := by
  simp [shortMoves, allDirs]

/-- A single formula for every row, including lengths beyond the nine examples. -/
theorem every_row {ds : List Pt} (hd : shortMoves ds) (k n : Nat) (hn : 2*k ≤ n) :
    (count ds k n : Int) =
      ((boxes ds k).length : Int)*n*n - (linear (boxes ds k) : Int)*n + constant (boxes ds k) := by
  rw [count_eq]
  apply polynomial _ hn
  unfold bounded boxes
  apply List.all_eq_true.mpr
  intro d h
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
  exact decide_eq_true (extent_bound hd hp)

/-- The same recurrence holds for each length and both pieces. -/
theorem every_recurrence {ds : List Pt} (hd : shortMoves ds)
    (k n : Nat) (hn : 2*k+2 < n) :
    (count ds k n : Int) = 3*(count ds k (n-1) : Int)
      - 3*(count ds k (n-2) : Int) + count ds k (n-3) := by
  have h := third_of_quadratic (every_row hd k) hn
  rw [third, if_pos (show 1 ≤ n by omega), if_pos (show 2 ≤ n by omega),
      if_pos (show 3 ≤ n by omega)] at h
  omega

/-- Every fixed-length sequence has denominator dividing (1-X)^3. -/
theorem every_series {ds : List Pt} (hd : shortMoves ds) (k : Nat) :
    ∃ num : List Int, num.length ≤ 2*k+3 ∧ GF (count ds k) num := by
  refine ⟨(List.range (2*k+3)).map (third (count ds k)), by simp, ?_⟩
  apply gf_of_quadratic (every_row hd k) (by simp)
  intro n hn
  rw [List.getElem?_eq_getElem (by simpa using hn)]
  simp

private theorem certify {a f : Nat → Nat} {B : Nat} {x y z : Int} {num : List Int}
    (agree : ∀ n, a n = f n)
    (poly : ∀ n, B ≤ n → (f n : Int) = x * n * n - y * n + z)
    (len : num.length ≤ B+3)
    (checked : ((List.range (B+3)).all fun n => third f n == num[n]?.getD 0) = true) :
    GF a num := by
  rw [funext agree]
  apply gf_of_quadratic poly len
  simpa only [List.all_eq_true, List.mem_range, beq_iff_eq] using checked

#print axioms every_row
#print axioms every_recurrence
#print axioms every_series

def num187173 : List Int := [0, 0, 0, 0, 16, 12, -4]

theorem gf187173 : GF (count leftDirs 2) num187173 :=
  certify A187173 tail187173 (by decide +kernel) (by decide +kernel)

#print axioms gf187173

def num187174 : List Int := [0, 0, 0, 0, 8, 24, 56, -8, -8]

theorem gf187174 : GF (count leftDirs 3) num187174 :=
  certify A187174 tail187174 (by decide +kernel) (by decide +kernel)

#print axioms gf187174

def num187175 : List Int := [0, 0, 0, 0, 0, 16, 88, 96, 48, -36, -12]

theorem gf187175 : GF (count leftDirs 4) num187175 :=
  certify A187175 tail187175 (by decide +kernel) (by decide +kernel)

#print axioms gf187175

def num187176 : List Int := [0, 0, 0, 0, 0, 0, 88, 232, 216, 144, -24, -72, -16]

theorem gf187176 : GF (count leftDirs 5) num187176 :=
  certify A187176 tail187176 (by decide +kernel) (by decide +kernel)

#print axioms gf187176

def num187177 : List Int := [0, 0, 0, 0, 0, 0, 16, 320, 544, 572, 340, 76, -172, -116, -20]

theorem gf187177 : GF (count leftDirs 6) num187177 :=
  certify A187177 tail187177 (by decide +kernel) (by decide +kernel)

#print axioms gf187177

def num187851 : List Int := [0, 0, 24, 232, 216, 32, -24]

theorem gf187851 : GF (count allDirs 2) num187851 :=
  certify A187851 tail187851 (by decide +kernel) (by decide +kernel)

#print axioms gf187851

def num187852 : List Int := [0, 0, 24, 1328, 3492, 2268, 256, -264, -96]

theorem gf187852 : GF (count allDirs 3) num187852 :=
  certify A187852 tail187852 (by decide +kernel) (by decide +kernel)

#print axioms gf187852

def num187853 : List Int := [0, 0, 0, 5328, 33792, 43696, 20928, 1896, -3352, -1736, -296]

theorem gf187853 : GF (count allDirs 4) num187853 :=
  certify A187853 tail187853 (by decide +kernel) (by decide +kernel)

#print axioms gf187853

def num187854 : List Int := [0, 0, 0, 16032, 244680, 569936, 469620, 185188, 2832, -41584, -25144, -7000, -800]

theorem gf187854 : GF (count allDirs 5) num187854 :=
  certify A187854 tail187854 (by decide +kernel) (by decide +kernel)

#print axioms gf187854

end Walks
