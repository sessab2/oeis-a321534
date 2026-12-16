import Std

/-!
# Counting translates from their spans

A pattern of horizontal and vertical spans w,h has exactly
(n-w)(n-h) translates on the board of side n. Natural subtraction makes
the contribution zero when the pattern does not fit. No property of the
move set, and no enumeration of patterns, is used in this file.
-/
namespace Knight

def placements (xs : List (Nat × Nat)) (n : Nat) : Nat :=
  (xs.map (fun d => (n-d.1)*(n-d.2))).sum

def linear (xs : List (Nat × Nat)) : Nat :=
  (xs.map (fun d => d.1+d.2)).sum

def constant (xs : List (Nat × Nat)) : Nat :=
  (xs.map (fun d => d.1*d.2)).sum

def bounded (xs : List (Nat × Nat)) (B : Nat) : Bool :=
  xs.all (fun d => decide (d.1 ≤ B ∧ d.2 ≤ B))

/-- Coefficient at degree n of (1-X)^3 times the series of a.
Terms with negative indices are zero. -/
def third (a : Nat → Nat) (n : Nat) : Int :=
  (a n : Int) - 3 * (if 1 ≤ n then (a (n-1) : Int) else 0)
              + 3 * (if 2 ≤ n then (a (n-2) : Int) else 0)
              -     (if 3 ≤ n then (a (n-3) : Int) else 0)

/-- The generating function is num(X)/(1-X)^3, read coefficient by coefficient.
The list starts with the constant term and is zero beyond its length. -/
def GF (a : Nat → Nat) (num : List Int) : Prop :=
  ∀ n, third a n = num[n]?.getD 0

def checkGF (xs : List (Nat × Nat)) (num : List Int) (B : Nat) : Bool :=
  bounded xs B && decide (num.length ≤ B+3) &&
  (List.range (B+3)).all (fun n => third (placements xs) n == num[n]?.getD 0)

variable {xs : List (Nat × Nat)} {B n : Nat} {num : List Int}

theorem polynomial (h : bounded xs B = true) (hn : B ≤ n) :
    (placements xs n : Int) = (xs.length : Int) * n * n - (linear xs : Int) * n + constant xs := by
  induction xs with
  | nil => simp [placements,linear,constant]
  | cons d xs ih =>
    simp only [bounded,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    have tail := ih h.2
    simp only [placements,linear,constant,List.map_cons,List.sum_cons,List.length_cons,
      Int.natCast_add,Int.natCast_mul,Int.ofNat_sub (Nat.le_trans h.1.1 hn),
      Int.ofNat_sub (Nat.le_trans h.1.2 hn)] at *
    grind


variable {f : Nat → Nat} {x y z : Int}

theorem third_eq (hn : 3 ≤ n) :
    third f n = (f n : Int) - 3*f (n-1) + 3*f (n-2) - f (n-3) := by
  rw [third, if_pos (show 1 ≤ n by omega), if_pos (show 2 ≤ n by omega), if_pos hn]

theorem quadratic_diff (x y z : Int) (hn : 3 ≤ n) :
    let Q := fun m : Nat => x*m*m - y*m + z
    Q n - 3*Q (n-1) + 3*Q (n-2) - Q (n-3) = 0 := by
  dsimp
  rw [Int.ofNat_sub (show 1 ≤ n by omega), Int.ofNat_sub (show 2 ≤ n by omega),
    Int.ofNat_sub hn]
  grind

/-- The third backward difference vanishes once all four arguments
are in the quadratic part of the sequence. -/
theorem third_of_quadratic
    (poly : ∀ n, B ≤ n → (f n : Int) = x * n * n - y * n + z)
    (hn : B+2 < n) : third f n = 0 := by
  rw [third_eq (by omega), poly _ (by omega), poly (n-1) (by omega),
      poly (n-2) (by omega), poly (n-3) (by omega)]
  exact quadratic_diff x y z (by omega)

theorem third_zero (h : bounded xs B = true) (hn : B+2 < n) :
    third (placements xs) n = 0 :=
  third_of_quadratic (fun _ t => polynomial h t) hn

/-- Once the formula holds from B onward, degrees 0 through B+2
are the only coefficients requiring a separate comparison. -/
theorem gf_of_quadratic
    (poly : ∀ n, B ≤ n → (f n : Int) = x * n * n - y * n + z)
    (len : num.length ≤ B+3)
    (init : ∀ n, n < B+3 → third f n = num[n]?.getD 0) : GF f num := by
  intro n
  by_cases early : n < B+3
  · exact init n early
  rw [third_of_quadratic poly (by omega), List.getElem?_eq_none (by omega)]
  rfl

theorem checkGF_sound (h : checkGF xs num B = true) : GF (placements xs) num := by
  simp only [checkGF,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.mem_range,beq_iff_eq] at h
  exact gf_of_quadratic (fun _ t => polynomial h.1.1 t) h.1.2 h.2

#print axioms polynomial
#print axioms third_zero
#print axioms gf_of_quadratic
#print axioms checkGF_sound
end Knight
