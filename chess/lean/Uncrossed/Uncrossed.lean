import Std

/-!
Noncrossing knight paths, OEIS A003192.  Coordinates begin at zero.
A segment is split at vertical grid lines.  Each resulting piece spans
one column.  Heights at the two ends are doubled to keep them integral.
-/
namespace Uncrossed

abbrev Point := Nat × Nat

def Knight (p q : Point) : Prop :=
  ((p.1 + 1 = q.1 ∨ q.1 + 1 = p.1) ∧ (p.2 + 2 = q.2 ∨ q.2 + 2 = p.2)) ∨
  ((p.1 + 2 = q.1 ∨ q.1 + 2 = p.1) ∧ (p.2 + 1 = q.2 ∨ q.2 + 1 = p.2))

def Forward (p q : Point) (x a b : Nat) : Prop :=
  (p.1 + 1 = q.1 ∧ x = p.1 ∧ a = 2*p.2 ∧ b = 2*q.2) ∨
  (p.1 + 2 = q.1 ∧
    ((x = p.1 ∧ a = 2*p.2 ∧ b = p.2 + q.2) ∨
     (x = p.1+1 ∧ a = p.2 + q.2 ∧ b = 2*q.2)))

def Piece (p q : Point) (x a b : Nat) : Prop :=
  Forward p q x a b ∨ Forward q p x a b

structure Path (n len : Nat) (p : Nat → Point) : Prop where
  inside : ∀ i, i ≤ len → (p i).1 < n ∧ (p i).2 < n
  simple : ∀ i j, i ≤ len → j ≤ len → p i = p j → i = j
  move : ∀ i, i < len → Knight (p i) (p (i+1))
  order : ∀ i j, i < len → j < len → ∀ x a b c d,
    Piece (p i) (p (i+1)) x a b → Piece (p j) (p (j+1)) x c d →
    ((a ≤ c ∧ b ≤ d) ∨ (c ≤ a ∧ d ≤ b)) ∧ (a = c → a%2 = 1 → b = d)

def length (w : Nat) := 2*w + 5

/-- One pair of sweeps, its right turn, and its left turn. -/
def pos (w t j : Nat) : Point :=
  if j ≤ w then (j+2,3*t+2+2*(j%2))
  else if j = w+1 then (w+3,3*t)
  else if j = w+2 then (w+4,3*t+2)
  else if j ≤ 2*w+3 then (2*w+5-j,3*t+3+2*((2*w+3-j)%2))
  else if j = 2*w+4 then (0,3*t+4)
  else (2,3*t+5)

set_option maxHeartbeats 1200000

private theorem unique {w t u i j : Nat} (hi : i < length w) (hj : j < length w)
    (he : pos w t i = pos w u j) : t = u ∧ i = j := by
  unfold length at *
  unfold pos at he
  repeat' split at he
  all_goals simp only [Prod.mk.injEq] at he <;> omega

private theorem inside {w t j n : Nat} (hw : w+5 ≤ n) (ht : 3*t+6 ≤ n) :
    (pos w t j).1 < n ∧ (pos w t j).2 < n := by
  unfold pos
  repeat' split
  all_goals simp only <;> omega

/-- All the pieces used in a single strip, with doubled heights. -/
def Allowed (w t x a b : Nat) : Prop :=
  (2 ≤ x ∧ x < w+2 ∧ a%2=0 ∧
    ((x%2=0 ∧ b = a+4) ∨ (x%2=1 ∧ a = b+4))) ∨
  (x = w+2 ∧ ((a=6*t+4 ∧ b=6*t) ∨ (a=6*t+6 ∧ b=6*t+5))) ∨
  (x = w+3 ∧ ((a=6*t ∧ b=6*t+4) ∨ (a=6*t+5 ∧ b=6*t+4))) ∨
  (x = 0 ∧ a=6*t+8 ∧ (b=6*t+7 ∨ b=6*t+9)) ∨
  (x = 1 ∧ ((a=6*t+7 ∧ b=6*t+6) ∨ (a=6*t+9 ∧ b=6*t+10)))

private theorem compatible {w t u x a b c d : Nat}
    (h : Allowed w t x a b) (g : Allowed w u x c d) :
    ((a ≤ c ∧ b ≤ d) ∨ (c ≤ a ∧ d ≤ b)) ∧ (a = c → a%2 = 1 → b = d) := by
  unfold Allowed at *
  rcases h with h|h|h|h|h <;> rcases g with g|g|g|g|g <;> omega

private theorem step {w t j : Nat} (he : w%2=0) (hj : j < length w) :
    Knight (pos w t j) (pos w t (j+1)) ∧
    ∀ x a b, Piece (pos w t j) (pos w t (j+1)) x a b → Allowed w t x a b := by
  unfold length at hj
  unfold pos
  repeat' split
  all_goals try omega
  all_goals
    constructor
    · simp only [Knight, true_or, true_and, or_true] <;> omega
    · intro x a b h
      simp only [Piece, Forward] at h
      unfold Allowed
      rcases h with (h|⟨hs,h|h⟩)|(h|⟨hs,h|h⟩)
      all_goals first
        | left; omega
        | right; left; omega
        | right; right; left; omega
        | right; right; right; left; omega
        | right; right; right; right; omega

def walk (w i : Nat) := pos w (i / length w) (i % length w)

private theorem length_pos (w : Nat) : 0 < length w := by unfold length; omega

private theorem next_pos (w i : Nat) :
    walk w (i+1) = pos w (i / length w) (i % length w + 1) := by
  have hp := length_pos w
  have h := Nat.mod_lt i hp
  have hi := Nat.mod_add_div i (length w)
  rw [Nat.mul_comm] at hi
  unfold walk
  by_cases hnext : i % length w + 1 < length w
  · have hid : i+1 = (i % length w + 1) + (i / length w) * length w := by omega
    rw [hid, Nat.add_mul_div_right _ _ hp, Nat.add_mul_mod_self_right,
      Nat.div_eq_of_lt hnext, Nat.mod_eq_of_lt hnext, Nat.zero_add]
  · have hid : i+1 = (i / length w + 1) * length w := by rw [Nat.add_mul, Nat.one_mul]; omega
    rw [hid, Nat.mul_div_cancel _ hp, Nat.mul_mod_left]
    rw [show i % length w + 1 = length w by omega]
    simp only [length, pos, Nat.zero_le, if_true]
    repeat' split
    all_goals simp only [Prod.mk.injEq, true_and] <;> omega

/-- The path fits a rectangle with width w+5 and height 3k+3. -/
theorem construction {w k n : Nat} (he : w%2=0) (hw : w+5 ≤ n) (hk : 3*k+3 ≤ n) :
    Path n (k * length w) (walk w) := by
  have hp := length_pos w
  constructor
  · intro i hi
    rcases Nat.lt_or_eq_of_le hi with hlt|rfl
    · have h := (Nat.div_lt_iff_lt_mul hp).mpr hlt
      exact inside hw (by omega)
    · unfold walk
      rw [Nat.mul_div_cancel _ hp, Nat.mul_mod_left]
      simp [pos]
      omega
  · intro i j _ _ h
    obtain ⟨h₁,h₂⟩ := unique (Nat.mod_lt i hp) (Nat.mod_lt j hp) h
    have hi := Nat.div_add_mod i (length w)
    rw [h₁,h₂,Nat.div_add_mod] at hi
    exact hi.symm
  · intro i _
    rw [next_pos]
    exact (step (t:=i / length w) he (Nat.mod_lt _ hp)).1
  · intro i j _ _ x a b c d hi hj
    rw [next_pos] at hi hj
    exact compatible ((step (t:=i / length w) he (Nat.mod_lt i hp)).2 x a b hi)
      ((step (t:=j / length w) he (Nat.mod_lt j hp)).2 x c d hj)

def lower (n : Nat) : Nat := ((n-3)/3)*(4*((n-5)/2)+5)

theorem bound (n : Nat) (hn : 1 ≤ n) : ∃ p, Path n (lower n) p := by
  by_cases h : n ≥ 5
  · have hid : lower n = ((n-3)/3) * length (2*((n-5)/2)) := by
      unfold lower length
      congr 1
      omega
    rw [hid]
    exact ⟨_, construction (by omega) (by omega) (by omega)⟩
  · have hid : lower n = 0 := by
      unfold lower
      rw [show (n-3)/3 = 0 by omega, Nat.zero_mul]
    rw [hid]
    exact ⟨fun _ => (0,0), fun _ _ => ⟨hn,hn⟩, fun _ _ h₁ h₂ _ => by omega,
      fun _ h₁ => by omega, fun _ _ h₁ => by omega⟩

#print axioms construction
#print axioms bound
end Uncrossed
