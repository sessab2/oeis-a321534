import RookBounds

/-!
A deterministic alternative to the random lower bound.

Let k = n/4. In the rectangle 0 ≤ i < k, k ≤ j < 3k, count pairs
with both 2*i+1 and 2*j+1 divisible by the odd integer 2*l+1. The
product of these counts is summed over 1 ≤ l < k. A telescoping integer
potential bounds this sum, without using the real numbers.
-/

namespace RookFamily
open RookBounds

def hits (a len h : Nat) :=
  total (fun t => if (2*(a+t)+1)%h = 0 then 1 else 0) len

def term (k j : Nat) :=
  hits 0 k (2*j+1) * hits k (2*k) (2*j+1)

def loss (k : Nat) := total (fun t => term k (t+1)) (k-1)

private theorem odd_residue {j x : Nat} (hv : (2*x+1)%(2*j+1) = 0) :
    (x+j+1)%(2*j+1) = 0 := by
  have m : (j+1)*(2*x+1) = (2*j+1)*x + (x+j+1) := by
    rw [Nat.mul_add, Nat.mul_one, Nat.add_mul j 1, Nat.add_mul (2*j) 1,
      Nat.one_mul, Nat.one_mul, Nat.mul_left_comm j 2, Nat.mul_assoc 2 j]
    omega
  have hd : ((2*j+1)*x + (x+j+1))%(2*j+1) = 0 := by
    rw [← m, Nat.mul_mod, hv, Nat.mul_zero, Nat.zero_mod]
  rw [Nat.mul_add_mod_self_left] at hd
  exact hd

private theorem hits_phase (a len j : Nat) :
    (2*j+1) * hits a len (2*j+1) + (a+j+len)%(2*j+1) ≤ len + 2*j := by
  let h := 2*j+1
  have hp : 0 < h := by omega
  induction len with
  | zero =>
    have hh : hits a 0 h = 0 := rfl
    change h * hits a 0 h + (a+j+0)%h ≤ _
    rw [hh, Nat.mul_zero]
    have := Nat.mod_lt (a+j+0) hp
    omega
  | succ t ih =>
    change h * hits a t h + (a+j+t)%h ≤ _ at ih
    change h * (hits a t h + (if (2*(a+t)+1)%h = 0 then 1 else 0)) +
      (a+j+(t+1))%h ≤ _
    have e : (a+j+(t+1))%h = ((a+j+t)%h+1)%h := by
      rw [Nat.mod_add_mod, Nat.add_assoc (a+j) t 1]
    have hm := Nat.mod_lt (a+j+t) hp
    rw [Nat.mul_add]
    by_cases hv : (2*(a+t)+1)%h = 0
    · have hz : (a+j+(t+1))%h = 0 := by
        rw [show a+j+(t+1) = a+t+j+1 by omega]
        exact odd_residue hv
      have hs : (a+j+t)%h+1 = h := by
        by_cases hl : (a+j+t)%h + 1 < h
        · rw [Nat.mod_eq_of_lt hl] at e
          omega
        · omega
      rw [if_pos hv, Nat.mul_one]
      omega
    · rw [if_neg hv, Nat.mul_zero]
      have := Nat.mod_le ((a+j+t)%h+1) h
      omega

theorem hits_bound (a len j : Nat) :
    (2*j+1) * hits a len (2*j+1) ≤ len + (2*j+1) := by
  have := hits_phase a len j
  omega

/-- The integer potential is floor(10*k^2/j). -/
def potential (k j : Nat) := (10*(k*k))/j

/-- (2j+1)^2 times the rounded difference dominates 40 k^2. -/
private theorem potential_drop (k j : Nat) (hj : 1 ≤ j) :
    ((2*j+1)*(2*j+1)) * potential k (j+1) + 40*(k*k) ≤
    ((2*j+1)*(2*j+1)) * (potential k j + 1) := by
  let N := 10*(k*k)
  let p := potential k j
  let q := potential k (j+1)
  have low : (j+1)*q ≤ N := Nat.mul_div_le N (j+1)
  have high : N ≤ j*(p+1) := by
    have eq : N % j + j*p = N := Nat.mod_add_div N j
    have rem := Nat.mod_lt N hj
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have smaller : q ≤ p+1 := by
    apply Nat.le_of_mul_le_mul_left _ hj
    exact Nat.le_trans (Nat.mul_le_mul_right q (Nat.le_succ j)) (Nat.le_trans low high)
  have h1 := Nat.mul_le_mul_left j low
  have h2 := Nat.mul_le_mul_left (j+1) high
  rw [← Nat.mul_assoc j (j+1)] at h1
  rw [← Nat.mul_assoc (j+1) j, Nat.mul_comm (j+1) j, Nat.add_mul j 1 N, Nat.one_mul] at h2
  have e : (2*j+1)*(2*j+1) = 4*(j*(j+1))+1 := by
    rw [Nat.mul_add, Nat.mul_one, Nat.add_mul (2*j) 1 (2*j), Nat.one_mul,
      Nat.mul_left_comm (2*j) 2 j, Nat.mul_assoc 2 j j, Nat.mul_add j j 1, Nat.mul_one]
    omega
  change ((2*j+1)*(2*j+1))*q + 40*(k*k) ≤ ((2*j+1)*(2*j+1))*(p+1)
  rw [e, Nat.add_mul _ 1 q, Nat.add_mul _ 1 (p+1), Nat.one_mul, Nat.one_mul,
    Nat.mul_assoc 4 _ q, Nat.mul_assoc 4 _ (p+1)]
  omega

private theorem product_estimate (k j : Nat) :
    ((2*j+1)*(2*j+1)) * term k j ≤
    2*(k*k) + 3*(k*(2*j+1)) + ((2*j+1)*(2*j+1)) := by
  let h := 2*j+1
  let u := hits 0 k h
  let v := hits k (2*k) h
  change (h*h)*(u*v) ≤ 2*(k*k)+3*(k*h)+h*h
  calc
    (h*h)*(u*v) = (h*u)*(h*v) := by ac_rfl
    _ ≤ (k+h)*(2*k+h) := Nat.mul_le_mul (hits_bound 0 k j) (hits_bound k (2*k) j)
    _ = _ := by
      rw [Nat.add_mul, Nat.mul_add k, Nat.mul_add h, Nat.mul_left_comm k 2 k,
        Nat.mul_left_comm h 2 k, Nat.mul_comm h k]
      omega

/-- The first eight and the first thirty-two terms
    receive additional allowances that leave only a linear total error. -/
private def allowance (k j : Nat) :=
  k + (if j ≤ 32 then 4*k else 0) + (if j ≤ 8 then 20*k else 0)

private theorem allowance_bound (k j : Nat) (hj : 1 ≤ j) :
    60*k ≤ (2*j+1) * allowance k j := by
  by_cases ha : j ≤ 8
  · have h := Nat.mul_le_mul_right (allowance k j) (show 3 ≤ 2*j+1 by omega)
    have he : allowance k j = k + 4*k + 20*k := by
      unfold allowance
      rw [if_pos (show j ≤ 32 by omega), if_pos ha]
    rw [he] at h ⊢
    omega
  · by_cases hb : j ≤ 32
    · have h := Nat.mul_le_mul_right (allowance k j) (show 19 ≤ 2*j+1 by omega)
      have he : allowance k j = k + 4*k := by simp [allowance, ha, hb]
      rw [he] at h ⊢
      omega
    · have h := Nat.mul_le_mul_right k (show 60 ≤ 2*j+1 by omega)
      simpa [allowance, ha, hb] using h

private theorem term_estimate (k j : Nat) (hj : 1 ≤ j) :
    20*term k j + potential k (j+1) ≤ potential k j + allowance k j + 21 := by
  let h := 2*j+1
  have ht := product_estimate k j
  have hp := potential_drop k j hj
  have ha := Nat.mul_le_mul_left h (allowance_bound k j hj)
  rw [Nat.mul_left_comm h 60 k, Nat.mul_comm h k, ← Nat.mul_assoc h (2*j+1)] at ha
  apply Nat.le_of_mul_le_mul_left _ (show 0 < h*h from Nat.mul_pos (by omega) (by omega))
  rw [Nat.mul_add, Nat.mul_left_comm (h*h) 20,
    Nat.mul_add (h*h) _ 21, Nat.mul_add (h*h) _ (allowance k j),
    Nat.mul_comm (h*h) 21]
  rw [Nat.mul_add _ (potential k j) 1, Nat.mul_one] at hp
  unfold h at ha ⊢
  omega

private theorem loss_prefix (k t : Nat) :
    20*total (fun i => term k (i+1)) t + potential k (t+1) ≤
      10*(k*k) + t*k + min t 32 * (4*k) + min t 8 * (20*k) + 21*t := by
  induction t with
  | zero => simp [total, potential]
  | succ t ih =>
    have hs := term_estimate k (t+1) (by omega)
    rw [total_succ _ t, Nat.add_mul t 1 k, Nat.one_mul]
    unfold allowance at hs
    by_cases ha : t+1 ≤ 8
    · have hb : t+1 ≤ 32 := by omega
      rw [if_pos ha, if_pos hb] at hs
      rw [Nat.min_eq_left (show t ≤ 32 by omega), Nat.min_eq_left (show t ≤ 8 by omega)] at ih
      rw [Nat.min_eq_left hb, Nat.min_eq_left ha, Nat.add_mul t 1 (4*k),
        Nat.add_mul t 1 (20*k), Nat.one_mul, Nat.one_mul]
      omega
    · by_cases hb : t+1 ≤ 32
      · rw [if_neg ha, if_pos hb] at hs
        rw [Nat.min_eq_left (show t ≤ 32 by omega), Nat.min_eq_right (show 8 ≤ t by omega)] at ih
        rw [Nat.min_eq_left hb, Nat.min_eq_right (show 8 ≤ t+1 by omega),
          Nat.add_mul t 1 (4*k), Nat.one_mul]
        omega
      · rw [if_neg hb, if_neg ha] at hs
        rw [Nat.min_eq_right (show 32 ≤ t by omega), Nat.min_eq_right (show 8 ≤ t by omega)] at ih
        rw [Nat.min_eq_right (show 32 ≤ t+1 by omega), Nat.min_eq_right (show 8 ≤ t+1 by omega)]
        omega

theorem loss_upper (k : Nat) : 20*loss k ≤ 11*(k*k)+309*k := by
  have h := loss_prefix k (k-1)
  have h0 := Nat.mul_le_mul_right k (show k-1 ≤ k by omega)
  have h1 := Nat.mul_le_mul_right (4*k) (show min (k-1) 32 ≤ 32 by omega)
  have h2 := Nat.mul_le_mul_right (20*k) (show min (k-1) 8 ≤ 8 by omega)
  unfold loss
  omega

theorem familyLower {n S : Nat} (hn : 800 ≤ n)
    (hs : 2*(n/4*(n/4)) ≤ S + loss (n/4)) : n*n+12 < 12*S := by
  let k := n/4
  have hk : 200 ≤ k := by omega
  have h1 := Nat.mul_le_mul_right k hk
  have h2 := loss_upper k
  have h3 : n ≤ 4*k+3 := by omega
  have h4 := Nat.mul_le_mul h3 h3
  rw [Nat.add_mul, Nat.mul_add (4*k), Nat.mul_add 3, Nat.mul_left_comm (4*k) 4 k,
    Nat.mul_assoc 4 k k, Nat.mul_comm (4*k) 3] at h4
  change 2*(k*k) ≤ S + loss k at hs
  omega

end RookFamily
