import RookLoss
import RookFamily

/-!
# Counting the coprime pairs for the block construction

For i < k and k ≤ j < 3k, if gcd(2i+1,2j+1) is not 1, the gcd itself
is one of the odd numbers 3,5,...,2k-1. Charging every such pair to
*all* its possible common odd divisors gives an upper bound on losses.
-/

namespace RookFamily
open RookBounds

private def coprimeCell (k i j : Nat) : Nat :=
  if Nat.gcd (2*i+1) (2*(k+j)+1) = 1 then 1 else 0

private def divisor (b : Nat) := 2*(b+1)+1

private def mark (a i b : Nat) : Nat :=
  if (2*(a+i)+1) % divisor b = 0 then 1 else 0

private def cellLoss (k i j b : Nat) := mark 0 i b * mark k j b

private theorem point_bound (k i j : Nat) (hi : i < k) :
    1 ≤ coprimeCell k i j + total (cellLoss k i j) (k-1) := by
  let g := Nat.gcd (2*i+1) (2*(k+j)+1)
  by_cases hg : g = 1
  · have e : coprimeCell k i j = 1 := if_pos hg
    omega
  have left : g ∣ 2*i+1 := Nat.gcd_dvd_left _ _
  have right : g ∣ 2*(k+j)+1 := Nat.gcd_dvd_right _ _
  have odd : g % 2 = 1 := by
    by_cases h : g%2 = 0
    · have hp : 2 ∣ 2*i+1 := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h) left
      have bad := Nat.mod_eq_zero_of_dvd hp
      omega
    · omega
  have small : g ≤ 2*i+1 := Nat.gcd_le_left _ (by omega)
  let b := g/2-1
  have val : divisor b = g := by unfold divisor; omega
  have hb : b < k-1 := by omega
  have hit : cellLoss k i j b = 1 := by
    simp [cellLoss, mark, val, Nat.mod_eq_zero_of_dvd left, Nat.mod_eq_zero_of_dvd right]
  have step := total_at (cellLoss k i j) hb
  omega

private theorem split_sum {f g h : Nat → Nat} (e : ∀ b, f b = g b + h b) (m : Nat) :
    total f m = total g m + total h m := by
  induction m with
  | zero => rfl
  | succ b ih =>
    rw [total_succ f b, total_succ g b, total_succ h b, e b]
    omega

private def row (k i : Nat) : Nat → List (Nat × Nat)
  | 0 => []
  | j+1 =>
      if Nat.gcd (2*i+1) (2*(k+j)+1) = 1 then (i,k+j) :: row k i j
      else row k i j

private theorem row_members (k i m : Nat) :
    (row k i m).Nodup ∧
    ∀ p ∈ row k i m,
      p.1 = i ∧ k ≤ p.2 ∧ p.2 < k+m ∧ Nat.gcd (2*p.1+1) (2*p.2+1) = 1 := by
  induction m with
  | zero => simp [row]
  | succ j ih =>
    obtain ⟨nd, spec⟩ := ih
    rw [row]
    split
    next h =>
      constructor
      · apply List.nodup_cons.mpr
        refine ⟨?_, nd⟩
        intro hm
        have bad : k+j < k+j := (spec _ hm).2.2.1
        exact Nat.lt_irrefl _ bad
      · intro p hp
        rcases List.mem_cons.mp hp with eq | hm
        · subst p
          exact ⟨rfl, by simp, by simp, h⟩
        · obtain ⟨e, a, b, c⟩ := spec p hm
          exact ⟨e, a, by omega, c⟩
    next =>
      refine ⟨nd, ?_⟩
      intro p hp
      obtain ⟨e, a, b, c⟩ := spec p hp
      exact ⟨e, a, by omega, c⟩

private def rowLoss (k i m b : Nat) := mark 0 i b * hits k m (divisor b)

private theorem row_bound (k i m : Nat) (hi : i < k) :
    m ≤ (row k i m).length + total (rowLoss k i m) (k-1) := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    have step : (row k i (j+1)).length = (row k i j).length + coprimeCell k i j := by
      by_cases h : Nat.gcd (2*i+1) (2*(k+j)+1) = 1 <;> simp [row, coprimeCell, h]
    have cost : total (rowLoss k i (j+1)) (k-1) =
        total (rowLoss k i j) (k-1) + total (cellLoss k i j) (k-1) := by
      apply split_sum
      intro b
      unfold rowLoss hits cellLoss
      rw [total_succ _ j, Nat.mul_add] <;> rfl
    have cell := point_bound k i j hi
    omega

private def grid (k : Nat) : Nat → List (Nat × Nat)
  | 0 => []
  | i+1 => row k i (2*k) ++ grid k i

private theorem nodup_join {xs ys : List (Nat × Nat)} (hx : xs.Nodup) (hy : ys.Nodup)
    (sep : ∀ p ∈ xs, p ∉ ys) : (xs ++ ys).Nodup := by
  induction xs with
  | nil => exact hy
  | cons x xs ih =>
    obtain ⟨out, tail⟩ := List.nodup_cons.mp hx
    rw [List.cons_append, List.nodup_cons]
    constructor
    · intro hm
      rcases List.mem_append.mp hm with hf | hg
      · exact out hf
      · exact sep x (by simp) hg
    · exact ih tail (fun p hp => sep p (List.mem_cons.mpr (Or.inr hp)))

private theorem grid_members (k m : Nat) :
    (grid k m).Nodup ∧
    ∀ p ∈ grid k m,
      p.1 < m ∧ k ≤ p.2 ∧ p.2 < 3*k ∧ Nat.gcd (2*p.1+1) (2*p.2+1) = 1 := by
  induction m with
  | zero => simp [grid]
  | succ i ih =>
    obtain ⟨ng, sg⟩ := ih
    obtain ⟨nr, sr⟩ := row_members k i (2*k)
    rw [grid]
    constructor
    · apply nodup_join nr ng
      intro p hp1 hp2
      have e := (sr p hp1).1
      have l := (sg p hp2).1
      omega
    · intro p hp
      rcases List.mem_append.mp hp with h | h
      · obtain ⟨e,a,b,c⟩ := sr p h
        exact ⟨by omega, a, by omega, c⟩
      · obtain ⟨e,a,b,c⟩ := sg p h
        exact ⟨by omega, a, b, c⟩

private def gridLoss (k m b : Nat) :=
  hits 0 m (divisor b) * hits k (2*k) (divisor b)

private theorem grid_bound (k m : Nat) (hm : m ≤ k) :
    m * (2*k) ≤ (grid k m).length + total (gridLoss k m) (k-1) := by
  induction m with
  | zero => simp
  | succ i ih =>
    have before := ih (by omega)
    have nextRow := row_bound k i (2*k) (by omega)
    have step : total (gridLoss k (i+1)) (k-1) =
        total (gridLoss k i) (k-1) + total (rowLoss k i (2*k)) (k-1) := by
      apply split_sum
      intro b
      unfold gridLoss rowLoss hits
      rw [total_succ _ i, Nat.add_mul] <;> rfl
    rw [grid, List.length_append, Nat.succ_mul]
    omega

theorem good_list (k : Nat) :
    ∃ l : List (Nat × Nat), l.Nodup ∧
      (∀ p ∈ l, p.1 < k ∧ k ≤ p.2 ∧ p.2 < 3*k ∧ Nat.gcd (2*p.1+1) (2*p.2+1) = 1) ∧
      2*(k*k) ≤ l.length + loss k := by
  obtain ⟨nd, spec⟩ := grid_members k k
  refine ⟨grid k k, nd, spec, ?_⟩
  rw [Nat.mul_left_comm 2 k k]
  exact grid_bound k k (Nat.le_refl _)

/-- Any optimum must beat the explicit quadratic benchmark. -/
theorem optimum_lower {n : Nat} {π : Fin n → Fin n} (hn : 800 ≤ n)
    (opt : RookSwap.Gain.optimum π) : n*n+12 < 12*RookSwap.Gain.score π := by
  obtain ⟨ps, nd, ok, count⟩ := good_list (n/4)
  have le := RookSwap.Family.optimum_score opt
    (show 4*(n/4) ≤ n by omega) ps nd ok
  exact familyLower hn (Nat.le_trans count (Nat.add_le_add_right le _))

#print axioms good_list
#print axioms optimum_lower

end RookFamily
