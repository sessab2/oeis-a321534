import RowKings

/-!
# Support and strict increase for row-restricted nonattacking kings

For a positive number of kings in each row, the first possible board
apart from (1,1) has side length 4k-1. At this point and at every later
step the counts increase strictly. AI-assisted proof for review.
-/

namespace RowKings

variable {n k : Nat} {b : Board}

private def pattern (i d : Nat) : Row := fun j =>
  if d ≤ j ∧ (j-d)%4 = 2*(1-i%2) then 1 else 0

private theorem pattern_sum (i d k : Nat) :
    total (d + 4*k) (pattern i d) = k := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero]
    have zero : ∀ m, total m (fun _ => 0) = 0 := by
      intro m
      induction m <;> simp_all only [total, Nat.add_zero]
    rw [← zero d]
    apply total_congr
    intro j hj
    unfold pattern
    rw [if_neg (by omega)]
  | succ k ih =>
    rw [show d + 4*(k+1) = d + 4*k + 4 by omega, total, total, total, total, ih]
    unfold pattern
    split <;> split <;> split <;> split <;> omega

/-- Staggered rows, with any unused columns placed at the left edge. -/
def stagger (n k : Nat) : Board := fun i j =>
  if i < n ∧ j < n then pattern i (n-(4*k-1)) j else 0

theorem stagger_legal (hk : 0 < k) (wide : 4*k-1 ≤ n) :
    Legal n k (stagger n k) := by
  let d := n-(4*k-1)
  have e : d + 4*k = n+1 := by unfold d; omega
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    refine ⟨?_, ?_, ?_⟩
    · intro j
      unfold stagger pattern
      split
      · split <;> omega
      omega
    · intro j hj
      exact if_neg (by omega)
    · have sum := pattern_sum i d k
      rw [e, total] at sum
      have last : pattern i d n = 0 := if_neg (by omega)
      rw [last, Nat.add_zero] at sum
      refine (total_congr ?_).trans sum
      intro j hj
      exact if_pos ⟨hi, hj⟩
  · intro i hi j
    exact if_neg (by omega)
  · intro i j
    have cap (s t : Nat) : stagger n k s t ≤ pattern s d t := by
      unfold stagger
      split
      · exact Nat.le_refl _
      exact Nat.zero_le _
    have hist : pattern i d j + pattern i d (j+1) + pattern (i+1) d j +
        pattern (i+1) d (j+1) ≤ 1 := by
      unfold pattern
      split <;> split <;> split <;> split <;> omega
    have := cap i j
    have := cap i (j+1)
    have := cap (i+1) j
    have := cap (i+1) (j+1)
    omega

theorem stagger_last (hk : 0 < k) (wide : 4*k-1 ≤ n) :
    stagger n k 0 (n-1) = 1 := by
  unfold stagger pattern
  rw [if_pos (by omega), if_pos (by omega)]

theorem exists_iff (hn : 0 < n) (hk : 0 < k) :
    0 < U n k ↔ 4*k-1 ≤ n ∨ (n = 1 ∧ k = 1) := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := List.exists_mem_of_length_pos (show 0 < (boards n k).length from h)
    have valid := boards_mem.mp ha
    by_cases h₂ : 2 ≤ n
    · exact Or.inl (narrow_bound h₂ valid)
    have en : n = 1 := by omega
    subst n
    have row := valid.row 0 (Nat.zero_lt_succ _)
    have := row.bit 0
    have sum := row.sum
    simp only [total, Nat.zero_add] at sum
    exact Or.inr ⟨rfl, by omega⟩
  rintro (wide | ⟨rfl, rfl⟩)
  · exact List.length_pos_of_mem (boards_mem.mpr (stagger_legal hk wide))
  decide

def extend (n : Nat) (b : Board) : Board := putRow n (b (n-2)) b

theorem extend_legal (hn : 2 ≤ n) (h : Legal n k b) : Legal (n+1) k (extend n b) := by
  refine legal_of_inside (by omega) ?_ ?_ ?_
  · intro i hi
    unfold extend putRow
    split
    · exact (h.row (n-2) (by omega)).zero_step
    exact (h.row i (by omega)).zero_step
  · intro i hi j
    unfold extend putRow
    rw [if_neg (by omega)]
    exact h.outside i (by omega) j
  · intro i hi j
    unfold extend putRow
    simp only [if_neg (show i ≠ n by omega)]
    by_cases he : i+1 = n
    · rw [if_pos he]
      have := h.safe (n-2) j
      rw [show n-2+1 = i by omega] at this
      omega
    rw [if_neg he]
    exact h.safe _ _

theorem extend_injective {a : Board} (h : Legal n k b) (h' : Legal n k a)
    (he : extend n b = extend n a) : b = a := by
  funext i j
  by_cases hj : i = n
  · rw [h.outside i (by omega), h'.outside i (by omega)]
  simpa only [extend, putRow, if_neg hj] using congrFun (congrFun he i) j


private theorem packing {α : Type} {xs ys : List α}
    (nd : xs.Nodup) (sub : xs ⊆ ys) : xs.length ≤ ys.length := by
  classical
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp nd
    have hx : x ∈ ys := sub (by simp)
    have tail : xs ⊆ ys.erase x := by
      intro y hy
      have ne : y ≠ x := by
        intro e
        exact fresh (e ▸ hy)
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons.mpr (Or.inr hy)))
    have h := ih rest tail
    have pos := List.length_pos_of_mem hx
    rw [List.length_erase_of_mem hx] at h
    rw [List.length_cons]
    omega

/-- Extend every board by a blank column and a copy of its penultimate
row. The staggered layout with a king in the last column is missed. -/
theorem strict_increase (hk : 0 < k) (wide : 4*k-1 ≤ n) :
    U n k < U (n+1) k := by
  let extra := stagger (n+1) k
  have hit : extra 0 n = 1 := stagger_last hk (by omega : 4*k-1 ≤ n+1)
  obtain ⟨xs, nd, mem, eq⟩ := U_count n k
  obtain ⟨ys, _, mem', eq'⟩ := U_count (n+1) k
  have unique : (extra :: xs.map (extend n)).Nodup := by
    apply List.nodup_cons.mpr
    constructor
    · intro he
      obtain ⟨x, hx, e⟩ := List.mem_map.mp he
      have z := ((mem x).mp hx).row 0 (by omega)
      rw [← e, extend, putRow, if_neg (by omega), z.zero n (Nat.le_refl _)] at hit
      omega
    apply List.nodup_iff_pairwise_ne.mpr
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ (List.nodup_iff_pairwise_ne.mp nd)
    exact fun {x y} hx hy ne e => ne
      (extend_injective ((mem x).mp hx) ((mem y).mp hy) e)
  have sub : extra :: xs.map (extend n) ⊆ ys := by
    intro a ha
    apply (mem' a).mpr
    rcases List.mem_cons.mp ha with rfl | elt
    · exact stagger_legal hk (by omega)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp elt
    exact extend_legal (by omega) ((mem x).mp hx)
  have h := packing unique sub
  rw [List.length_cons, List.length_map, eq, eq'] at h
  exact h

#print axioms exists_iff
#print axioms strict_increase

end RowKings
