import RookDefs

/-! The moved points of an involution occur in pairs. -/
namespace RookEven

variable {n : Nat}

private def above (π : Fin n → Fin n) (i : Fin n) := decide (i.val < (π i).val)
private def below (π : Fin n → Fin n) (i : Fin n) := decide ((π i).val < i.val)

private theorem split_moved (π : Fin n → Fin n) (xs : List (Fin n)) :
    (xs.filter (fun i => decide (π i ≠ i))).length =
    (xs.filter (above π)).length + (xs.filter (below π)).length := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    by_cases h : π i = i
    · simp [above, below, h] at ih ⊢
      exact ih
    · have ne : (π i).val ≠ i.val := fun e => h (Fin.ext e)
      by_cases lt : i.val < (π i).val
      · have gt : ¬ (π i).val < i.val := by omega
        simp [above, below, h, lt, gt] at ih ⊢
        omega
      · have gt : (π i).val < i.val := by omega
        simp [above, below, h, lt, gt] at ih ⊢
        omega

private theorem filter_nodup (f : Fin n → Bool) (xs : List (Fin n)) (h : xs.Nodup) :
    (xs.filter f).Nodup := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    obtain ⟨out, nd⟩ := List.nodup_cons.mp h
    by_cases e : f i = true
    · rw [List.filter_cons, if_pos e, List.nodup_cons]
      exact ⟨fun hi => out (List.mem_filter.mp hi).1, ih nd⟩
    · rw [List.filter_cons, if_neg e]
      exact ih nd

theorem moved_even {π : Fin n → Fin n} (h : ∀ i, π (π i) = i) :
    ((List.finRange n).filter (fun i => decide (π i ≠ i))).length % 2 = 0 := by
  have nd : (List.finRange n).Nodup := by
    apply List.nodup_iff_eq_of_getElem_eq.mpr
    intro i j hi hj e
    simpa using congrArg Fin.val e
  let A := (List.finRange n).filter (above π)
  let B := (List.finRange n).filter (below π)
  have le : A.length ≤ B.length := by
    have sub : A ⊆ B.map π := by
      intro i hi
      have lt : i.val < (π i).val := of_decide_eq_true (List.mem_filter.mp hi).2
      refine List.mem_map.mpr ⟨π i, List.mem_filter.mpr ⟨List.mem_finRange _, ?_⟩, h i⟩
      simp [below, h i, lt]
    simpa using (filter_nodup (above π) _ nd).length_le_of_subset sub
  have ge : B.length ≤ A.length := by
    have sub : B ⊆ A.map π := by
      intro i hi
      have gt : (π i).val < i.val := of_decide_eq_true (List.mem_filter.mp hi).2
      refine List.mem_map.mpr ⟨π i, List.mem_filter.mpr ⟨List.mem_finRange _, ?_⟩, h i⟩
      simp [above, h i, gt]
    simpa using (filter_nodup (below π) _ nd).length_le_of_subset sub
  rw [split_moved]
  change (A.length + B.length) % 2 = 0
  omega

#print axioms moved_even

end RookEven
