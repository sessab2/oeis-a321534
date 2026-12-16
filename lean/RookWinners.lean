import RookSmall

/-!
The finite list underlying the two counts contains each optimal
placement exactly once. No assumption on its order is made.
-/
namespace RookSmall

private theorem fold_le (xs : List (List Nat × Nat)) (start bound : Nat) :
    xs.foldl (fun m x => max m x.2) start ≤ bound ↔
    start ≤ bound ∧ ∀ x ∈ xs, x.2 ≤ bound := by
  induction xs generalizing start with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Nat.max_le, List.forall_mem_cons, and_assoc]

theorem maximum_le_iff (n bound : Nat) :
    maximum n ≤ bound ↔ ∀ p, Board n p → score p ≤ bound := by
  simp [maximum, fold_le, scoredBoards, mem_boards]

theorem winner_iff (n : Nat) (p : List Nat) : p ∈ winners n ↔ Optimal n p := by
  simp only [winners, uniqueBoards, (List.keepLast_spec _).2, List.mem_map, List.mem_filter,
    scoredBoards, mem_boards, beq_iff_eq, Optimal, ← maximum_le_iff]
  have upper := (maximum_le_iff n (maximum n)).mp (Nat.le_refl _)
  constructor
  · rintro ⟨_, ⟨⟨b, hb, rfl⟩, eq⟩, rfl⟩
    exact ⟨hb, Nat.le_of_eq eq.symm⟩
  · rintro ⟨hp, opt⟩
    exact ⟨(p, score p), ⟨⟨p,hp,rfl⟩, Nat.le_antisymm (upper p hp) opt⟩, rfl⟩

theorem winners_eq (n : Nat) :
    ∃ xs : List (List Nat), xs.Nodup ∧ (∀ p, p ∈ xs ↔ Optimal n p) ∧
      (counts n).2.1 = xs.length ∧
      (counts n).2.2 = (xs.filter fun p => (images p).all fun z => decide (p ≤ z)).length := by
  exact ⟨winners n, (List.keepLast_spec _).1, winner_iff n, rfl, rfl⟩

#print axioms winners_eq

end RookSmall
