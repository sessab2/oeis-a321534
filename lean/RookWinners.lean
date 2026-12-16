import RookSmall

/-!
The finite list underlying the two counts contains each optimal
placement exactly once. No assumption on its order is made.
-/
namespace RookSmall

private theorem unique_spec (xs : List (List Nat)) :
    (uniqueBoards xs).Nodup ∧ ∀ p, p ∈ uniqueBoards xs ↔ p ∈ xs := by
  induction xs with
  | nil => simp [uniqueBoards]
  | cons x xs ih =>
    obtain ⟨nd, ok⟩ := ih
    by_cases h : x ∈ xs
    · rw [uniqueBoards, if_pos h]
      refine ⟨nd, ?_⟩
      intro p
      rw [ok, List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (e | e)
        · rw [e]
          exact h
        · exact e
    · rw [uniqueBoards, if_neg h, List.nodup_cons]
      refine ⟨⟨fun m => h ((ok x).mp m), nd⟩, ?_⟩
      intro p
      rw [List.mem_cons, List.mem_cons, ok]

private theorem fold_le (xs : List (List Nat × Nat)) (start bound : Nat) :
    xs.foldl (fun m x => max m x.2) start ≤ bound ↔
    start ≤ bound ∧ ∀ x ∈ xs, x.2 ≤ bound := by
  induction xs generalizing start with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    constructor
    · rintro ⟨le, ok⟩
      refine ⟨by omega, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with e | e
      · rw [e]
        omega
      · exact ok y e
    · rintro ⟨le, ok⟩
      have hx : x.2 ≤ bound := ok x (by simp)
      exact ⟨by omega, fun y hy => ok y (List.mem_cons.mpr (Or.inr hy))⟩

theorem maximum_le_iff (n bound : Nat) :
    maximum n ≤ bound ↔ ∀ p, Board n p → score p ≤ bound := by
  unfold maximum
  rw [fold_le]
  constructor
  · rintro ⟨_, ok⟩ p hp
    exact ok (p, score p) (List.mem_map.mpr ⟨p, (mem_boards n p).mpr hp, rfl⟩)
  · intro h
    refine ⟨Nat.zero_le _, ?_⟩
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact h p ((mem_boards n p).mp hp)

theorem winner_iff (n : Nat) (p : List Nat) : p ∈ winners n ↔ Optimal n p := by
  change p ∈ uniqueBoards (((scoredBoards n).filter fun x => x.2 == maximum n).map Prod.fst) ↔ _
  rw [(unique_spec _).2, List.mem_map]
  have upper := (maximum_le_iff n (maximum n)).mp (Nat.le_refl _)
  constructor
  · rintro ⟨x, hx, e⟩
    obtain ⟨hx', hs⟩ := List.mem_filter.mp hx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx'
    change w = p at e
    subst w
    have eq : score p = maximum n := eq_of_beq hs
    refine ⟨(mem_boards n p).mp hw, ?_⟩
    intro z hz
    rw [eq]
    exact upper z hz
  · rintro ⟨hp, opt⟩
    have eq : score p = maximum n :=
      Nat.le_antisymm (upper p hp) ((maximum_le_iff n (score p)).mpr opt)
    refine ⟨(p, score p), List.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
    · exact List.mem_map.mpr ⟨p, (mem_boards n p).mpr hp, rfl⟩
    · simp [eq]

theorem winners_eq (n : Nat) :
    ∃ xs : List (List Nat), xs.Nodup ∧ (∀ p, p ∈ xs ↔ Optimal n p) ∧
      (counts n).2.1 = xs.length ∧
      (counts n).2.2 = (xs.filter fun p => (images p).all fun z => decide (p ≤ z)).length := by
  exact ⟨winners n, (unique_spec _).1, winner_iff n, rfl, rfl⟩

#print axioms winners_eq

end RookSmall
