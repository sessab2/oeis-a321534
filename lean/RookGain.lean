import RookSwap

/-!
Counting the possible gains for a single swap. A direction set is a
duplicate-free list. We prove that the list used by the score contains
exactly the directions given by "present".
-/

namespace RookSwap.Gain

open RookSwap

variable {n : Nat}

abbrev Direction := Nat × Nat

def raw (π : Fin n → Fin n) : List Direction :=
  (List.finRange n).flatMap fun i =>
    (List.finRange n).flatMap fun j =>
      if i = j then [] else [dir π i j]

theorem mem_raw (π : Fin n → Fin n) (d : Direction) :
    d ∈ raw π ↔ present π d := by
  unfold raw
  constructor
  · intro h
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp h
    obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hi
    by_cases he : i = j
    · simp [he] at hj
    · refine ⟨i, j, he, ?_⟩
      have heq : d = dir π i j := by simpa [he] using hj
      exact heq.symm
  · rintro ⟨i, j, he, hd⟩
    apply List.mem_flatMap.mpr
    refine ⟨i, List.mem_finRange i, ?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨j, List.mem_finRange j, ?_⟩
    simp [he, hd]

def distinct : List Direction → List Direction
  | [] => []
  | x :: xs => if x ∈ xs then distinct xs else x :: distinct xs

theorem mem_distinct (xs : List Direction) (d : Direction) :
    d ∈ distinct xs ↔ d ∈ xs := by
  induction xs with
  | nil => simp [distinct]
  | cons x xs ih =>
    by_cases h : x ∈ xs
    · rw [distinct, if_pos h, ih, List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (e | e)
        · rw [e]
          exact h
        · exact e
    · rw [distinct, if_neg h, List.mem_cons, List.mem_cons, ih]

theorem nodup_distinct (xs : List Direction) : (distinct xs).Nodup := by
  induction xs with
  | nil => simp [distinct]
  | cons x xs ih =>
    by_cases h : x ∈ xs
    · rw [distinct, if_pos h]
      exact ih
    · rw [distinct, if_neg h, List.nodup_cons]
      exact ⟨fun m => h ((mem_distinct xs x).mp m), ih⟩

def directions (π : Fin n → Fin n) := distinct (raw π)
def score (π : Fin n → Fin n) := (directions π).length
def optimum (π : Fin n → Fin n) : Prop :=
  isPerm π ∧ ∀ σ : Fin n → Fin n, isPerm σ → score σ ≤ score π

theorem mem_directions (π : Fin n → Fin n) (d : Direction) :
    d ∈ directions π ↔ present π d :=
  (mem_distinct (raw π) d).trans (mem_raw π d)

/-- A supplied list of genuinely new directions must be repetition free. -/
def gains (π σ : Fin n → Fin n) (ds : List Direction) : Prop :=
  ds.Nodup ∧ ∀ d ∈ ds, present σ d ∧ ¬ present π d

/-- Every optimizer pays for new directions by losing at least as many old
ones. The possible losses list need not itself be free of repetition. -/
theorem gain_bound {π σ : Fin n → Fin n} (opt : optimum π)
    (legal : isPerm σ) {ds : List Direction} (newDirs : gains π σ ds)
    (exceptions : List Direction)
    (loss : ∀ d, present π d → ¬ present σ d → d ∈ exceptions) :
    ds.length ≤ exceptions.length := by
  have nd : (ds ++ directions π).Nodup := by
    refine List.nodup_append.mpr ⟨newDirs.1, nodup_distinct (raw π), ?_⟩
    intro d hd e hm he
    subst e
    exact (newDirs.2 d hd).2 ((mem_directions π d).mp hm)
  have h : (ds ++ directions π).length ≤ (directions σ ++ exceptions).length := by
    apply nd.length_le_of_subset
    intro d hd
    apply List.mem_append.mpr
    rcases List.mem_append.mp hd with h | h
    · exact Or.inl ((mem_directions σ d).mpr (newDirs.2 d h).1)
    · by_cases he : d ∈ directions σ
      · exact Or.inl he
      · exact Or.inr (loss d ((mem_directions π d).mp h)
          (fun m => he ((mem_directions σ d).mpr m)))
  have comp := opt.2 σ legal
  unfold score at comp
  rw [List.length_append, List.length_append] at h
  omega

theorem halfTurn_bound {π : Fin n → Fin n} (opt : optimum π)
    (u v : Fin n) (symm : ∀ i, π (turn i) = turn (π i))
    (hu : turn u ≠ u) (hv : turn v ≠ v) (huv : turn u ≠ v)
    {ds : List Direction} (newDirs : gains π (swap π u v) ds) : ds.length ≤ 3 := by
  apply gain_bound opt (swap_isPerm opt.1 u v) newDirs
    [dir π u (turn u), dir π v (turn v), dir π u (turn v)]
  intro d old lost
  simpa using lost_halfTurn π u v symm hu hv huv d old lost

theorem diagonal_bound (hn : 6 ≤ n) {π : Fin n → Fin n} (opt : optimum π)
    (u v : Fin n) (hinv : ∀ i, π (π i) = i)
    (hu : π u ≠ u) (hv : π v ≠ v) (huv : π u ≠ v)
    {ds : List Direction} (newDirs : gains π (swap π u v) ds) : ds.length ≤ 1 := by
  apply gain_bound opt (swap_isPerm opt.1 u v) newDirs [dir π u (π v)]
  intro d old lost
  simpa using lost_diagonal hn π u v hinv hu hv huv d old lost

end RookSwap.Gain
