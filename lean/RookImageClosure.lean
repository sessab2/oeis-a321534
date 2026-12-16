import RookImages

/-!
Every dihedral image has the same score, and has precisely the
same set of dihedral images. This is useful for counting classes.
-/
namespace RookSwap.Images

open RookSwap RookSwap.Bridge RookSwap.Gain

variable {n : Nat}

theorem optimalX (π : BoardFn n) (opt : optimum π) : optimum (X π) := by
  have legal : isPerm (X π) := by
    intro i j h
    have e := congrArg turn (opt.1 (turn i) (turn j) h)
    simpa only [turn_twice] using e
  have sub : directions π ⊆ directions (X π) := by
    intro d hd
    obtain ⟨i,j,ne,eq⟩ := (mem_directions π d).mp hd
    have ne' : turn i ≠ turn j := by
      intro e
      have k := congrArg turn e
      rw [turn_twice, turn_twice] at k
      exact ne k
    apply (mem_directions _ d).mpr
    refine ⟨turn i, turn j, ne', ?_⟩
    simp only [dir, X, turn_twice, gap_turn]
    exact eq
  have le : score π ≤ score (X π) := (nodup_distinct (raw π)).length_le_of_subset sub
  exact ⟨legal, fun σ h => Nat.le_trans (opt.2 σ h) le⟩

theorem optimalInv (π σ : BoardFn n) (opt : optimum π)
    (left : ∀ i, σ (π i) = i) (right : ∀ i, π (σ i) = i) : optimum σ := by
  have legal : isPerm σ := by
    intro i j h
    have e := congrArg π h
    rw [right, right] at e
    exact e
  have sub : directions π ⊆ directions σ := by
    intro d hd
    obtain ⟨i,j,ne,eq⟩ := (mem_directions π d).mp hd
    apply (mem_directions _ d).mpr
    refine ⟨π i, π j, fun e => ne (opt.1 i j e), ?_⟩
    unfold dir
    rw [left, left, normalize_comm]
    exact eq
  have le : score π ≤ score σ := (nodup_distinct (raw π)).length_le_of_subset sub
  exact ⟨legal, fun ρ h => Nat.le_trans (opt.2 ρ h) le⟩

theorem orbit_eq {π τ : BoardFn n} (h : τ ∈ orbit π) (ρ : BoardFn n) :
    ρ ∈ orbit τ ↔ ρ ∈ orbit π := by
  have sub {a b c : BoardFn n} (ha : b ∈ orbit a) (hb : c ∈ orbit b) : c ∈ orbit a := by
    simp only [orbit, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with e|e|e|e <;> rw [e]
    · exact ha
    · exact closedX ha
    · exact closedY ha
    · exact closedX (closedY ha)
  have rev : π ∈ orbit τ := by
    simp only [orbit, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with e|e|e|e <;> rw [e] <;> simp [orbit, xx, yy, yx]
  exact ⟨sub h, sub rev⟩

theorem inverse_orbit {π σ τ : BoardFn n} (opt : optimum π)
    (_left : ∀ i, σ (π i) = i) (right : ∀ i, π (σ i) = i)
    (h : τ ∈ orbit π) :
    optimum τ ∧ ∃ μ ∈ orbit σ, ∀ i, τ (μ i) = i := by
  simp only [orbit, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with e|e|e|e <;> rw [e]
  · exact ⟨opt, σ, by simp [orbit], right⟩
  · exact ⟨optimalX π opt, Y σ, by simp [orbit], by
      intro i
      simp only [X, Y, turn_twice, right]⟩
  · exact ⟨optimalY π opt, X σ, by simp [orbit], by
      intro i
      simp only [X, Y, right, turn_twice]⟩
  · exact ⟨optimalX (Y π) (optimalY π opt), X (Y σ), by simp [orbit], by
      intro i
      simp only [X, Y, turn_twice, right]⟩

theorem images_iff {π σ : BoardFn n} (legal : isPerm π)
    (right : ∀ i, π (σ i) = i) (t : List Nat) :
    t ∈ RookSmall.images (rows π) ↔
      ∃ τ : BoardFn n, (τ ∈ orbit π ∨ τ ∈ orbit σ) ∧ rows τ = t := by
  change t ∈ four (rows π) ++ four ((List.range (rows π).length).map
    (fun y => (rows π).idxOf y)) ↔ _
  rw [← rowsInv π σ legal right, four_eq π, four_eq σ, ← List.map_append, List.mem_map]
  simp only [List.mem_append]

theorem images_orbit {π σ τ : BoardFn n} (opt : optimum π)
    (left : ∀ i, σ (π i) = i) (right : ∀ i, π (σ i) = i)
    (h : τ ∈ orbit π) : RookSmall.Optimal n (rows τ) ∧
      ∀ t, t ∈ RookSmall.images (rows τ) ↔ t ∈ RookSmall.images (rows π) := by
  obtain ⟨opt', μ, hm, inv⟩ := inverse_orbit opt left right h
  refine ⟨(list_optimal_iff τ opt'.1).mpr opt', ?_⟩
  intro t
  rw [images_iff opt'.1 inv, images_iff opt.1 right]
  simp only [orbit_eq h, orbit_eq hm]

theorem images_closed {p z : List Nat} (hp : RookSmall.Optimal n p)
    (hz : z ∈ RookSmall.images p) :
    RookSmall.Optimal n z ∧ ∀ t, t ∈ RookSmall.images z ↔ t ∈ RookSmall.images p := by
  obtain ⟨π, opt, hπ⟩ := of_optimal hp
  obtain ⟨σ, left, right⟩ := Caps.inverse_of_legal opt.1
  rw [← hπ] at hz ⊢
  obtain ⟨τ, h, he⟩ := (images_iff opt.1 right z).mp hz
  rw [← he]
  rcases h with h | h
  · exact images_orbit opt left right h
  · have opt' := optimalInv π σ opt left right
    obtain ⟨legal, same⟩ := images_orbit opt' right left h
    refine ⟨legal, ?_⟩
    intro t
    rw [same t, images_iff opt'.1 left, images_iff opt.1 right]
    simp only [or_comm]

end RookSwap.Images
