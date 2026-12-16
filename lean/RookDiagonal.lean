import RookLocal
import RookFinite
import RookIntervals
import RookEven
import RookScore
import RookScoreCaps
import RookWitnesses
import RookGoodList

/-!
# Exclusion of the half-turn and transposition for all orders ≥ 9

For transposition, orient the board so a moved column closest to either
end is on the left. Swapping two moved rooks then yields the upper
bound on the number of moved indices. The score lower bounds contradict
that upper bound.
-/
namespace RookSwap.Diagonal

open RookBounds RookSwap.Gain RookSwap.Bridge RookSwap.Local

variable {n : Nat} {π : Fin n → Fin n}

private theorem small_half (hn : 9 ≤ n) (hi : n ≤ 53) (opt : optimum π) :
    halfCap phi n < score π := by
  rw [← score_eq π]
  exact RookWitnesses.opt_half hn hi ((list_optimal_iff π opt.1).mpr opt)

theorem half_excluded (hn : 9 ≤ n) (opt : optimum π)
    (hsymm : ∀ i, π (turn i) = turn (π i)) : False := by
  by_cases h : n ≤ 53
  · exact (Nat.not_lt.mpr (ScoreCaps.half_bound opt.1 hsymm)) (small_half hn h opt)
  · have large : 54 ≤ n := by omega
    exact halfImpossible RookIntervals.short_intervals large (half_swap opt large hsymm)

private theorem middle_lower (hn : 150 ≤ n) (opt : optimum π) (hi : n < 800) :
    scoreLimit n (cut n) < score π := by
  rw [← score_eq π]
  exact RookWitnesses.opt_cut hn (by omega) ((list_optimal_iff π opt.1).mpr opt)

private theorem nonempty (hn : 150 ≤ n) (opt : optimum π)
    (hinv : ∀ i, π (π i) = i) : 0 < (moved π).length := by
  have lower : 1 < score π := by
    by_cases h : n < 800
    · have hlt := middle_lower hn opt h
      unfold scoreLimit at hlt
      omega
    · have hlt := RookFamily.optimum_lower (by omega) opt
      omega
  have upper : score π ≤ scoreLimit n (moved π).length :=
    RookScore.score_bound (by omega) hinv
  by_cases h : (moved π).length = 0
  · simp [scoreLimit, h] at upper
    omega
  · omega

private theorem oriented (hn : 150 ≤ n) (opt : optimum π)
    (hinv : ∀ i, π (π i) = i) (u : Fin n) (hu : π u ≠ u)
    (support : ∀ i, π i ≠ i → u.val ≤ i.val ∧ i.val ≤ n-1-u.val) : False := by
  have even : (moved π).length % 2 = 0 := RookEven.moved_even hinv
  have pos := nonempty hn opt hinv
  have count := support_count π u.val (fun i hi => (support i hi).1)
  exact diagImpossible' RookIntervals.short_intervals hn
    (show n-1-u.val < n by omega) (by omega) even (by omega)
    (diagonal_swap opt (by omega) hinv u hu support)
    (RookScore.score_bound (by omega) hinv)
    (middle_lower hn opt) (fun h => RookFamily.optimum_lower h opt)

private def radius (i : Fin n) : Nat := min i.val (turn i).val

private theorem closest (xs : List (Fin n)) (h : 0 < xs.length) :
    ∃ u ∈ xs, ∀ i ∈ xs, radius u ≤ radius i := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    by_cases t : 0 < xs.length
    · obtain ⟨u,hu,best⟩ := ih t
      by_cases e : radius x ≤ radius u
      · refine ⟨x, by simp, ?_⟩
        intro i hi
        rcases List.mem_cons.mp hi with f | f
        · exact f.symm ▸ Nat.le_refl (radius x)
        · exact Nat.le_trans e (best i f)
      · refine ⟨u, List.mem_cons.mpr (Or.inr hu), ?_⟩
        intro i hi
        rcases List.mem_cons.mp hi with f | f
        · rw [f]
          omega
        · exact best i f
    · cases xs with
      | nil => exact ⟨x, by simp, by simp⟩
      | cons => simp at t

private def rotate (π : Fin n → Fin n) (i : Fin n) := turn (π (turn i))

private theorem rotated (opt : optimum π) (hinv : ∀ i, π (π i) = i) :
    optimum (rotate π) ∧ ∀ i, rotate π (rotate π i) = i := by
  have inv : ∀ i, rotate π (rotate π i) = i := by
    intro i
    simp only [rotate, turn_twice, hinv]
  have legal : isPerm (rotate π) := by
    intro i j h
    have e := congrArg (rotate π) h
    rw [inv i, inv j] at e
    exact e
  have sub : directions π ⊆ directions (rotate π) := by
    intro d hd
    obtain ⟨i,j,ne,eq⟩ := (mem_directions π d).mp hd
    have neq : turn i ≠ turn j := by
      intro e
      have f := congrArg turn e
      rw [turn_twice, turn_twice] at f
      exact ne f
    apply (mem_directions _ _).mpr
    refine ⟨turn i, turn j, neq, ?_⟩
    simp only [dir, rotate, turn_twice, gap_turn]
    exact eq
  have le : score π ≤ score (rotate π) := (nodup_distinct (raw π)).length_le_of_subset sub
  exact ⟨⟨legal, fun σ h => Nat.le_trans (opt.2 σ h) le⟩, inv⟩

private theorem large_excluded (hn : 150 ≤ n) (opt : optimum π)
    (hinv : ∀ i, π (π i) = i) : False := by
  obtain ⟨u, hu, best⟩ := closest (moved π) (nonempty hn opt hinv)
  have off : π u ≠ u := of_decide_eq_true (List.mem_filter.mp hu).2
  have least (i : Fin n) (h : π i ≠ i) : radius u ≤ radius i := by
    exact best i (List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true h⟩)
  by_cases left : u.val ≤ (turn u).val
  · apply oriented hn opt hinv u off
    intro i hi
    have h := least i hi
    simp only [radius, turn] at h left
    omega
  · obtain ⟨opt', hinv'⟩ := rotated opt hinv
    have off' : rotate π (turn u) ≠ turn u := by
      intro he
      have e := congrArg turn he
      simp only [rotate, turn_twice] at e
      exact off e
    apply oriented hn opt' hinv' (turn u) off'
    intro i hi
    have ne : π (turn i) ≠ turn i := by
      intro h
      exact hi ((congrArg turn h).trans (turn_twice i))
    have h := least (turn i) ne
    simp only [radius, turn_twice] at h
    simp only [turn] at h left ⊢
    omega

theorem excluded (hn : 9 ≤ n) (opt : optimum π)
    (hinv : ∀ i, π (π i) = i) : False := by
  by_cases h : n ≤ 149
  · have upper := ScoreCaps.diag_bound hinv
    have lower : diagCap phi n < score π := by
      by_cases t : n ≤ 53
      · exact Nat.lt_of_le_of_lt (diagCap_le_halfCap phi n) (small_half hn t opt)
      · rw [← score_eq π]
        exact RookWitnesses.opt_diag (by omega) h ((list_optimal_iff π opt.1).mpr opt)
    exact (Nat.not_lt.mpr upper) lower
  · exact large_excluded (by omega) opt hinv

#print axioms half_excluded
#print axioms excluded

end RookSwap.Diagonal
