import RookGain
import RookSmall

/-!
Alignment of the list representation used in the finite checks and the
Fin n → Fin n representation used to reason about swaps. The two loops
enumerate different witnesses, but their sets of directions coincide.
-/
namespace RookSwap.Bridge

open RookSwap

variable {n : Nat}

def rows (π : Fin n → Fin n) : List Nat :=
  (List.finRange n).map (fun i => (π i).val)

theorem rows_length (π : Fin n → Fin n) : (rows π).length = n := by
  simp [rows]

theorem row_at (π : Fin n → Fin n) (i : Fin n) :
    (rows π)[i.val]! = (π i).val := by
  have hi : i.val < (rows π).length := by rw [rows_length]; exact i.isLt
  rw [getElem!_pos (rows π) i.val hi]
  simp [rows] <;> rfl

theorem valid_rows {π : Fin n → Fin n} (hp : isPerm π) :
    RookSmall.Board n (rows π) := by
  have nd : (rows π).Nodup := by
    apply List.nodup_iff_eq_of_getElem_eq.mpr
    intro i j hi hj eq
    have ai : i < n := by simpa only [rows_length] using hi
    have aj : j < n := by simpa only [rows_length] using hj
    have eq' : (rows π)[i]! = (rows π)[j]! := by
      rw [getElem!_pos (rows π) i hi, getElem!_pos (rows π) j hj]
      exact eq
    have ep : (π ⟨i, ai⟩).val = (π ⟨j, aj⟩).val :=
      (row_at π ⟨i, ai⟩).symm.trans (eq'.trans (row_at π ⟨j, aj⟩))
    exact congrArg Fin.val (hp _ _ (Fin.ext ep))
  have subset : rows π ⊆ List.range n := by
    intro y h
    unfold rows at h
    obtain ⟨i, _, hi⟩ := List.mem_map.mp h
    rw [← hi]
    exact List.mem_range.mpr (π i).isLt
  unfold RookSmall.Board
  apply (List.perm_ext_iff_of_nodup nd (List.nodup_range)).mpr
  intro a
  refine ⟨fun h => subset h, ?_⟩
  intro ha
  by_cases h : a ∈ rows π
  · exact h
  · have nd' := List.nodup_cons.mpr ⟨h, nd⟩
    have sub : a :: rows π ⊆ List.range n := by
      intro y hy
      rcases List.mem_cons.mp hy with e | e
      · rw [e]
        exact ha
      · exact subset e
    have hlen := nd'.length_le_of_subset sub
    rw [List.length_cons, rows_length, List.length_range] at hlen
    omega

theorem of_board {p : List Nat} (hp : RookSmall.Board n p) :
    ∃ π : Fin n → Fin n, isPerm π ∧ rows π = p := by
  unfold RookSmall.Board at hp
  have hl := hp.length_eq.trans List.length_range
  have nd : p.Nodup := hp.symm.nodup List.nodup_range
  have index : ∀ i : Fin n, i.val < p.length := by
    intro i
    rw [hl]
    exact i.isLt
  have bounded : ∀ i : Fin n, p[i.val]'(index i) < n := by
    intro i
    apply List.mem_range.mp
    apply hp.mem_iff.mp
    exact List.mem_iff_getElem.mpr ⟨i.val, index i, rfl⟩
  let π : Fin n → Fin n := fun i => ⟨p[i.val]'(index i), bounded i⟩
  refine ⟨π, ?_, ?_⟩
  · intro i j eq
    apply Fin.ext
    apply (List.nodup_iff_eq_of_getElem_eq.mp nd) _ _ (index i) (index j)
    exact congrArg Fin.val eq
  · apply List.ext_getElem ((rows_length π).trans hl.symm)
    intro i hi hj
    have hin : i < n := by simpa only [rows_length] using hi
    have hz : (rows π)[i]! = p[i] := row_at π ⟨i, hin⟩
    rw [getElem!_pos (rows π) i hi] at hz
    exact hz

private theorem aligned (π : Fin n → Fin n) (i j : Fin n) (lt : j.val < i.val) :
    RookSmall.direction (i.val-j.val)
      (((rows π)[i.val]! - (rows π)[j.val]!) + ((rows π)[j.val]! - (rows π)[i.val]!)) =
    dir π i j := by
  rw [row_at π i, row_at π j]
  unfold dir
  rw [show gap i.val j.val = i.val - j.val by unfold gap; omega] <;> rfl

theorem list_iff_present (π : Fin n → Fin n) (d : Nat × Nat) :
    d ∈ RookSmall.directionList (rows π) ↔ present π d := by
  unfold RookSmall.directionList
  rw [rows_length]
  constructor
  · intro h
    obtain ⟨a, ha, mem⟩ := List.mem_flatMap.mp h
    obtain ⟨b, hb, eq⟩ := List.mem_map.mp mem
    have hi := List.mem_range.mp ha
    have lt := List.mem_range.mp hb
    have hj := Nat.lt_trans lt hi
    let i : Fin n := ⟨a, hi⟩
    let j : Fin n := ⟨b, hj⟩
    have ne : i ≠ j := fun e => (Nat.ne_of_lt lt) (congrArg Fin.val e.symm)
    exact ⟨i, j, ne, (aligned π i j lt).symm.trans eq⟩
  · rintro ⟨i, j, ne, eq⟩
    have ordered : ∃ a b : Fin n, b.val < a.val ∧ dir π a b = d := by
      have neq : i.val ≠ j.val := fun e => ne (Fin.ext e)
      by_cases h : j.val < i.val
      · exact ⟨i,j,h,eq⟩
      · exact ⟨j,i,by omega,(dir_comm π j i).trans eq⟩
    obtain ⟨a,b,lt,he⟩ := ordered
    apply List.mem_flatMap.mpr
    refine ⟨a.val, List.mem_range.mpr a.isLt, ?_⟩
    exact List.mem_map.mpr ⟨b.val, List.mem_range.mpr lt, (aligned π a b lt).trans he⟩

theorem score_eq (π : Fin n → Fin n) :
    RookSmall.score (rows π) = Gain.score π := by
  let s := Std.HashSet.ofList (RookSmall.directionList (rows π))
  have nd : s.toList.Nodup := by
    have pw : List.Pairwise (fun a b => (a == b) = false) s.toList :=
      Std.HashSet.distinct_toList
    apply List.nodup_iff_pairwise_ne.mpr
    refine List.Pairwise.imp ?_ pw
    intro a b he e
    rw [e] at he
    simp at he
  have pm : s.toList.Perm (Gain.directions π) := by
    apply (List.perm_ext_iff_of_nodup nd (Gain.nodup_distinct (Gain.raw π))).mpr
    intro d
    dsimp only [s]
    rw [Std.HashSet.mem_toList, Std.HashSet.mem_ofList, List.contains_iff_mem,
      list_iff_present]
    exact (Gain.mem_directions π d).symm
  exact (Std.HashSet.length_toList (m := s)).symm.trans pm.length_eq

theorem list_optimal_iff (π : Fin n → Fin n) (legal : isPerm π) :
    RookSmall.Optimal n (rows π) ↔ Gain.optimum π := by
  constructor
  · intro h
    refine ⟨legal, ?_⟩
    intro σ valid
    rw [← score_eq σ, ← score_eq π]
    exact h.2 _ (valid_rows valid)
  · intro h
    refine ⟨valid_rows legal, ?_⟩
    intro p valid
    obtain ⟨σ, ok, e⟩ := of_board valid
    rw [← e, score_eq σ, score_eq π]
    exact h.2 σ ok

theorem of_optimal {p : List Nat} (hp : RookSmall.Optimal n p) :
    ∃ π : Fin n → Fin n, Gain.optimum π ∧ rows π = p := by
  obtain ⟨π, ok, e⟩ := of_board hp.1
  refine ⟨π, (list_optimal_iff π ok).mp ?_, e⟩
  rw [e]
  exact hp

end RookSwap.Bridge
