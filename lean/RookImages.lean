import RookCaps

/-!
The two axis reversals generate a four-element orbit. The orbit of the
inverse permutation is disjoint from it, since any overlap would yield
either a half turn or a diagonal symmetry of an optimum.
-/
namespace RookSwap.Images

open RookSwap RookSwap.Bridge RookSwap.Gain

variable {n : Nat}

abbrev BoardFn (n : Nat) := Fin n → Fin n

def X (π : BoardFn n) (i : Fin n) := π (turn i)
def Y (π : BoardFn n) (i : Fin n) := turn (π i)

theorem xx (π : BoardFn n) : X (X π) = π := by
  funext i
  simp only [X, turn_twice]

theorem yy (π : BoardFn n) : Y (Y π) = π := by
  funext i
  simp only [Y, turn_twice]

theorem yx (π : BoardFn n) : Y (X π) = X (Y π) := rfl

theorem rowsX (π : BoardFn n) : rows (X π) = (rows π).reverse := by
  apply List.ext_getElem (by simp only [List.length_reverse, rows_length])
  intro i hi hj
  rw [List.getElem_reverse hj]
  simp [rows, X, turn] <;> rfl

theorem rowsY (π : BoardFn n) :
    rows (Y π) = RookSmall.flipRows (rows π) := by
  unfold RookSmall.flipRows
  rw [rows_length]
  simp only [rows, Y, turn, List.map_map, Function.comp_def]

theorem rows_inj (π σ : BoardFn n) (h : rows π = rows σ) : π = σ := by
  funext i
  apply Fin.ext
  rw [← row_at π i, ← row_at σ i, h]

theorem index_at (xs : List Nat) (nd : xs.Nodup) {i : Nat}
    (h : i < xs.length) : xs.idxOf xs[i] = i := by
  induction xs generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    obtain ⟨fresh, ns⟩ := List.nodup_cons.mp nd
    cases i with
    | zero => simp
    | succ j =>
      have hj : j < xs.length := Nat.lt_of_succ_lt_succ h
      have ne : x ≠ xs[j] := by
        intro he
        apply fresh
        rw [he]
        exact List.mem_iff_getElem.mpr ⟨j, hj, rfl⟩
      simp [List.idxOf_cons, beq_eq_false_iff_ne.mpr ne, ih ns hj]

theorem rowsInv (π σ : BoardFn n) (legal : isPerm π) (right : ∀ i, π (σ i) = i) :
    rows σ = (List.range (rows π).length).map (fun y => (rows π).idxOf y) := by
  have pr : (rows π).Perm (List.range n) := valid_rows legal
  have nd := pr.symm.nodup List.nodup_range
  rw [rows_length]
  apply List.ext_getElem (by simp only [rows_length, List.length_map, List.length_range])
  intro i hi hj
  have hin : i < n := by simpa only [rows_length] using hi
  let j : Fin n := ⟨i, hin⟩
  have hs : (σ j).val < (rows π).length := by rw [rows_length]; exact (σ j).isLt
  have he : (rows π)[(σ j).val]'hs = i := by
    have e := row_at π (σ j)
    rw [getElem!_pos (rows π) (σ j).val hs, right] at e
    exact e
  have e := index_at (rows π) nd hs
  rw [he] at e
  have k : (rows σ)[i]! = (σ j).val := row_at σ j
  rw [getElem!_pos (rows σ) i hi] at k
  rw [List.getElem_map, List.getElem_range]
  exact k.trans e.symm

theorem optimalY (π : BoardFn n) (opt : optimum π) : optimum (Y π) := by
  have eq : score (Y π) = score π := by
    simp only [score, directions, raw, dir, Y, gap_turn]
  refine ⟨?_, ?_⟩
  · intro i j h
    have e := congrArg turn h
    simp only [Y, turn_twice] at e
    exact opt.1 i j e
  · intro σ h
    rw [eq]
    exact opt.2 σ h

def orbit (π : BoardFn n) := [π, X π, Y π, X (Y π)]

theorem orbit_nd (hn : 9 ≤ n) (π σ : BoardFn n)
    (left : ∀ i, σ (π i) = i) (right : ∀ i, π (σ i) = i)
    (anti : X π ≠ Y π) : (orbit π).Nodup := by
  let z : Fin n := ⟨0, by omega⟩
  have changed : z ≠ turn z := by
    intro h
    have hv := congrArg Fin.val h
    simp only [turn, z] at hv
    omega
  have ax : π ≠ X π := by
    intro he
    have h := congrArg σ (congrFun he z)
    simp only [X, left] at h
    exact changed h
  have ay : π ≠ Y π := by
    intro he
    have h := congrFun he (σ z)
    simp only [Y, right] at h
    exact changed h
  have axy : π ≠ X (Y π) := by
    intro he
    exact anti ((congrArg X he).trans (xx (Y π)))
  have xxy : X π ≠ X (Y π) := by
    intro he
    exact ay ((xx π).symm.trans ((congrArg X he).trans (xx (Y π))))
  have yxy : Y π ≠ X (Y π) := by
    intro he
    have e := congrArg Y he
    simp only [yx, yy] at e
    exact ax e
  simp [orbit, List.nodup_cons, ax, ay, axy, anti, xxy, yxy]

theorem closedX {π σ : BoardFn n} (h : σ ∈ orbit π) : X σ ∈ orbit π := by
  simp only [orbit, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with e|e|e|e <;> rw [e] <;> simp [orbit, xx]

theorem closedY {π σ : BoardFn n} (h : σ ∈ orbit π) : Y σ ∈ orbit π := by
  simp only [orbit, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with e|e|e|e <;> rw [e] <;> simp [orbit, yx, yy]

theorem disjoint {π σ ρ : BoardFn n} (apart : σ ∉ orbit π)
    (h : ρ ∈ orbit π) (t : ρ ∈ orbit σ) : False := by
  apply apart
  simp only [orbit, List.mem_cons, List.not_mem_nil, or_false] at t
  rcases t with e|e|e|e <;> rw [e] at h
  · exact h
  · simpa only [xx] using closedX h
  · simpa only [yy] using closedY h
  · simpa only [xx, yy] using closedY (closedX h)

theorem together {xs ys : List (BoardFn n)}
    (ndx : xs.Nodup) (ndy : ys.Nodup) (sep : ∀ z, z ∈ xs → z ∈ ys → False) :
    (xs ++ ys).Nodup := by
  refine List.nodup_append.mpr ⟨ndx, ndy, ?_⟩
  rintro z hx _ hy rfl
  exact sep z hx hy

theorem map_rows {xs : List (BoardFn n)} (nd : xs.Nodup) :
    (xs.map rows).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨ne, ns⟩ := List.nodup_cons.mp nd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih ns⟩
    intro h
    obtain ⟨y, m, he⟩ := List.mem_map.mp h
    exact ne ((rows_inj y x he) ▸ m)

def four (p : List Nat) :=
  [p, p.reverse, RookSmall.flipRows p, (RookSmall.flipRows p).reverse]

theorem four_eq (π : BoardFn n) : four (rows π) = (orbit π).map rows := by
  simp only [four, orbit, List.map_cons, List.map_nil, rowsX, rowsY]

theorem large_asymmetry (n : Nat) (hn : 9 ≤ n)
    (noHalf : ∀ π : Fin n → Fin n, optimum π → (∀ i, π (turn i) = turn (π i)) → False)
    (noDiag : ∀ π : Fin n → Fin n, optimum π → (∀ i, π (π i) = i) → False) :
    RookSmall.AsymmetricOptima n := by
  intro p hp
  obtain ⟨π, opt, hπ⟩ := of_optimal hp
  obtain ⟨σ, left, right⟩ := Caps.inverse_of_legal opt.1
  have anti : X π ≠ Y π := fun e => noHalf π opt (congrFun e)
  have anti' : X σ ≠ Y σ := by
    intro e
    apply noHalf π opt
    intro i
    have h := congrArg π (congrFun e (π i))
    unfold X Y at h
    rw [left i, right (turn (π i))] at h
    exact h.symm
  have square : (∀ i, π (π i) = turn i) → False := by
    intro sq
    apply noHalf π opt
    intro i
    exact (congrArg π (sq i).symm).trans (sq (π i))
  have apart : σ ∉ orbit π := by
    intro h
    simp only [orbit, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with e|e|e|e
    · rw [e] at left
      exact noDiag π opt left
    · apply square
      intro i
      have he := right (turn i)
      rw [e] at he
      simpa only [X, turn_twice] using he
    · apply square
      intro i
      have he := congrArg turn (left i)
      rw [e] at he
      simpa only [Y, turn_twice] using he
    · apply noDiag (Y π) (optimalY π opt)
      intro i
      have he := left i
      rw [e] at he
      exact he
  rw [← hπ]
  change (four (rows π) ++ four ((List.range (rows π).length).map
    (fun y => (rows π).idxOf y))).Nodup
  rw [← rowsInv π σ opt.1 right, four_eq π, four_eq σ, ← List.map_append]
  exact map_rows (together (orbit_nd hn π σ left right anti)
    (orbit_nd hn σ π right left anti') (fun _ => disjoint apart))

end RookSwap.Images
