import RookExchange

/-!
Local lower bound on the number of profitable partner rows for a given q.
The proof chooses one row per reduced residue, excludes previously seen
directions at a cost of at most two rows each, and counts what is left.
-/
namespace RookSwap.Rows

open RookSwap RookSwap.Exchange RookBounds

variable {n : Nat}

private def chooseRow (n q s t : Nat) :=
  if s+t < n then s+t else s+t-q

private theorem row_injective {q s t b : Nat} (hn : q ≤ n) (ht : t < q) (hb : b < q)
    (eq : chooseRow n q s t = chooseRow n q s b) : t = b := by
  unfold chooseRow at eq
  by_cases i : s+t < n <;> by_cases j : s+b < n <;> simp [i, j] at eq <;> omega

private theorem valid_row {q s t lo : Nat} (ht : t < q) (hq : 2 ≤ q)
    (hlo : lo + q ≤ n) (hs : lo ≤ s) (hsn : s < n)
    (hcop : Nat.gcd t q = 1) :
    lo ≤ chooseRow n q s t ∧ chooseRow n q s t < n ∧
    0 < gap (chooseRow n q s t) s ∧ gap (chooseRow n q s t) s < q ∧
    Nat.gcd q (gap (chooseRow n q s t) s) = 1 := by
  have pos : 0 < t := by
    by_cases h : t = 0
    · rw [h, Nat.gcd_zero_left] at hcop
      omega
    · omega
  unfold chooseRow
  by_cases a : s+t < n
  · rw [if_pos a, show gap (s+t) s = t by unfold gap; omega]
    exact ⟨by omega, a, pos, ht, (Nat.gcd_comm q t).trans hcop⟩
  · have gd : Nat.gcd q (q-t) = 1 := by
      have h₁ := Nat.gcd_dvd_left q (q-t)
      have h₂ := Nat.gcd_dvd_right q (q-t)
      have h₃ := Nat.dvd_sub h₁ h₂
      rw [show q-(q-t) = t by omega] at h₃
      have h₄ := Nat.dvd_gcd h₃ h₁
      rw [hcop] at h₄
      exact Nat.eq_one_of_dvd_one h₄
    rw [if_neg a, show gap (s+t-q) s = q-t by unfold gap; omega]
    exact ⟨by omega, by omega, by omega, by omega, gd⟩

private def blocked (s : Nat) (ds : List Nat) :=
  ds.flatMap fun a => [s+a, s-a]

private theorem blocked_size (s : Nat) (ds : List Nat) :
    (blocked s ds).length = 2*ds.length := by
  rw [blocked, List.length_flatMap]
  change (ds.map (fun _ => 2)).sum = _
  rw [List.map_const', List.sum_replicate_nat, Nat.mul_comm]

private theorem mem_blocked (s y : Nat) (ds : List Nat) (h : gap y s ∈ ds) :
    y ∈ blocked s ds := by
  refine List.mem_flatMap.mpr ⟨_, h, ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, gap]
  omega

open Classical in
private noncomputable def targets (π : Fin n → Fin n) (u : Fin n) (q : Nat)
    (vs : List (Fin n)) :=
  (vs.filter (fun v => decide (hit π u v q))).map (fun v => (π v).val)

private theorem targets_size (π : Fin n → Fin n) (u : Fin n) (q : Nat)
    (vs : List (Fin n)) :
    (targets π u q vs).length = across (fun v => bonus π u v q) vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    by_cases h : hit π u v q <;> simp [targets, across, bonus, h, Nat.add_comm] at ih ⊢ <;> omega

/-- The total number of primitive opportunities for this q is at most the
number of excluded rows plus twice the number of existing q-directions
plus the number of genuine gains. The partners are indexed by column. -/
theorem row_count (π : Fin n → Fin n) (u w : Fin n)
    (lo q : Nat) (hq : 2 ≤ q) (hx : w.val = u.val + q)
    (hlo : lo+q ≤ n) (hs : lo ≤ (π w).val)
    (vs : List (Fin n)) (excluded old : List Nat)
    (cover : ∀ y, lo ≤ y → y < n →
      y ∈ excluded ∨ y = (π u).val ∨ ∃ v ∈ vs, y = (π v).val)
    (seen : ∀ a, present π (a,q) → a ∈ old) :
    phi q ≤ excluded.length + 2*old.length + across (fun v => bonus π u v q) vs := by
  classical
  let ys := (residues q).map (chooseRow n q (π w).val)
  have nd : ys.Nodup := by
    apply (List.nodup_range.filter _).map_injOn
    intro t ht b hb
    exact row_injective (by omega) (mem_residues.mp ht).1 (mem_residues.mp hb).1
  have sub : ys ⊆ (excluded ++ blocked (π w).val old) ++ targets π u q vs := by
    intro y hy
    obtain ⟨t, mem, eq⟩ := List.mem_map.mp hy
    obtain ⟨ht, hg⟩ := mem_residues.mp mem
    have good := valid_row ht hq hlo hs (π w).isLt hg
    rw [eq] at good
    obtain ⟨yl, yu, pos, lt, cop⟩ := good
    rw [List.mem_append, List.mem_append]
    by_cases existed : present π (gap y (π w).val, q)
    · exact Or.inl (Or.inr (mem_blocked _ _ _ (seen _ existed)))
    rcases cover y yl yu with h | h | h
    · exact Or.inl (Or.inl h)
    · have uw : u ≠ w := by intro e; rw [e] at hx; omega
      exfalso
      apply existed
      refine ⟨u, w, uw, ?_⟩
      have gx : gap u.val w.val = q := by unfold gap; omega
      have m : min q (gap y (π w).val) = gap y (π w).val := by omega
      have M : max q (gap y (π w).val) = q := by omega
      unfold dir
      rw [gx, ← h]
      simp [normalize, cop, m, M]
    · obtain ⟨v, hv, ey⟩ := h
      have actual : hit π u v q :=
        coordinate_hit π u v w hx (by omega) (congrArg (fun z => gap z (π w).val) ey.symm)
          pos lt cop existed
      exact Or.inr (List.mem_map.mpr ⟨v, List.mem_filter.mpr ⟨hv, decide_eq_true actual⟩, ey.symm⟩)
  have count := nd.length_le_of_subset sub
  simpa only [ys, List.length_map, ← phi_eq_length, List.length_append, blocked_size, targets_size]
    using count

end RookSwap.Rows
