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

private theorem primitive_rows (n q s m : Nat) (hn : q ≤ n) (hm : m ≤ q) :
    ∃ ys : List Nat, ys.Nodup ∧
      ys.length = total (fun t => if Nat.gcd t q = 1 then 1 else 0) m ∧
      ∀ y ∈ ys, ∃ t, t < m ∧ Nat.gcd t q = 1 ∧ y = chooseRow n q s t := by
  induction m with
  | zero => exact ⟨[], by simp, rfl, by simp⟩
  | succ m ih =>
    obtain ⟨ys, nd, len, all⟩ := ih (by omega)
    by_cases h : Nat.gcd m q = 1
    · refine ⟨chooseRow n q s m :: ys, ?_, ?_, ?_⟩
      · refine List.nodup_cons.mpr ⟨?_, nd⟩
        intro mem
        obtain ⟨t, ht, _, e⟩ := all _ mem
        have eq := row_injective (n:=n) (q:=q) (s:=s) (t:=m) (b:=t) hn hm (by omega) e
        omega
      · rw [List.length_cons, len, total_succ _ m, if_pos h]
      · intro y hy
        rcases List.mem_cons.mp hy with e | e
        · exact ⟨m, Nat.lt_succ_self m, h, e⟩
        · obtain ⟨t, ht, hg, eq⟩ := all y e
          exact ⟨t, Nat.lt_succ_of_lt ht, hg, eq⟩
    · refine ⟨ys, nd, ?_, ?_⟩
      · rw [len, total_succ _ m, if_neg h, Nat.add_zero]
      · intro y hy
        obtain ⟨t, ht, hg, eq⟩ := all y hy
        exact ⟨t, Nat.lt_succ_of_lt ht, hg, eq⟩

private def blocked (s : Nat) : List Nat → List Nat
  | [] => []
  | a :: ds => (s+a) :: (s-a) :: blocked s ds

private theorem blocked_size (s : Nat) (ds : List Nat) :
    (blocked s ds).length = 2*ds.length := by
  induction ds with
  | nil => rfl
  | cons x xs ih =>
    rw [blocked, List.length_cons, List.length_cons, ih, List.length_cons]
    omega

private theorem mem_blocked (s y : Nat) (ds : List Nat) (h : gap y s ∈ ds) :
    y ∈ blocked s ds := by
  induction ds with
  | nil => simp at h
  | cons x xs ih =>
    rw [blocked, List.mem_cons, List.mem_cons]
    rcases List.mem_cons.mp h with e | e
    · unfold gap at e
      by_cases hys : s ≤ y
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (ih e))

open Classical in
private noncomputable def targets (π : Fin n → Fin n) (u : Fin n) (q : Nat) :
    List (Fin n) → List Nat
  | [] => []
  | v :: vs => if hit π u v q then (π v).val :: targets π u q vs else targets π u q vs

private theorem targets_size (π : Fin n → Fin n) (u : Fin n) (q : Nat)
    (vs : List (Fin n)) :
    (targets π u q vs).length = across (fun v => bonus π u v q) vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [targets, across]
    by_cases h : hit π u v q
    · have one : bonus π u v q = 1 := by unfold bonus; rw [if_pos h]
      rw [if_pos h, List.length_cons, ih, one, Nat.add_comm]
    · have zero : bonus π u v q = 0 := by unfold bonus; rw [if_neg h]
      rw [if_neg h, ih, zero, Nat.zero_add]

private theorem mem_targets {π : Fin n → Fin n} {u v : Fin n} {q : Nat}
    (vs : List (Fin n)) (hv : v ∈ vs) (h : hit π u v q) :
    (π v).val ∈ targets π u q vs := by
  induction vs with
  | nil => simp at hv
  | cons t ts ih =>
    rw [targets]
    rcases List.mem_cons.mp hv with e | e
    · subst t
      rw [if_pos h]
      exact List.mem_cons.mpr (Or.inl rfl)
    · split
      · exact List.mem_cons.mpr (Or.inr (ih e))
      · exact ih e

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
  obtain ⟨ys, nd, len, all⟩ := primitive_rows n q (π w).val q (by omega) (Nat.le_refl q)
  have sub : ys ⊆ (excluded ++ blocked (π w).val old) ++ targets π u q vs := by
    intro y hy
    obtain ⟨t, ht, hg, eq⟩ := all y hy
    have good := valid_row ht hq hlo hs (π w).isLt hg
    rw [← eq] at good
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
      exact Or.inr (ey.symm ▸ mem_targets vs hv actual)
  have count := nd.length_le_of_subset sub
  rw [len, List.length_append, List.length_append, blocked_size, targets_size] at count
  exact count

end RookSwap.Rows
