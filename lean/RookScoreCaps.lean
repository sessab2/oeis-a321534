import RookBounds
import RookCaps

/-!
For each denominator q the primitive directions have first coordinates
coprime to q. Take the smaller of this totient bound and the explicit
symmetry bound, then concatenate the lists and apply a counting argument.
-/

namespace RookSwap.ScoreCaps
open RookBounds

variable {n : Nat} {π : Fin n → Fin n}

private theorem sorted_valid {x y : Nat} (hx : 0 < x) (le : x ≤ y) (hy : y < n) :
    0 < (normalize x y).1 ∧ (normalize x y).1 ≤ (normalize x y).2 ∧
    (normalize x y).2 < n ∧ Nat.gcd (normalize x y).1 (normalize x y).2 = 1 := by
  unfold normalize
  rw [Nat.min_eq_left le, Nat.max_eq_right le]
  exact ⟨Nat.div_gcd_pos_of_pos_left _ hx,
         Nat.div_le_div_right le,
         Nat.lt_of_le_of_lt (Nat.div_le_self y _) hy,
         (Nat.gcd_div (Nat.gcd_dvd_left x y) (Nat.gcd_dvd_right x y)).trans
           (Nat.div_self (Nat.gcd_pos_of_pos_left y hx))⟩

theorem valid {a q : Nat} (legal : isPerm π) (hd : present π (a,q)) :
    0 < a ∧ a ≤ q ∧ q < n ∧ Nat.gcd a q = 1 := by
  obtain ⟨i,j,ne,e⟩ := hd
  have dx := gap_pos ne
  have dy := gap_pos (show π i ≠ π j from fun he => ne (legal i j he))
  have xlt : gap i.val j.val < n := by unfold gap; omega
  have ylt : gap (π i).val (π j).val < n := by unfold gap; omega
  change 0 < (a,q).1 ∧ (a,q).1 ≤ (a,q).2 ∧ (a,q).2 < n ∧
    Nat.gcd (a,q).1 (a,q).2 = 1
  rw [← e]
  unfold dir
  by_cases h : gap i.val j.val ≤ gap (π i).val (π j).val
  · exact sorted_valid dx h ylt
  · rw [normalize_comm]
    exact sorted_valid dy (by omega) xlt

private theorem residues (q m : Nat) :
    ∃ xs : List Nat, xs.length ≤ total (fun a => if Nat.gcd a q = 1 then 1 else 0) m ∧
      xs.length ≤ m ∧ ∀ a, a < m → Nat.gcd a q = 1 → a ∈ xs := by
  induction m with
  | zero => exact ⟨[], Nat.le_refl _, Nat.le_refl _, fun _ h => False.elim (by omega)⟩
  | succ m ih =>
    obtain ⟨xs, len, le, ok⟩ := ih
    rw [total_succ _ m]
    by_cases h : Nat.gcd m q = 1
    · rw [if_pos h]
      refine ⟨m :: xs, by rw [List.length_cons]; omega, by rw [List.length_cons]; omega, ?_⟩
      intro a ha hg
      by_cases e : a = m
      · exact List.mem_cons.mpr (Or.inl e)
      · exact List.mem_cons.mpr (Or.inr (ok a (by omega) hg))
    · rw [if_neg h]
      refine ⟨xs, by omega, by omega, ?_⟩
      intro a ha hg
      have ne : a ≠ m := fun e => h (e ▸ hg)
      exact ok a (by omega) hg

theorem phi_labels (legal : isPerm π) (q : Nat) :
    ∃ ds : List Nat, ds.length ≤ phi q ∧ ds.length ≤ q ∧
      ∀ a, present π (a,q) → a ∈ ds := by
  by_cases h : q = 1
  · subst q
    refine ⟨[1], by decide, by decide, ?_⟩
    intro a ha
    obtain ⟨pos, le, _⟩ := valid legal ha
    exact List.mem_singleton.mpr (by omega)
  obtain ⟨xs, len, le, ok⟩ := residues q q
  refine ⟨xs, len, le, ?_⟩
  intro a ha
  obtain ⟨_, bound, _, hg⟩ := valid legal ha
  have ne : a ≠ q := by
    intro e
    rw [e, Nat.gcd_self] at hg
    exact h hg
  exact ok a (by omega) hg

private theorem combined_labels (legal : isPerm π) (bound : Nat → Nat)
    (small : ∀ q, 2*q < n → q ≤ bound q)
    (large : ∀ q, n ≤ 2*q → ∃ ds : List Nat, ds.length ≤ bound q ∧
        ∀ a, present π (a,q) → a ∈ ds) (q : Nat) :
    ∃ ds : List Nat, ds.length ≤ min (phi q) (bound q) ∧
      ∀ a, present π (a,q) → a ∈ ds := by
  obtain ⟨xs, hp, hq, ok⟩ := phi_labels legal q
  by_cases hg : n ≤ 2*q
  · obtain ⟨ys, hb, ok'⟩ := large q hg
    by_cases h : phi q ≤ bound q
    · exact ⟨xs, by omega, ok⟩
    · exact ⟨ys, by omega, ok'⟩
  · have := small q (by omega)
    exact ⟨xs, by omega, ok⟩

private theorem concat (cap : Nat → Nat)
    (row : ∀ q, ∃ ds : List Nat, ds.length ≤ cap q ∧ ∀ a, present π (a,q) → a ∈ ds)
    (m : Nat) :
    ∃ zs : List (Nat × Nat), zs.length ≤ total cap m ∧
      ∀ a q, q < m → present π (a,q) → (a,q) ∈ zs := by
  induction m with
  | zero => exact ⟨[], Nat.le_refl _, fun _ _ h => False.elim (by omega)⟩
  | succ m ih =>
    obtain ⟨zs, hz, cover⟩ := ih
    obtain ⟨xs, hx, ok⟩ := row m
    refine ⟨zs ++ xs.map (fun a => (a,m)), ?_, ?_⟩
    · rw [List.length_append, List.length_map, total_succ cap m]
      omega
    · intro a q hq present'
      apply List.mem_append.mpr
      by_cases h : q = m
      · subst q
        exact Or.inr (List.mem_map.mpr ⟨a, ok a present', rfl⟩)
      · exact Or.inl (cover a q (by omega) present')

private theorem score_bound (legal : isPerm π) (bound : Nat → Nat)
    (small : ∀ q, 2*q < n → q ≤ bound q)
    (large : ∀ q, n ≤ 2*q → ∃ ds : List Nat, ds.length ≤ bound q ∧
        ∀ a, present π (a,q) → a ∈ ds) :
    Gain.score π ≤ total (fun q => min (phi q) (bound q)) n := by
  obtain ⟨zs, hz, cover⟩ := concat (π := π) (fun q => min (phi q) (bound q))
    (combined_labels legal bound small large) n
  have sub : Gain.directions π ⊆ zs := by
    rintro ⟨a,q⟩ hd
    have hm := (Gain.mem_directions π (a,q)).mp hd
    exact cover a q (valid legal hm).2.2.1 hm
  exact Nat.le_trans ((Gain.nodup_distinct (Gain.raw π)).length_le_of_subset sub) hz

theorem half_bound (legal : isPerm π) (symm : ∀ i, π (turn i) = turn (π i)) :
    Gain.score π ≤ halfCap phi n := by
  apply score_bound legal (fun q => n-q+(n-q)%2)
  · intro q h
    omega
  · intro q h
    exact Caps.half_labels legal symm h

theorem diag_bound (hinv : ∀ i, π (π i) = i) :
    Gain.score π ≤ diagCap phi n := by
  have legal : isPerm π := by
    intro i j he
    have hh := congrArg π he
    rw [hinv i, hinv j] at hh
    exact hh
  apply score_bound legal (fun q => n-q)
  · intro q h
    omega
  · intro q h
    exact Caps.diag_labels hinv h

#print axioms half_bound
#print axioms diag_bound

end RookSwap.ScoreCaps
