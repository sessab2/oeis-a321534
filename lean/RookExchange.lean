import RookGain
import RookBounds

/-!
For a fixed anchor rook and a list of potential partners, count new
directions by their larger component. This gives the upper side of the
two swap inequalities. The coordinate incidence lower bounds are
explicit premises of the last two theorems.
-/

namespace RookSwap.Exchange

open RookSwap RookSwap.Gain RookBounds

variable {n : Nat}

def hit (π : Fin n → Fin n) (u v : Fin n) (q : Nat) : Prop :=
  ∃ a, present (swap π u v) (a,q) ∧ ¬ present π (a,q)

/-- A primitive new displacement to an unmoved third rook witnesses a hit. -/
theorem coordinate_hit (π : Fin n → Fin n) (u v w : Fin n)
    {a q : Nat} (hx : w.val = u.val + q) (hq : 0 < q)
    (hy : gap (π v).val (π w).val = a) (ha : 0 < a) (hlt : a < q)
    (hgcd : Nat.gcd q a = 1) (absent : ¬ present π (a,q)) :
    hit π u v q := by
  have hwu : w ≠ u := by
    intro e
    rw [e] at hx
    omega
  have hwv : w ≠ v := by
    intro e
    rw [e] at hy
    unfold gap at hy
    omega
  have hg : gap u.val w.val = q := by
    unfold gap
    omega
  have eu : swap π u v u = π v := by simp [swap]
  have ew : swap π u v w = π w := by simp [swap, hwu, hwv]
  refine ⟨a, ⟨u, w, Ne.symm hwu, ?_⟩, absent⟩
  unfold dir
  rw [eu, ew, hg, hy]
  have m : min q a = a := by omega
  have M : max q a = q := by omega
  simp [normalize, m, M, hgcd]

private theorem extract (π : Fin n → Fin n) (u v : Fin n)
    (qs : List Nat) (nd : qs.Nodup) (hall : ∀ q ∈ qs, hit π u v q) :
    ∃ ds : List Direction, gains π (swap π u v) ds ∧ ds.length = qs.length ∧
      ∀ d ∈ ds, d.2 ∈ qs := by
  induction qs with
  | nil => exact ⟨[], ⟨by simp, by simp⟩, rfl, by simp⟩
  | cons q qs ih =>
    obtain ⟨fresh, nt⟩ := List.nodup_cons.mp nd
    obtain ⟨a, ha⟩ := hall q (by simp)
    obtain ⟨ds, ⟨nds, good⟩, len, proj⟩ :=
      ih nt (fun r hr => hall r (List.mem_cons.mpr (Or.inr hr)))
    refine ⟨(a,q) :: ds, ⟨?_, ?_⟩, ?_, ?_⟩
    · exact List.nodup_cons.mpr ⟨fun m => fresh (proj (a,q) m), nds⟩
    · intro d hd
      rcases List.mem_cons.mp hd with e | e
      · rw [e]
        exact ha
      · exact good d e
    · simp [len]
    · intro d hd
      rcases List.mem_cons.mp hd with e | e
      · rw [e]
        exact List.mem_cons.mpr (Or.inl rfl)
      · exact List.mem_cons.mpr (Or.inr (proj d e))

open Classical in
noncomputable def bonus (π : Fin n → Fin n) (u v : Fin n) (q : Nat) : Nat :=
  if hit π u v q then 1 else 0

theorem bonus_bound (π : Fin n → Fin n) (u v : Fin n) (b k : Nat)
    (upper : ∀ ds, gains π (swap π u v) ds → ds.length ≤ k) :
    total (bonus π u v) b ≤ k := by
  classical
  let qs := (List.range b).filter (fun q => decide (hit π u v q))
  have nd : qs.Nodup := List.nodup_range.filter _
  obtain ⟨ds, good, hd, _⟩ := extract π u v qs nd
    (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)
  have len : total (bonus π u v) b = qs.length := total_indicator (hit π u v) b
  rw [len, ← hd]
  exact upper ds good

def across {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => f x + across f xs

theorem double_count {α : Type} (vs : List α) (b k : Nat)
    (f : α → Nat → Nat) (g : Nat → Nat)
    (cols : ∀ v ∈ vs, total (f v) b ≤ k)
    (rows : ∀ q, q < b → g q ≤ across (fun v => f v q) vs) :
    total g b ≤ k * vs.length := by
  have step : ∀ t, t ≤ b → total g t ≤ total (fun q => across (fun v => f v q) vs) t := by
    intro t
    induction t with
    | zero => intro _; exact Nat.le_refl _
    | succ t ih =>
      intro ht
      rw [total_succ g t, total_succ _ t]
      exact Nat.add_le_add (ih (by omega)) (rows t ht)
  apply Nat.le_trans (step b (Nat.le_refl b))
  clear rows step
  induction vs with
  | nil =>
    have zero : total (fun _ => 0) b = 0 := by
      clear cols
      induction b with
      | zero => rfl
      | succ b ih => rw [total_succ _ b, ih, Nat.add_zero]
    change total (fun _ => 0) b ≤ k * 0
    rw [zero, Nat.mul_zero] <;> exact Nat.le_refl _
  | cons v vs ih =>
    have one := cols v (by simp)
    have rest := ih (fun w hw => cols w (List.mem_cons.mpr (Or.inr hw)))
    change total (fun q => f v q + across (fun w => f w q) vs) b ≤ _
    rw [total_add (g := f v) (h := fun q => across (fun w => f w q) vs) (fun _ => rfl) b,
        List.length_cons, Nat.mul_succ]
    omega

theorem half_necessary {π : Fin n → Fin n} (opt : optimum π)
    (u : Fin n) (symm : ∀ i, π (turn i) = turn (π i)) (hu : turn u ≠ u)
    (vs : List (Fin n)) (hv : ∀ v ∈ vs, turn v ≠ v ∧ turn u ≠ v)
    (len : vs.length ≤ n-1)
    (rows : ∀ q, q < n → halfTerm phi n q ≤ across (fun v => bonus π u v q) vs) :
    half phi n ≤ 3*(n-1) := by
  refine Nat.le_trans ?_ (Nat.mul_le_mul_left 3 len)
  refine double_count vs n 3 (bonus π u) (halfTerm phi n) ?_ rows
  intro v mem
  exact bonus_bound π u v n 3 (fun _ h =>
    halfTurn_bound opt u v symm hu (hv v mem).1 (hv v mem).2 h)

theorem diagonal_necessary (hn : 6 ≤ n) {π : Fin n → Fin n} (opt : optimum π)
    (u : Fin n) (hinv : ∀ i, π (π i) = i) (hu : π u ≠ u)
    (B r : Nat) (vs : List (Fin n))
    (hv : ∀ v ∈ vs, π v ≠ v ∧ π u ≠ v) (len : vs.length ≤ r-2)
    (rows : ∀ q, q < B+1 →
      diagTerm phi B r q ≤ across (fun v => bonus π u v q) vs) :
    diag phi B r ≤ r-2 := by
  have h : diag phi B r ≤ 1 * vs.length := by
    refine double_count vs (B+1) 1 (bonus π u) (diagTerm phi B r) ?_ rows
    intro v mem
    exact bonus_bound π u v (B+1) 1 (fun _ g =>
      diagonal_bound hn opt u v hinv hu (hv v mem).1 (hv v mem).2 g)
  rw [Nat.one_mul] at h
  exact Nat.le_trans h len

end RookSwap.Exchange
