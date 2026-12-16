import RookBounds

/-!
The numerical checks for inequalities (1) and (2). The four closed Bool
computations are discharged by native_decide and rely on the Lean compiler
and runtime. The functions reduce the finite inequalities to arithmetic
over positive-integer counts. They do not prove the geometric premises.
-/

namespace RookBounds

/-- A cache used only for the finite computations. -/
def table : Array Nat := ((List.range 4001).map phi).toArray

def lookup (t : Array Nat) (q : Nat) :=
  if h : q < t.size then t[q] else phi q

theorem lookup_table : lookup table = phi := by
  funext q
  unfold lookup
  split
  · simp [table]
  · rfl

def halfTests (φ : Nat → Nat) : Bool :=
  (List.range 4001).all fun n =>
    decide (54 ≤ n → 3*(n-1) < half φ n)

/-- The tested threshold for hypothetical even r is cut (B+1) + 2. -/
def middleTests (φ : Nat → Nat) : Bool :=
  (List.range 799).all fun B =>
    let t := cut (B+1) + 2
    decide (B+1 < t ∨ t-2 < diag φ B t)

/-- The strict lower bound on r for n ≥ 800 allows a universal threshold. -/
def highThreshold (B : Nat) := max 134 ((B+1)/6 + 1)

def highTests (φ : Nat → Nat) : Bool :=
  (List.range 4000).all fun B =>
    let t := highThreshold B
    decide (B+1 < t ∨ t-2 < diag φ B t)

def cutTests : Bool :=
  (List.range 800).all fun n =>
    decide (150 ≤ n → cut n < n ∧ cut n % 2 = 0) &&
    (List.range n).all (fun B => decide (cut (B+1) ≤ cut n))

theorem checkedHalf : halfTests phi = true := by
  rw [← lookup_table]
  native_decide

theorem checkedMiddle : middleTests phi = true := by
  rw [← lookup_table]
  native_decide

theorem checkedHigh : highTests phi = true := by
  rw [← lookup_table]
  native_decide

theorem checkedCuts : cutTests = true := by native_decide

theorem half_finite {n : Nat} (hn : 54 ≤ n) (hi : n ≤ 4000) :
    3*(n-1) < half phi n := by
  have h := checkedHalf
  unfold halfTests at h
  have t := List.all_eq_true.mp h n (List.mem_range.mpr (by omega))
  exact (of_decide_eq_true t) hn

theorem halfImpossible {n : Nat} (short : ShortIntervals phi)
    (hn : 54 ≤ n) (hswap : half phi n ≤ 3*(n-1)) : False := by
  by_cases h : n ≤ 4000
  · exact (Nat.not_lt.mpr hswap) (half_finite hn h)
  · exact (Nat.not_lt.mpr hswap) (half_large short (by omega))

theorem middle_bound {n B r : Nat} (hn : 150 ≤ n) (hu : n < 800) (hB : B < n)
    (he : r % 2 = 0) (hc : r ≤ B+1) (hswap : diag phi B r ≤ r-2) :
    r ≤ cut n ∧ cut n < n := by
  have h := checkedMiddle
  unfold middleTests at h
  have step := List.all_eq_true.mp h B (List.mem_range.mpr (by omega))
  have hsmall := diag_threshold (t:=cut (B+1)+2) hc hswap (by omega)
      (of_decide_eq_true step)
  have c := checkedCuts
  unfold cutTests at c
  have htest := List.all_eq_true.mp c n (List.mem_range.mpr hu)
  obtain ⟨hl, hm⟩ := Bool.and_eq_true_iff.mp htest
  have hle : cut n < n ∧ cut n % 2 = 0 := (of_decide_eq_true hl) hn
  have hmono : cut (B+1) ≤ cut n :=
    of_decide_eq_true (List.all_eq_true.mp hm B (List.mem_range.mpr hB))
  omega

theorem diag_high_finite {B r : Nat} (hB : B < 4000)
    (hc : r ≤ B+1) (hswap : diag phi B r ≤ r-2) :
    r < 134 ∨ 6*r ≤ B+1 := by
  have h := checkedHigh
  unfold highTests at h
  have step := List.all_eq_true.mp h B (List.mem_range.mpr hB)
  have ht : 2 ≤ highThreshold B := by unfold highThreshold; omega
  have hsmall := diag_threshold hc hswap ht (of_decide_eq_true step)
  unfold highThreshold at hsmall
  omega

theorem diagImpossible' {n B r S : Nat} (short : ShortIntervals phi)
    (hn : 150 ≤ n) (hB : B < n) (hr : 2 ≤ r)
    (he : r % 2 = 0) (hc : r ≤ B+1)
    (hswap : diag phi B r ≤ r-2)
    (hscore : S ≤ scoreLimit n r)
    (hmed : n < 800 → scoreLimit n (cut n) < S)
    (hlow : 800 ≤ n → n*n+12 < 12*S) : False := by
  by_cases hu : n < 800
  · obtain ⟨hrc, hcn⟩ := middle_bound hn hu hB he hc hswap
    exact (Nat.not_lt.mpr (Nat.le_trans hscore (scoreLimit_mono hrc hcn))) (hmed hu)
  · have hlo : 800 ≤ n := by omega
    have hmany := many_moved hscore (hlow hlo)
    by_cases hb : B < 4000
    · have := diag_high_finite hb hc hswap
      omega
    · have := diag_large short (by omega) hr hswap
      omega

end RookBounds
