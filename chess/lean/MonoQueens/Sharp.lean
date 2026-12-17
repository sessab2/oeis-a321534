import Board

/-!
# The two exceptions to the floor bound

The all-size estimate leaves just five small board sizes. Sum the same
weights directly on their lines, separately for each square color.
-/
namespace MonoQueens

variable {n color : Nat} {ps : List Cell}

private def axes (n : Nat) : List Int :=
  (List.range n).map (fun i : Nat => 2*(i : Int)+1-n)

private def diagonals (n p : Nat) : List Int :=
  ((List.range (2*n)).filter (fun i => i%2 == p%2)).map (fun i : Nat => (i : Int)+1-n)

private def total (n : Nat) (a b d e : List Int) : Int :=
  (a.map (F n)).sum + (b.map (F n)).sum + (d.map (G n)).sum + (e.map (G n)).sum

private def available (n c : Nat) : Int :=
  total n (axes n) (axes n) (diagonals n c) (diagonals n (c+n+1))

private theorem takeLine (L : List Int) (w : Int → Int) {x : Int} (h : x ∈ L) :
    (L.map w).sum = w x + ((L.erase x).map w).sum := by
  have same {a b : List Int} (hp : a.Perm b) : a.sum = b.sum := by
    induction hp with
    | nil => rfl
    | cons _ _ ih => simp [ih]
    | swap x y zs => simp [Int.add_left_comm]
    | trans _ _ a b => exact a.trans b
  simpa using same ((List.perm_cons_erase h).map w)

private theorem light (L : List Int) (w : Int → Int) (h : ∀ x, 0 ≤ w x) :
    0 ≤ (L.map w).sum := by
  induction L with
  | nil => simp
  | cons x L ih => simpa using Int.add_nonneg (h x) ih

private theorem line_bound (h : Legal n color ps) :
    76*(n : Int)*ps.length ≤ available n color := by
  let x (p : Cell) : Int := 2*(p.1 : Int)+1-n
  let y (p : Cell) : Int := 2*(p.2 : Int)+1-n
  let d (p : Cell) : Int := (p.1 : Int)+p.2+1-n
  let e (p : Cell) : Int := (p.1 : Int)-p.2
  suffices aux : ∀ a b s t, (∀ p ∈ ps, x p ∈ a ∧ y p ∈ b ∧ d p ∈ s ∧ e p ∈ t) →
      76*(n : Int)*ps.length ≤ total n a b s t by
    apply aux
    intro p hp
    have hp' := h.squares p hp
    simp only [axes, diagonals, List.mem_map, List.mem_range, List.mem_filter, beq_iff_eq]
    unfold x y d e
    exact ⟨⟨p.1, by omega⟩, ⟨p.2, by omega⟩,
      ⟨p.1+p.2, by omega⟩, ⟨p.1+n-1-p.2, by omega⟩⟩
  induction ps with
  | nil =>
    intro a b s t _
    have ha : ∀ z, 0 ≤ F n z := by intro z; unfold F hinge; omega
    have hd : ∀ z, 0 ≤ G n z := by intro z; unfold G hinge; omega
    have := light a _ ha
    have := light b _ ha
    have := light s _ hd
    have := light t _ hd
    simp only [List.length_nil, Int.natCast_zero, Int.mul_zero, total]
    omega
  | cons p ps ih =>
    intro a b s t mem
    obtain ⟨ha,hb,hs,ht⟩ := mem p (by simp)
    obtain ⟨safe,tail⟩ := List.pairwise_cons.mp h.safe
    have rest := ih ⟨fun q hq => h.squares q (List.mem_cons_of_mem p hq), tail⟩
      (a.erase (x p)) (b.erase (y p)) (s.erase (d p)) (t.erase (e p)) (by
        intro q hq
        have ord := safe q hq
        have hm := mem q (List.mem_cons_of_mem p hq)
        refine ⟨(List.mem_erase_of_ne ?_).mpr hm.1, (List.mem_erase_of_ne ?_).mpr hm.2.1,
          (List.mem_erase_of_ne ?_).mpr hm.2.2.1, (List.mem_erase_of_ne ?_).mpr hm.2.2.2⟩
        all_goals simp only [x, y, d, e]; omega)
    have hp := h.squares p (by simp)
    have use := point n (x p) (y p) (d p) (e p) (by omega) (by unfold x; omega)
      (by unfold y; omega) (by unfold d x y; omega) (by unfold e x y; omega)
    unfold total at rest ⊢
    rw [takeLine a _ ha, takeLine b _ hb, takeLine s _ hs, takeLine t _ ht,
        List.length_cons, Int.natCast_add, Int.mul_add]
    simp only [Int.cast_ofNat_Int, Int.mul_one]
    omega

/-- Direct sums over lines at the five small sides left by the general estimate. -/
private theorem small (h : Legal n color ps)
    (hs : n = 1 ∨ n = 2 ∨ n = 5 ∨ n = 10 ∨ n = 24)
    (hc : color = 0 ∨ color = 1) :
    ps.length ≤ 15*n / 19 ∨
      (n = 1 ∧ color = 0 ∧ ps.length ≤ 1) ∨ (n = 5 ∧ color = 1 ∧ ps.length ≤ 4) := by
  have l := line_bound h
  have ht : (available n color < 76*(n : Int)*((15*n/19 : Nat)+1)) ∨
      (n = 1 ∧ color = 0 ∧ available n color < 152) ∨
      (n = 5 ∧ color = 1 ∧ available n color < 1900) := by
    rcases hs with rfl|rfl|rfl|rfl|rfl <;> rcases hc with rfl|rfl <;> decide
  rcases hs with rfl|rfl|rfl|rfl|rfl <;> omega

theorem queen_floor_sharp (h : Legal n color ps) :
    ps.length ≤ 15*n / 19 ∨
      (n = 1 ∧ color = 0 ∧ ps.length ≤ 1) ∨ (n = 5 ∧ color = 1 ∧ ps.length ≤ 4) := by
  by_cases hs : n = 1 ∨ n = 2 ∨ n = 5 ∨ n = 10 ∨ n = 24
  · by_cases h0 : ps = []
    · simp [h0]
    obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil ps h0
    have := h.squares p hp
    exact small h hs (by omega)
  left
  by_cases big : 25 ≤ n
  · exact queen_floor big h
  have bound := queen_bound h
  by_cases hz : n = 0
  · cases ps with
    | nil => simp
    | cons p ps => have := h.squares p (by simp); omega
  have table : (List.range 25).all (fun t => decide
      (t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 5 ∨ t = 10 ∨ t = 24 ∨
       15*t*t + 28 < 19*t*(15*t/19 + 1))) = true := by decide
  have lo := of_decide_eq_true (List.all_eq_true.mp table n (List.mem_range.mpr (by omega)))
  have lt : 19*n*ps.length < 19*n*(15*n/19 + 1) := by omega
  exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left lt)

theorem queen_tight (h : Legal n color ps) :
    19*n*ps.length ≤ 15*n*n + 5 := by
  rcases queen_floor_sharp h with ok|⟨rfl,_,h₁⟩|⟨rfl,_,h₅⟩
  · have z := Nat.mul_le_mul_left n (show 19*ps.length ≤ 15*n by omega)
    rw [show n*(19*ps.length) = 19*n*ps.length by grind,
        show n*(15*n) = 15*n*n by grind] at z
    omega
  · omega
  · omega

theorem exceptions :
    Legal 1 0 [(0,0)] ∧ Legal 5 1 [(0,1),(1,4),(3,0),(4,3)] := by
  constructor <;> constructor <;> decide

set_option maxRecDepth 5000 in
/-- The next borderline case has 105 predicted queens. The direct line
weight sum is 28 short of what 105 queens require. -/
theorem refute_129 (h : Legal n 0 ps) (hn : 129 ≤ n) : ps.length < prediction n := by
  by_cases he : n = 133
  · subst n
    have t := line_bound h
    have c : available 133 0 = 1061312 := by decide
    have hp : prediction 133 = 105 := by decide
    omega
  exact refute_by_residue h (by omega)

#print axioms refute_129
#print axioms queen_floor_sharp
#print axioms queen_tight
#print axioms exceptions
end MonoQueens
