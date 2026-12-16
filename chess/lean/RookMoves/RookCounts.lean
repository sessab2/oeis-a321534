import RooksComplete

/-!
# Counting the rooks in each optimal placement

The number is determined by the four octal digits of its corner code.
-/
namespace RookMoves

def bulky (t : Fin 8) := if t = 0 ∨ t = 2 then 1 else 0
def extra (w : Choices) := bulky (w false false) + bulky (w false true) +
  bulky (w true false) + bulky (w true true)

def count {n : Nat} (b : Board n) := total n (fun i => total n (fun j => bit (expand b i j)))

private def band (N : Nat) (u : Bool) (f : Nat → Nat) :=
  f (coord N u 0) + f (coord N u 1) + f (coord N u 2)

private def strip (N : Nat) (f : Nat → Nat) := total (N-4) (fun i => f (i+3))

private theorem split_total {N : Nat} (h : 6 ≤ N) (f : Nat → Nat) :
    total (N+2) f = band N false f + band N true f + strip N f := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m+4 := ⟨N-4, by omega⟩
  unfold strip band coord
  simp only [Bool.false_eq_true, if_false, if_true, Nat.sub_zero,
    show m+4-4=m by omega, show m+4+1-1=m+4 by omega, show m+4+1-2=m+3 by omega]
  rw [total_head, total_head, total_head]
  simp only [total]
  change f 0 + (f 1 + (f 2 +
    (total m (fun i => f (i+3)) + f (m+3) + f (m+4) + f (m+4+1)))) = _
  omega

private theorem sum_band_add (N : Nat) (u : Bool) (f g : Nat → Nat) :
    band N u (fun x => f x + g x) = band N u f + band N u g := by
  unfold band
  simp only
  omega

private theorem patch_size (t : Fin 8) :
    let p := pattern t
    bit p.a + bit p.b + bit p.c + (bit p.d + bit p.e + bit p.f) +
    (bit p.g + bit p.h + bit p.i) = 3 + bulky t := by
  revert t
  decide +kernel

private theorem block_count (N : Nat) (hn : 6 ≤ N) (w : Choices) (u v : Bool) :
    band N u (fun i => band N v (fun j => bit (build N w i j))) =
      3 + bulky (w u v) := by
  have t := patch_size (w u v)
  rw [← build_corner hn w u v] at t
  exact t

private theorem central_cells (N : Nat) (hn : 6 ≤ N) (w : Choices) :
    clearRows N (build N w) ∧ clearRows N (tr (build N w)) := by
  have p := (corners_exact N hn _).mp (build_optimal N hn w)
  exact ⟨p.1,p.2.1⟩

private theorem strip_line (N : Nat) (hn : 6 ≤ N) (w : Choices) (i : Nat) (hi : i ≤ N+1) :
    strip N (fun j => bit (build N w i j)) = (N-4)*bit (decide (i=0 ∨ i=N+1)) := by
  unfold strip
  rw [← total_const]
  apply total_congr
  intro j hj
  have e : build N w i (j+3) = decide (i=0 ∨ i=N+1) :=
    (central_cells N hn w).2 (j+3) (by omega) (by omega) i hi
  simp only [e]

private theorem strip_band (N : Nat) (hn : 6 ≤ N) (w : Choices) (u : Bool) :
    band N u (fun i => strip N (fun j => bit (build N w i j))) = N-4 := by
  unfold band
  simp only
  rw [strip_line N hn w _ (outer_coord hn u (i := 0) (by omega)).2.2.2,
      strip_line N hn w _ (outer_coord hn u (i := 1) (by omega)).2.2.2,
      strip_line N hn w _ (outer_coord hn u (i := 2) (by omega)).2.2.2]
  have e : coord N u 0 = 0 ∨ coord N u 0 = N+1 := by cases u <;> simp [coord]
  have f : ¬ (coord N u 1 = 0 ∨ coord N u 1 = N+1) := by cases u <;> simp [coord] <;> omega
  have g : ¬ (coord N u 2 = 0 ∨ coord N u 2 = N+1) := by cases u <;> simp [coord] <;> omega
  rw [decide_eq_true e, decide_eq_false f, decide_eq_false g]
  simp [bit]


private theorem edge_count (N : Nat) :
    total (N+2) (fun j => bit (decide (j=0 ∨ j=N+1))) = 2 := by
  rw [total, total_head]
  have e : total N (fun j => bit (decide (j+1=0 ∨ j+1=N+1))) =
      total N (fun _ => 0) := by
    apply total_congr
    intro j hj
    have h : ¬(j+1=0 ∨ j+1=N+1) := by omega
    rw [decide_eq_false h]
    rfl
  simp only [e, total_const, Nat.mul_zero, Nat.add_zero]
  simp [bit]

private theorem strip_count (N : Nat) (hn : 6 ≤ N) (w : Choices) :
    strip N (fun i => total (N+2) (fun j => bit (build N w i j))) = (N-4)*2 := by
  unfold strip
  rw [← total_const]
  apply total_congr
  intro i hi
  simp only
  conv => rhs; rw [← edge_count N]
  apply total_congr
  intro j hj
  rw [(central_cells N hn w).1 (i+3) (by omega) (by omega) j (by omega)]

private theorem band_count (N : Nat) (hn : 6 ≤ N) (w : Choices) (u : Bool) :
    band N u (fun i => total (N+2) (fun j => bit (build N w i j))) =
      (3+bulky (w u false)) + (3+bulky (w u true)) + (N-4) := by
  simp only [split_total hn, sum_band_add, block_count N hn w, strip_band N hn w]

theorem build_count (N : Nat) (hn : 6 ≤ N) (w : Choices) :
    total (N+2) (fun i => total (N+2) (fun j => bit (build N w i j))) =
    4*N-4 + extra w := by
  rw [split_total hn, band_count N hn w false, band_count N hn w true, strip_count N hn w]
  unfold extra
  omega

theorem arrangement_count (n : Nat) (hn : 8 ≤ n) (z : Fin 4096) :
    count (arrangement n z) = 4*n-12 + extra (decode z) := by
  have P := build_count (n-2) (by omega) (decode z)
  rw [show n-2+2 = n by omega, show 4*(n-2)-4 = 4*n-12 by omega] at P
  rw [← P, count]
  apply total_congr
  intro i hi
  apply total_congr
  intro j hj
  simp [expand, hi, hj, arrangement]

#print axioms arrangement_count
end RookMoves
