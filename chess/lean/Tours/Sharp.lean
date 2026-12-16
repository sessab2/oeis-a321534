import Counts

/-!
# The quadratic cutoff is sharp

For k moves the spans add to at most 3k. At side 2k−1 with k ≥ 2,
a shape exceeding that side in one direction has strictly smaller span
in the other. The polynomial counts it negatively, while the true count
is zero. A straight run of moves (1,2) supplies at least one such shape.
-/
namespace Walks

variable {ds : List Pt} {p : Path} {k n : Nat}

/-- How much one step can increase a one-dimensional span. -/
private theorem grow (f : Pt → Int) (ne : p ≠ []) (u : Pt) (e : Int)
    (he : f u = f (p.headD origin) + e) :
    span f (u :: p) ≤ span f p + e.natAbs := by
  have h := (surround f p).resolve_right ne
  simp only [span, hi, lo]
  omega

theorem total_span (budget : ∀ d ∈ ds, d.1.natAbs + d.2.natAbs ≤ 3)
    (hp : p ∈ shapes ds k) : width p + height p ≤ 3*k := by
  have walk := mem_shapes.mp hp
  clear hp
  induction walk with
  | single => decide
  | @step k p d h hd _ ih =>
    have ne : p ≠ [] := by intro e; have := h.last; rw [e] at this; contradiction
    have hx := grow Prod.fst ne (add (p.headD origin) d) d.1 rfl
    have hy := grow Prod.snd ne (add (p.headD origin) d) d.2 rfl
    have := budget d hd
    unfold width height at ih ⊢
    omega

private theorem straight (unit : (1,2) ∈ ds) (k : Nat) :
    ∃ p, Walk ds origin k p ∧ p.headD origin = ((k : Int), 2*(k : Int)) ∧
      ∀ q ∈ p, q.1 ≤ (k : Int) := by
  induction k with
  | zero => exact ⟨[origin], .single, by decide, by simp [origin]⟩
  | succ k ih =>
    obtain ⟨p,hp,head,small⟩ := ih
    have next : add (p.headD origin) (1,2) = (((k+1 : Nat) : Int),2*((k+1 : Nat) : Int)) := by
      rw [head]
      simp only [add,Prod.mk.injEq]
      omega
    have fresh : add (p.headD origin) (1,2) ∉ p := by
      intro bad
      have := small _ bad
      rw [next] at this
      omega
    refine ⟨_,Walk.step hp unit fresh,next,?_⟩
    intro q hm
    rcases List.mem_cons.mp hm with rfl|hm
    · rw [next]; omega
    · have := small _ hm; omega

theorem tall_box (unit : (1,2) ∈ ds) (k : Nat) :
    ∃ d ∈ boxes ds k, 2*k ≤ d.2 := by
  obtain ⟨p,hp,head,_⟩ := straight unit k
  have ne : p ≠ [] := by intro e; have := hp.last; rw [e] at this; contradiction
  have h := (surround Prod.snd p).resolve_right ne
  rw [head] at h
  refine ⟨(width p,height p),List.mem_map.mpr ⟨p,mem_shapes.mpr hp,rfl⟩,?_⟩
  change 2*k ≤ height p
  unfold height span
  omega


/-- The polynomial obtained by expanding each translated shape's product
over the integers, without clipping either difference at zero. -/
def extrapolate (xs : List (Nat × Nat)) (n : Nat) : Int :=
  (xs.length : Int) * n * n - (Knight.linear xs : Int) * n + Knight.constant xs

private theorem extrapolate_cons (w h : Nat) (xs : List (Nat × Nat)) (n : Nat) :
    extrapolate ((w,h)::xs) n = ((n : Int)-w) * ((n : Int)-h) + extrapolate xs n := by
  simp only [extrapolate,Knight.linear,Knight.constant,List.length_cons,
    List.map_cons,List.sum_cons,Int.natCast_add,Int.natCast_mul]
  grind

private theorem single_box (w h n : Nat) (bound : w+h ≤ 2*n) :
    ((n : Int)-w) * ((n : Int)-h) ≤ (((n-w)*(n-h) : Nat) : Int) ∧
    (n < h → ((n : Int)-w) * ((n : Int)-h) < (((n-w)*(n-h) : Nat) : Int)) := by
  by_cases tall : n < h
  · have := Int.mul_neg_of_pos_of_neg (show (0 : Int) < (n : Int)-w by omega)
      (show (n : Int)-h < 0 by omega)
    omega
  by_cases wide : n < w
  · have := Int.mul_nonpos_of_nonpos_of_nonneg (show (n : Int)-w ≤ 0 by omega)
      (show (0 : Int) ≤ (n : Int)-h by omega)
    omega
  rw [Int.natCast_mul,Int.ofNat_sub (Nat.le_of_not_lt wide),Int.ofNat_sub (Nat.le_of_not_lt tall)]
  exact ⟨Int.le_refl _,fun t => (tall t).elim⟩

private theorem clipping (xs : List (Nat × Nat)) (bound : ∀ d ∈ xs, d.1+d.2 ≤ 2*n) :
    extrapolate xs n ≤ (Knight.placements xs n : Int) ∧
    ((∃ d ∈ xs, n < d.2) → extrapolate xs n < (Knight.placements xs n : Int)) := by
  induction xs with
  | nil => simp [extrapolate,Knight.linear,Knight.constant,Knight.placements]
  | cons d xs ih =>
    obtain ⟨w,h⟩ := d
    rw [List.forall_mem_cons] at bound
    obtain ⟨a,b⟩ := single_box w h n bound.1
    obtain ⟨c,e⟩ := ih bound.2
    have calcCount : Knight.placements ((w,h)::xs) n =
        (n-w)*(n-h) + Knight.placements xs n := by simp [Knight.placements]
    rw [extrapolate_cons,calcCount,Int.natCast_add]
    refine ⟨by omega,?_⟩
    rintro ⟨d,hd,t⟩
    rcases List.mem_cons.mp hd with rfl|hd
    · have := b t; omega
    · have := e ⟨d,hd,t⟩; omega


/-- These conditions include both the left-handed knight and the combined
leaper with king and knight moves. -/
def Fits (ds : List Pt) : Prop :=
  (1,2) ∈ ds ∧
  (∀ d ∈ ds, -2 ≤ d.1 ∧ d.1 ≤ 2 ∧ -2 ≤ d.2 ∧ d.2 ≤ 2) ∧
  (∀ d ∈ ds, d.1.natAbs + d.2.natAbs ≤ 3)

def Sharp (ds : List Pt) (k : Nat) : Prop :=
  (∀ n, 2*k ≤ n → (count ds k n : Int) = extrapolate (boxes ds k) n) ∧
  extrapolate (boxes ds k) (2*k-1) < (count ds k (2*k-1) : Int)

/-- Every order starting at 2k obeys the quadratic. The preceding order
has strictly more walks than predicted by that very same quadratic. -/
theorem sharp_cutoff (fits : Fits ds) (hk : 2 ≤ k) : Sharp ds k := by
  obtain ⟨unit,steps,budget⟩ := fits
  constructor
  · intro n hn
    have bd : Knight.bounded (boxes ds k) (2*k) = true := by
      simp only [Knight.bounded,List.all_eq_true,decide_eq_true_eq]
      intro d hd
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hd
      exact extent_bound steps hp
    rw [count_eq]
    exact Knight.polynomial bd hn
  · have bd : ∀ d ∈ boxes ds k, d.1+d.2 ≤ 2*(2*k-1) := by
      intro d hd
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hd
      have := total_span budget hp
      change width p + height p ≤ 2*(2*k-1)
      omega
    obtain ⟨d,hd,tall⟩ := tall_box unit k
    rw [count_eq]
    exact (clipping _ bd).2 ⟨d,hd,by omega⟩

theorem sharp_left (hk : 2 ≤ k) : Sharp leftDirs k :=
  sharp_cutoff (by unfold Fits; decide +kernel) hk

theorem sharp_all (hk : 2 ≤ k) : Sharp allDirs k :=
  sharp_cutoff (by unfold Fits; decide +kernel) hk

private theorem vanish (xs : List (Nat × Nat)) (n : Nat) (h : 3 ≤ n) :
    extrapolate xs n - 3*extrapolate xs (n-1) + 3*extrapolate xs (n-2) -
    extrapolate xs (n-3) = 0 := by
  unfold extrapolate
  rw [Int.ofNat_sub (show 1 ≤ n by omega),Int.ofNat_sub (show 2 ≤ n by omega),
    Int.ofNat_sub h]
  grind

/-- The coefficient at the last possible degree is negative. All higher
coefficients vanish, so the numerator has degree exactly 2k+2. -/
theorem sharp_degree (cut : Sharp ds k) (hk : 2 ≤ k) :
    Knight.third (count ds k) (2*k+2) < 0 ∧
    ∀ n, 2*k+2 < n → Knight.third (count ds k) n = 0 := by
  obtain ⟨tail,strict⟩ := cut
  constructor
  · have h := vanish (boxes ds k) (2*k+2) (by omega)
    rw [Knight.third, if_pos (show 1 ≤ 2*k+2 by omega),
      if_pos (show 2 ≤ 2*k+2 by omega), if_pos (show 3 ≤ 2*k+2 by omega),
      tail _ (by omega), tail (2*k+2-1) (by omega), tail (2*k+2-2) (by omega)]
    rw [show 2*k+2-3 = 2*k-1 by omega] at h ⊢
    omega
  · intro n hn
    unfold extrapolate at tail
    exact Knight.third_of_quadratic tail hn

theorem numerator_degree {num : List Int} (cut : Sharp ds k) (hk : 2 ≤ k)
    (gf : Knight.GF (count ds k) num) :
    num[2*k+2]?.getD 0 < 0 ∧ ∀ n, 2*k+2 < n → num[n]?.getD 0 = 0 := by
  obtain ⟨neg,zero⟩ := sharp_degree cut hk
  rw [← gf]
  exact ⟨neg, fun n hn => (gf n).symm.trans (zero n hn)⟩

/-- No other integer quadratic can start earlier either. -/
theorem exact_start (cut : Sharp ds k) (hk : 2 ≤ k) (B : Nat) :
    (∃ x y z : Int, ∀ n, B ≤ n → (count ds k n : Int) = x*n*n - y*n + z)
      ↔ 2*k ≤ B := by
  constructor
  · rintro ⟨x,y,z,poly⟩
    by_cases early : B < 2*k
    · have zero := Knight.third_of_quadratic poly (n := 2*k+2) (by omega)
      have neg := (sharp_degree cut hk).1
      omega
    omega
  · intro h
    refine ⟨(boxes ds k).length,Knight.linear (boxes ds k),Knight.constant (boxes ds k),?_⟩
    exact fun n hn => cut.1 n (Nat.le_trans h hn)

#print axioms exact_start
#print axioms sharp_left
#print axioms sharp_all
#print axioms sharp_degree
#print axioms numerator_degree
end Walks
