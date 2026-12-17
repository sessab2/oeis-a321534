import Weights
import Telescope

/-!
# How many nonattacking queens fit on squares of a single color?

The line weights from Weights.lean charge each queen at least 76n. Summing
over lines with spacing two gives an upper bound valid for either color.
All calculations use integers. The factor 56 clears the denominators in
the integral of a linear function on a cell of width two.
-/
namespace MonoQueens

private def sq (t : Int) := max 0 t ^ 2
private def bump (t : Int) : Int := if 0 < t then 196 else 0

private theorem sq_mono {s t : Int} (h : s ≤ t) : sq s ≤ sq t := by
  have hh : max 0 s ≤ max 0 t := by omega
  simp only [sq, Int.pow_succ, Int.pow_zero, Int.one_mul]
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_right hh (by omega))
    (Int.mul_le_mul_of_nonneg_left hh (by omega))

private theorem square_gain {a b s t : Int} (hab : a ≤ b) (hst : s ≤ t) :
    sq (b-t) - sq (a-t) ≤ sq (b-s) - sq (a-s) := by
  have h₁ : 0 ≤ max 0 (b-t) - max 0 (a-t) := by omega
  have h₂ : max 0 (b-t) - max 0 (a-t) ≤ max 0 (b-s) - max 0 (a-s) := by omega
  have h₃ : max 0 (b-t) + max 0 (a-t) ≤ max 0 (b-s) + max 0 (a-s) := by omega
  have hh := Int.le_trans (Int.mul_le_mul_of_nonneg_left h₃ h₁)
    (Int.mul_le_mul_of_nonneg_right h₂ (by omega))
  unfold sq
  grind

private theorem midpoint (t : Int) :
    56 * max 0 t ≤ sq (t+14) - sq (t-14) ∧
    sq (t+14) - sq (t-14) ≤ 56 * max 0 t + bump (t+14) - bump (t-14) := by
  obtain ⟨lo,hi⟩ := hinge_estimate t
  unfold bump sq
  split <;> split <;> split at hi <;> omega

/-- A symmetric hinge on the two ends of a line. -/
private def ramp (a x : Int) := max 0 (14*mag x - a)
private def rampP (a x : Int) := sq (14*x-a) - sq (-14*x-a)
private def extra (a x : Int) := bump (14*x-a) - bump (-14*x-a)

private theorem ramp_cost (a x : Int) (ha : 0 ≤ a) :
    56*ramp a x ≤ rampP a (x+1) - rampP a (x-1) ∧
    rampP a (x+1) - rampP a (x-1) ≤ 56*ramp a x + extra a (x+1) - extra a (x-1) := by
  have plus := midpoint (14*x-a)
  have minus := midpoint (-14*x-a)
  have hr : ramp a x = max 0 (14*x-a) + max 0 (-14*x-a) := by
    unfold ramp mag
    omega
  unfold rampP extra
  rw [hr, show 14*(x+1)-a = 14*x-a+14 by omega, show 14*(x-1)-a = 14*x-a-14 by omega,
      show -14*(x+1)-a = -14*x-a-14 by omega, show -14*(x-1)-a = -14*x-a+14 by omega]
  omega

private theorem ramp_mono {x y : Int} (a : Int) (hxy : x ≤ y) :
    rampP a x ≤ rampP a y := by
  have pos := sq_mono (s := 14*x-a) (t := 14*y-a) (by omega)
  have neg := sq_mono (s := -14*y-a) (t := -14*x-a) (by omega)
  unfold rampP
  omega

private theorem axis_sum (xs : List Int) (n a : Int) (ha : 0 ≤ a) (hab : a ≤ 14*n)
    (h : xs.Pairwise separated) (hs : ∀ x ∈ xs, -n < x ∧ x < n) :
    56*(xs.map (ramp a)).sum ≤ 2*(14*n-a)^2 := by
  let c := (14*n-a)^2
  have hc : 0 ≤ c := by simp only [c, Int.pow_succ, Int.pow_zero, Int.one_mul]; exact Int.mul_nonneg (by omega) (by omega)
  have lo : rampP a (-n) = -c := by
    unfold rampP sq c
    rw [Int.max_eq_left (by omega), Int.max_eq_right (by omega)]
    grind
  have hi : rampP a n = c := by
    unfold rampP sq c
    rw [Int.max_eq_right (by omega), Int.max_eq_left (by omega)]
    grind
  apply telescope xs (fun x => c + rampP a x) _ _ h (by omega)
  · intro x hx
    have bounds := hs x hx
    have l := ramp_mono (x := -n) (y := x-1) a (by omega)
    have u := ramp_mono (x := x+1) (y := n) a (by omega)
    omega
  · intro x _
    have := (ramp_cost a x ha).1
    omega
  · intro x _ y _ hxy
    have := ramp_mono (x := x+1) (y := y-1) a (by omega)
    omega

/-- A flat center with two sloping sides, supported where 14|x| ≤ b. -/
private def cap (a b x : Int) := (b-a) - ramp a x + ramp b x
private def capP (a b x : Int) :=
  28*(b-a)*x + rampP b x - rampP a x + extra a x

private theorem cap_cost (a b x : Int) (ha : 0 ≤ a) (hab : a ≤ b) :
    56*cap a b x ≤ capP a b (x+1) - capP a b (x-1) := by
  have pos := (ramp_cost b x (by omega)).1
  have neg := (ramp_cost a x ha).2
  unfold cap capP
  rw [Int.mul_add _ x, Int.mul_sub _ x, Int.mul_one]
  omega

private theorem reflectP (a b x : Int) : capP a b (-x) = -capP a b x := by
  unfold capP rampP extra
  rw [show 14 * (-x) = -14*x by omega, show -14 * (-x) = 14*x by omega]
  grind

private theorem flipSq (t : Int) : sq t + sq (-t) = t^2 := by
  unfold sq
  by_cases h : 0 ≤ t
  · rw [Int.max_eq_right h, Int.max_eq_left (by omega)]
    grind
  · rw [Int.max_eq_left (by omega), Int.max_eq_right (by omega)]
    grind

private theorem halfCap (a b x : Int) (ha : 0 ≤ a) (hab : a ≤ b) (hx : 0 ≤ x) :
    capP a b x = b^2 - a^2 - (sq (b-14*x) - sq (a-14*x)) + bump (14*x-a) := by
  have h₁ := flipSq (14*x-a)
  have h₂ := flipSq (14*x-b)
  have h₃ : ∀ k, 0 ≤ k → sq (-14*x-k) = 0 := by
    intro k hk
    unfold sq
    rw [Int.max_eq_left (by omega)]
    decide
  have h₄ : bump (-14*x-a) = 0 := by unfold bump; split <;> omega
  unfold capP rampP extra
  rw [h₃ a ha,h₃ b (by omega),h₄, show b-14*x = -(14*x-b) by omega,
      show a-14*x = -(14*x-a) by omega]
  grind

private theorem right_mono {x y a b : Int} (ha : 0 ≤ a) (hab : a ≤ b)
    (hx : 0 ≤ x) (hxy : x ≤ y) : capP a b x ≤ capP a b y := by
  have h := square_gain (s := 14*x) (t := 14*y) hab (by omega)
  have h' : bump (14*x-a) ≤ bump (14*y-a) := by unfold bump; split <;> split <;> omega
  rw [halfCap _ _ _ ha hab hx, halfCap _ _ _ ha hab (by omega)]
  omega

private theorem cap_mono {x y a b : Int} (ha : 0 ≤ a) (hab : a ≤ b)
    (hxy : x ≤ y) : capP a b x ≤ capP a b y := by
  by_cases hx : 0 ≤ x
  · exact right_mono ha hab hx hxy
  by_cases hy : y ≤ 0
  · have h := right_mono (x := -y) (y := -x) ha hab (by omega) (by omega)
    rw [reflectP, reflectP] at h
    omega
  have h₁ := right_mono (x := 0) (y := -x) ha hab (by omega) (by omega)
  have h₂ := right_mono (x := 0) (y := y) ha hab (by omega) (by omega)
  have hz := reflectP a b 0
  rw [reflectP] at h₁
  simp only [Int.neg_zero] at hz
  omega

private theorem cap_sum (xs : List Int) (a b : Int) (ha : 0 ≤ a) (hab : a ≤ b)
    (h : xs.Pairwise separated) :
    56*(xs.map (cap a b)).sum ≤ 2*(b^2-a^2+196) := by
  let c := b^2-a^2+196
  have hc : 0 ≤ c := by
    have := sq_mono hab
    unfold sq at this
    rw [Int.max_eq_right ha, Int.max_eq_right (by omega)] at this
    omega
  have ub : ∀ x, capP a b x ≤ c := by
    intro x
    by_cases hx : 0 ≤ x
    · rw [halfCap _ _ _ ha hab hx]
      have h₁ := sq_mono (s := a-14*x) (t := b-14*x) (by omega)
      have h₂ : bump (14*x-a) ≤ 196 := by unfold bump; split <;> omega
      omega
    · have := cap_mono (x := x) (y := -x) ha hab (by omega)
      rw [reflectP] at this
      omega
  apply telescope xs (fun x => c + capP a b x) _ _ h (by omega)
  · intro x _
    have l := ub (-(x-1))
    rw [reflectP] at l
    have u := ub (x+1)
    omega
  · intro x _
    have := cap_cost a b x ha hab
    omega
  · intro x _ y _ hxy
    have := cap_mono (x := x+1) (y := y-1) ha hab (by omega)
    omega

/-- All vertical lines together, or all horizontal ones. -/
theorem F_sum (xs : List Int) (n : Int) (hn : 0 ≤ n) (h : xs.Pairwise separated)
    (hs : ∀ x ∈ xs, -n < x ∧ x < n) : 56*(xs.map (F n)).sum ≤ 440*n*n := by
  have H : (xs.map (F n)).sum =
      (xs.map (ramp (4*n))).sum + (xs.map (ramp (6*n))).sum +
      (xs.map (ramp (8*n))).sum + (xs.map (ramp (10*n))).sum +
      (xs.map (ramp (12*n))).sum := by
    clear h hs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      unfold F hinge ramp
      omega
  have cost := axis_sum xs n
  have p := cost (4*n) (by omega) (by omega) h hs
  have q := cost (6*n) (by omega) (by omega) h hs
  have r := cost (8*n) (by omega) (by omega) h hs
  have s := cost (10*n) (by omega) (by omega) h hs
  have t := cost (12*n) (by omega) (by omega) h hs
  have total : 2*((14*n-4*n)^2+(14*n-6*n)^2+(14*n-8*n)^2+
      (14*n-10*n)^2+(14*n-12*n)^2) = 440*n*n := by grind
  omega

/-- Each of the two diagonal directions. -/
theorem G_sum (xs : List Int) (n : Int) (hn : 0 ≤ n) (h : xs.Pairwise separated) :
    56*(xs.map (G n)).sum ≤ 1240*n*n + 3136 := by
  have H : (xs.map (G n)).sum = 2*((xs.map (cap n (11*n))).sum +
      (xs.map (cap (3*n) (11*n))).sum + (xs.map (cap (8*n) (11*n))).sum +
      (xs.map (cap (10*n) (11*n))).sum) := by
    clear h
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      unfold G hinge cap ramp
      simp only [Int.one_mul]
      omega
  have p := cap_sum xs n (11*n) hn (by omega) h
  have q := cap_sum xs (3*n) (11*n) (by omega) (by omega) h
  have r := cap_sum xs (8*n) (11*n) (by omega) (by omega) h
  have s := cap_sum xs (10*n) (11*n) (by omega) (by omega) h
  have total : 4*(4*(11*n)^2-n^2-(3*n)^2-(8*n)^2-(10*n)^2) = 1240*n*n := by grind
  omega

/-- A monochromatic placement gives four lists of separated line labels. -/
theorem weight_bound {α : Type} (n : Int) (ps : List α) (x y d e : α → Int) (hn : 0 ≤ n)
    (hx : ∀ p ∈ ps, -n < x p ∧ x p < n) (hy : ∀ p ∈ ps, -n < y p ∧ y p < n)
    (hd : ∀ p ∈ ps, 2*d p = x p + y p) (he : ∀ p ∈ ps, 2*e p = x p - y p)
    (sx : (ps.map x).Pairwise separated) (sy : (ps.map y).Pairwise separated)
    (sd : (ps.map d).Pairwise separated) (se : (ps.map e).Pairwise separated) :
    19*n*ps.length ≤ 15*n*n + 28 := by
  have axes (f : α → Int) (hf : ∀ p ∈ ps, -n < f p ∧ f p < n)
      (s : (ps.map f).Pairwise separated) :
      56*((ps.map f).map (F n)).sum ≤ 440*n*n := by
    apply F_sum _ _ hn s
    intro z hz
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hz
    exact hf p hp
  have lower : 76*n*ps.length ≤
      ((ps.map x).map (F n)).sum + ((ps.map y).map (F n)).sum +
      ((ps.map d).map (G n)).sum + ((ps.map e).map (G n)).sum := by
    clear sx sy sd se axes
    induction ps with
    | nil => simp
    | cons p ps ih =>
      simp only [List.forall_mem_cons] at hx hy hd he
      have h := point n (x p) (y p) (d p) (e p) hn hx.1 hy.1 hd.1 he.1
      have r := ih hx.2 hy.2 hd.2 he.2
      simp only [List.length_cons, Int.natCast_add, Int.cast_ofNat_Int,
        List.map_cons, List.sum_cons]
      rw [Int.mul_add, Int.mul_one]
      omega
  have fx := axes x hx sx
  have fy := axes y hy sy
  have gd := G_sum _ _ hn sd
  have ge := G_sum _ _ hn se
  rw [Int.mul_assoc] at lower fx fy gd ge
  simp only [Int.mul_assoc]
  omega

#print axioms weight_bound
end MonoQueens
