import RunnerOne

/-!
# Checking fixed-queen certificates

A certificate assigns a credit to each oriented line. All access to that
credit below uses coordinates on the original board. We check constancy
along each line and both end bounds, then check a local inequality for
each allowed state of every square. The designated square (x,y) is known
to contain a queen. In 36ths of a move its deficit need only exceed
36 times one less than the claimed gap, since the score is integral.
-/

namespace Border.Certified

abbrev Cert := Nat → Nat → Nat → Int

def line (N : Nat) (c : Cert) (t : Nat) : Grid := fun i j =>
  match t with
  | 0 => c 0 i j
  | 1 => c 1 (N-i) j
  | 2 => c 2 i (N-j)
  | 3 => c 3 (N-i) (N-j)
  | 4 => c 4 i j
  | 5 => c 5 (N-i) j
  | 6 => c 6 j i
  | _ => c 7 j (N-i)

def lineTest (N : Nat) (c : Cert) (t i j : Nat) : Bool :=
  let d := decide (t < 4)
  let K := line N c t
  decide (0 ≤ K i j ∧ K i j ≤ 36 * ((dist d i j + dist d (N-i) (N-j) - 1 : Nat) : Int) ∧
    (0 < dist d i j → K (i-1) (j-d.toNat) = K i j))

def budget (N : Nat) (c : Cert) (i j : Nat) (o : Bool) : Int :=
  cap (c 0 i j) (min i j) o +
  cap (c 1 i j) (min (N-i) j) o +
  cap (c 2 i j) (min i (N-j)) o +
  cap (c 3 i j) (min (N-i) (N-j)) o +
  (cap (c 4 i j) i o + cap (c 5 i j) (N-i) o +
   cap (c 6 i j) j o + cap (c 7 i j) (N-j) o)

def penalty (N : Nat) : Int := 36 * (((min (N-4) 5 : Nat) : Int) - 1) + 1

def point (x y i j : Nat) : Int := if x = i then (if y = j then 1 else 0) else 0

def bound (N x y i j : Nat) : Int := 36 * target true N i j - penalty N * point x y i j

def checks (N x y : Nat) (c : Cert) : Bool :=
  (List.range (N+1)).all fun i =>
    (List.range (N+1)).all fun j =>
      (List.range 8).all (fun t => lineTest N c t i j) &&
      decide (budget N c i j true ≤ bound N x y i j ∧
       (¬(i = x ∧ j = y) → budget N c i j false ≤ bound N x y i j))


theorem check_at {N x y : Nat} {c : Cert} (h : checks N x y c = true)
    (i j : Nat) (hi : i ≤ N) (hj : j ≤ N) :
    ((List.range 8).all (fun t => lineTest N c t i j) = true) ∧
    budget N c i j true ≤ bound N x y i j ∧
    (¬(i = x ∧ j = y) → budget N c i j false ≤ bound N x y i j) := by
  have s := List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_range.mpr (by omega))) j
    (List.mem_range.mpr (by omega))
  simpa only [Bool.and_eq_true, decide_eq_true_eq] using s

theorem line_valid {N x y : Nat} {c : Cert} (h : checks N x y c = true)
    (t : Nat) (ht : t < 8) : Valid N (decide (t < 4)) (line N c t) := by
  have hv (i j : Nat) (hi : i ≤ N) (hj : j ≤ N) :=
    of_decide_eq_true (List.all_eq_true.mp (check_at h i j hi hj).1 t (List.mem_range.mpr ht))
  exact ⟨fun i j hi hj => (hv i j hi hj).1,
         fun i j hi hj => (hv i j hi hj).2.1,
         fun i j hi hj => (hv i j hi hj).2.2⟩


def accounting (N : Nat) (c : Cert) (b : Board) (i j : Nat) : Int :=
  adjusted true (line N c 0) b i j +
  adjusted true (line N c 1) (flipX N b) (N-i) j +
  adjusted true (line N c 2) (flipY N b) i (N-j) +
  adjusted true (line N c 3) (flipY N (flipX N b)) (N-i) (N-j) +
  (adjusted false (line N c 4) b i j +
   adjusted false (line N c 5) (flipX N b) (N-i) j +
   adjusted false (line N c 6) (swap b) j i +
   adjusted false (line N c 7) (flipX N (swap b)) (N-j) i)

theorem grid_accounting {N : Nat} {x y : Nat} {c : Cert} (h : checks N x y c = true) (b : Board) :
    grid N (accounting N c b) = 36 * score true N b := by
  have flip1 (f : Grid) : grid N (fun i j => f (N-i) j) = grid N f := by
    exact reverseRow f N
  have flip2 (f : Grid) : grid N (fun i j => f i (N-j)) = grid N f := by
    simp only [grid, total_reverse]
  have flip3 (f : Grid) : grid N (fun i j => f (N-i) (N-j)) = grid N f := by
    simp only [grid, total_reverse, reverseRow]
  have swap1 (f : Grid) : grid N (fun i j => f j i) = grid N f := by
    exact (total_swap f _ _).symm
  have swap2 (f : Grid) : grid N (fun i j => f (N-j) i) = grid N f :=
    (swap1 (fun i j => f (N-i) j)).trans (flip1 f)
  unfold accounting score
  simp only [grid_add, if_true, grid_four, grid_cross]
  rw [flip1 (adjusted true (line N c 1) _), flip2 (adjusted true (line N c 2) _),
    flip3 (adjusted true (line N c 3) _), flip1 (adjusted false (line N c 5) _),
    swap1 (adjusted false (line N c 6) (swap b)), swap2 (adjusted false (line N c 7) _)]
  rw [adjusted_grid (d:=true) (line_valid h 0 (by decide)),
      adjusted_grid (d:=true) (line_valid h 1 (by decide)),
      adjusted_grid (d:=true) (line_valid h 2 (by decide)),
      adjusted_grid (d:=true) (line_valid h 3 (by decide)),
      adjusted_grid (d:=false) (line_valid h 4 (by decide)),
      adjusted_grid (d:=false) (line_valid h 5 (by decide)),
      adjusted_grid (d:=false) (line_valid h 6 (by decide)),
      adjusted_grid (d:=false) (line_valid h 7 (by decide))]
  omega


theorem accounting_le {N : Nat} {x y : Nat} {c : Cert} (h : checks N x y c = true) (b : Board)
    (i j : Nat) (hi : i ≤ N) (hj : j ≤ N) :
    accounting N c b i j ≤ budget N c i j (b i j) := by
  have hu : N-i ≤ N := by omega
  have hv : N-j ≤ N := by omega
  have d1 := adjusted_le (line_valid h 0 (by decide)) b i j hi hj
  have d2 := adjusted_le (line_valid h 1 (by decide)) (flipX N b) (N-i) j hu hj
  have d3 := adjusted_le (line_valid h 2 (by decide)) (flipY N b) i (N-j) hi hv
  have d4 := adjusted_le (line_valid h 3 (by decide)) (flipY N (flipX N b)) (N-i) (N-j) hu hv
  have eqX : flipX N b (N-i) j = b i j := by simp [flipX, Nat.sub_sub_self hi]
  have eqY : flipY N b i (N-j) = b i j := by simp [flipY, Nat.sub_sub_self hj]
  have eqZ : flipY N (flipX N b) (N-i) (N-j) = b i j := by
    simp [flipX, flipY, Nat.sub_sub_self hi, Nat.sub_sub_self hj]
  rw [eqX] at d2
  rw [eqY] at d3
  rw [eqZ] at d4
  have a1 := adjusted_le (line_valid h 4 (by decide)) b i j hi hj
  have a2 := adjusted_le (line_valid h 5 (by decide)) (flipX N b) (N-i) j hu hj
  have a3 := adjusted_le (line_valid h 6 (by decide)) (swap b) j i hj hi
  have a4 := adjusted_le (line_valid h 7 (by decide)) (flipX N (swap b)) (N-j) i hv hi
  rw [eqX] at a2
  rw [show flipX N (swap b) (N-j) i = b i j by simp [flipX, swap, Nat.sub_sub_self hj]] at a4
  rw [show swap b j i = b i j by rfl] at a3
  simp [line, dist, Nat.sub_sub_self hi, Nat.sub_sub_self hj] at d1 d2 d3 d4 a1 a2 a3 a4
  unfold accounting budget
  omega

theorem point_total {N : Nat} (x y : Nat) (hx : x ≤ N) (hy : y ≤ N) :
    grid N (point x y) = 1 := by
  have hs (i : Nat) : total (point x y i) (N+1) = if x = i then 1 else 0 := by
    unfold point
    by_cases hi : x = i
    · simp [hi, total_one, show y < N+1 by omega]
    simp [hi, total_const]
  simp [grid, hs, total_one, show x < N+1 by omega]

/-- A certificate for one interior square works for every board with a
queen on that square, regardless of the other queens. -/
theorem score_bound {N x y : Nat} {c : Cert} (h : checks N x y c = true)
    (hN : 6 ≤ N) (hx : x ≤ N) (hy : y ≤ N) (b : Board) (hb : b x y = true) :
    score true N b ≤ 8 * ((N-1 : Nat) : Int)^2 - min (N-4 : Nat) 5 := by
  have hp (i j : Nat) (hi : i ≤ N) (hj : j ≤ N) :
      accounting N c b i j ≤ bound N x y i j := by
    apply Int.le_trans (accounting_le h b i j hi hj)
    obtain ⟨_,ht,hf⟩ := check_at h i j hi hj
    cases he : b i j
    · apply hf
      rintro ⟨rfl,rfl⟩
      simp [hb] at he
    exact ht
  have he := (grid_le N _ _ hp).1
  unfold bound at he
  rw [grid_accounting h, grid_sub, grid_mul, grid_mul, grid_target (show 1 ≤ N by omega),
     point_total x y hx hy] at he
  simp only [if_true, Int.mul_one, penalty] at he
  omega

/-- The large-board argument, the order-six argument, and certificates for
one fixed interior queen at each remaining order give the complete result. -/
theorem runnerUp_all
    (certificates : ∀ N : Nat, 6 ≤ N → N ≤ 10 → ∀ x y : Nat,
      0 < x → x < N → 0 < y → y < N → ∃ c : Cert, checks N x y c = true)
    (n : Nat) (hn : 6 ≤ n) : runnerUp n := by
  by_cases h6 : n = 6
  · subst n; exact runnerUp_six
  by_cases hl : 12 ≤ n
  · exact runnerUp_large n hl
  refine ⟨runner_attained n hn, (queens n (by omega)).1, ?_⟩
  intro b hb
  by_cases hi : ∃ x y, 0 < x ∧ x < n-1 ∧ 0 < y ∧ y < n-1 ∧ b x y = true
  · obtain ⟨x,y,hx,hx',hy,hy',he⟩ := hi
    obtain ⟨c,hc⟩ := certificates (n-1) (by omega) (by omega) x y hx hx' hy hy'
    rw [show n-2 = n-1-1 by omega, show n-5 = n-1-4 by omega]
    exact score_bound hc (by omega) (by omega) (by omega) b he
  have hz : Gap.inside (n-1) b = 0 := by
    have hf : Gap.inside (n-1) b = grid (n-1) (fun _ _ => 0) := by
      apply grid_congr
      intro i j h1 h2
      cases he : border (n-1) i j with
      | true => simp [Gap.inner]
      | false =>
        simp [border] at he
        have h0 : b i j ≠ true := fun h =>
          hi ⟨i,j,by omega,by omega,by omega,by omega,h⟩
        simp [Gap.inner,h0]
    rw [hf]
    simp [grid, total_const]
  have g := Gap.no_interior (N:=n-1) (by omega) b hz hb
  rw [show n-2 = n-1-1 by omega]
  omega

#print axioms runnerUp_all
end Border.Certified
