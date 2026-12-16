import Std

/-!
# Exact rook-direction maxima and counts by threshold search

Lean 4.24.0 with the bundled standard library.
The first two sections reproduce the definitions and supporting theorems
in RookSmall.lean and RookWinners.lean. Unrelated finite tests are omitted.

In namespace RookRecurrence, solve_correct verifies score thresholds.
The equivalent repeat-count search is verified by countRepeats_spec,
first_success, exists_first and repeat_solution. Theorem repeat_bin
recovers the number of placements at each score. All orders are covered.
-/

namespace RookSmall

/-- Column i contains the rook in row p[i]. -/
def Board (n : Nat) (p : List Nat) : Prop := p.Perm (List.range n)

/-- Place the remaining rows in the next k columns, exhausting the rows. -/
def arrange : Nat → List Nat → List (List Nat)
  | 0, [] => [[]]
  | 0, _ :: _ => []
  | k+1, rows =>
      rows.flatMap fun a => (arrange k (rows.erase a)).map (fun t => a :: t)

theorem mem_arrange (k : Nat) (rows p : List Nat) :
    p ∈ arrange k rows ↔ p.length = k ∧ p.Perm rows := by
  induction k generalizing rows p with
  | zero =>
    cases rows <;> cases p <;> simp [arrange]
  | succ k ih =>
    cases p with
    | nil => simp [arrange, List.mem_flatMap]
    | cons a t =>
      rw [arrange, List.mem_flatMap, List.cons_perm_iff_perm_erase]
      constructor
      · rintro ⟨x, hx, h⟩
        obtain ⟨u, hu, e⟩ := List.mem_map.mp h
        obtain ⟨ex, eu⟩ := List.cons.inj e
        subst x u
        obtain ⟨hl, hp⟩ := (ih _ _).mp hu
        exact ⟨by rw [List.length_cons, hl], hx, hp⟩
      · rintro ⟨hl, ha, hp⟩
        rw [List.length_cons] at hl
        exact ⟨a, ha, List.mem_map.mpr ⟨t, (ih _ _).mpr ⟨by omega, hp⟩, rfl⟩⟩

def boards (n : Nat) := arrange n (List.range n)

/-- No invalid placement is admitted, and no valid placement is skipped. -/
theorem mem_boards (n : Nat) (p : List Nat) :
    p ∈ boards n ↔ Board n p := by
  unfold boards Board
  rw [mem_arrange]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨h.length_eq.trans (List.length_range), h⟩

def direction (dx dy : Nat) : Nat × Nat :=
  let g := Nat.gcd dx dy
  (min dx dy / g, max dx dy / g)

/-- The loops visit all column pairs j < i exactly once. -/
def directionList (p : List Nat) : List (Nat × Nat) :=
  (List.range p.length).flatMap fun i =>
    (List.range i).map fun j =>
      direction (i-j) ((p[i]! - p[j]!) + (p[j]! - p[i]!))

/-- Distinct directions, ignoring sign, coordinate order and common scaling. -/
def score (p : List Nat) : Nat := (Std.HashSet.ofList (directionList p)).size

def Optimal (n : Nat) (p : List Nat) : Prop :=
  Board n p ∧ ∀ z, Board n z → score z ≤ score p

def flipRows (p : List Nat) : List Nat := p.map fun y => p.length - 1 - y

/-- The four choices of axis reversals, with and without transposition. -/
def images (p : List Nat) : List (List Nat) :=
  let t := (List.range p.length).map fun y => p.idxOf y
  [p, p.reverse, flipRows p, (flipRows p).reverse,
   t, t.reverse, flipRows t, (flipRows t).reverse]

def uniqueBoards : List (List Nat) → List (List Nat)
  | [] => []
  | x :: xs => if x ∈ xs then uniqueBoards xs else x :: uniqueBoards xs

def scoredBoards (n : Nat) := (boards n).map fun p => (p, score p)

def maximum (n : Nat) : Nat :=
  (scoredBoards n).foldl (fun m x => max m x.2) 0

def winners (n : Nat) : List (List Nat) :=
  let hi := maximum n
  uniqueBoards (((scoredBoards n).filter fun x => x.2 == hi).map Prod.fst)

/-- Compute the three OEIS entries directly. For orbit counting, retain
    exactly the lexicographically least placement of each orbit. -/
def counts (n : Nat) : Nat × Nat × Nat :=
  let ws := winners n
  let reps := ws.filter fun p => (images p).all fun z => decide (p ≤ z)
  (maximum n, ws.length, reps.length)

end RookSmall

/-!
The finite list underlying the two counts contains each optimal
placement exactly once. No assumption on its order is made.
-/
namespace RookSmall

private theorem unique_spec (xs : List (List Nat)) :
    (uniqueBoards xs).Nodup ∧ ∀ p, p ∈ uniqueBoards xs ↔ p ∈ xs := by
  induction xs with
  | nil => simp [uniqueBoards]
  | cons x xs ih =>
    obtain ⟨nd, ok⟩ := ih
    by_cases h : x ∈ xs
    · rw [uniqueBoards, if_pos h]
      refine ⟨nd, ?_⟩
      intro p
      rw [ok, List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (e | e)
        · rw [e]
          exact h
        · exact e
    · rw [uniqueBoards, if_neg h, List.nodup_cons]
      refine ⟨⟨fun m => h ((ok x).mp m), nd⟩, ?_⟩
      intro p
      rw [List.mem_cons, List.mem_cons, ok]

private theorem fold_le (xs : List (List Nat × Nat)) (start bound : Nat) :
    xs.foldl (fun m x => max m x.2) start ≤ bound ↔
    start ≤ bound ∧ ∀ x ∈ xs, x.2 ≤ bound := by
  induction xs generalizing start with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    constructor
    · rintro ⟨le, ok⟩
      refine ⟨by omega, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with e | e
      · rw [e]
        omega
      · exact ok y e
    · rintro ⟨le, ok⟩
      have hx : x.2 ≤ bound := ok x (by simp)
      exact ⟨by omega, fun y hy => ok y (List.mem_cons.mpr (Or.inr hy))⟩

theorem maximum_le_iff (n bound : Nat) :
    maximum n ≤ bound ↔ ∀ p, Board n p → score p ≤ bound := by
  unfold maximum
  rw [fold_le]
  constructor
  · rintro ⟨_, ok⟩ p hp
    exact ok (p, score p) (List.mem_map.mpr ⟨p, (mem_boards n p).mpr hp, rfl⟩)
  · intro h
    refine ⟨Nat.zero_le _, ?_⟩
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact h p ((mem_boards n p).mp hp)

theorem winner_iff (n : Nat) (p : List Nat) : p ∈ winners n ↔ Optimal n p := by
  change p ∈ uniqueBoards (((scoredBoards n).filter fun x => x.2 == maximum n).map Prod.fst) ↔ _
  rw [(unique_spec _).2, List.mem_map]
  have upper := (maximum_le_iff n (maximum n)).mp (Nat.le_refl _)
  constructor
  · rintro ⟨x, hx, e⟩
    obtain ⟨hx', hs⟩ := List.mem_filter.mp hx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx'
    change w = p at e
    subst w
    have eq : score p = maximum n := eq_of_beq hs
    refine ⟨(mem_boards n p).mp hw, ?_⟩
    intro z hz
    rw [eq]
    exact upper z hz
  · rintro ⟨hp, opt⟩
    have eq : score p = maximum n :=
      Nat.le_antisymm (upper p hp) ((maximum_le_iff n (score p)).mpr opt)
    refine ⟨(p, score p), List.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
    · exact List.mem_map.mpr ⟨p, (mem_boards n p).mpr hp, rfl⟩
    · simp [eq]

theorem winners_eq (n : Nat) :
    ∃ xs : List (List Nat), xs.Nodup ∧ (∀ p, p ∈ xs ↔ Optimal n p) ∧
      (counts n).2.1 = xs.length ∧
      (counts n).2.2 = (xs.filter fun p => (images p).all fun z => decide (p ≤ z)).length := by
  exact ⟨winners n, (unique_spec _).1, winner_iff n, rfl, rfl⟩

end RookSmall

/-!
# Exact threshold counting for rook directions

The algorithm keeps a prefix of the permutation and a list of unused rows.
It never needs to keep a list of winning boards. The proofs compare its
answer with the OEIS definitions in RookSmall for all sizes, including 0.

The computations in RookSmall that check small boards are independent
of the proof here. See the axiom audit at the end of the file.
-/

namespace RookRecurrence
open RookSmall

/-- The number of unordered pairs of distinct columns. -/
def pairs : Nat → Nat
  | 0 => 0
  | k + 1 => pairs k + k

theorem pairs_formula (n : Nat) : 2 * pairs n = n * (n - 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pairs, Nat.mul_add, ih, Nat.add_sub_cancel, Nat.add_mul, Nat.one_mul]
    cases n with
    | zero => rfl
    | succ n =>
      rw [Nat.add_sub_cancel, Nat.mul_add (n+1) n 1, Nat.mul_one]
      omega

private theorem insert_bound (s : Std.HashSet (Nat × Nat)) (xs : List (Nat × Nat)) :
    (s.insertMany xs).size ≤ s.size + xs.length := by
  induction xs generalizing s with
  | nil => simp [Std.HashSet.insertMany_nil]
  | cons x xs ih =>
    rw [Std.HashSet.insertMany_cons, List.length_cons]
    have h := Std.HashSet.size_insert_le (m := s) (k := x)
    have r := ih (s.insert x)
    omega

private theorem lookup (p : List Nat) (a i : Nat) (hi : i < p.length) :
    (p ++ [a])[i]! = p[i]! := by
  rw [getElem!_pos _ _ (by simp; omega), getElem!_pos p i hi, List.getElem_append_left hi]

/-- The first k columns give exactly the same list of pair directions
when the next rook is appended. The new rook contributes k entries. -/
private theorem append_entries (p : List Nat) (a : Nat) :
    ∃ extra, directionList (p ++ [a]) = directionList p ++ extra ∧ extra.length = p.length := by
  let row (b : List Nat) (i : Nat) := (List.range i).map fun j =>
    direction (i-j) ((b[i]! - b[j]!) + (b[j]! - b[i]!))
  have old : (List.range p.length).flatMap (row (p ++ [a])) =
             (List.range p.length).flatMap (row p) := by
    rw [List.flatMap_def, List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro i hi
    have hi' := List.mem_range.mp hi
    unfold row
    apply List.map_congr_left
    intro j hj
    have hj' := Nat.lt_trans (List.mem_range.mp hj) hi'
    rw [lookup p a i hi', lookup p a j hj']
  refine ⟨row (p ++ [a]) p.length, ?_, by simp [row]⟩
  change (List.range (p ++ [a]).length).flatMap (row (p ++ [a])) =
      (List.range p.length).flatMap (row p) ++ _
  rw [List.length_append, List.length_singleton, List.range_succ, List.flatMap_append, old]
  simp

theorem append_score (p : List Nat) (a : Nat) :
    score (p ++ [a]) ≤ score p + p.length := by
  obtain ⟨extra, h, le⟩ := append_entries p a
  unfold score
  rw [h, Std.HashSet.ofList_eq_insertMany_empty, Std.HashSet.insertMany_append,
      Std.HashSet.ofList_eq_insertMany_empty]
  exact le ▸ insert_bound _ extra

/-- Every pair internal to the prefix has already made its contribution.
Each remaining pair contributes at most one more distinct direction. -/
theorem prefix_bound (p q : List Nat) :
    score (p ++ q) + pairs p.length ≤ score p + pairs (p.length + q.length) := by
  induction q generalizing p with
  | nil => simp
  | cons a q ih =>
    have h := ih (p ++ [a])
    rw [List.append_assoc, List.singleton_append, List.length_append,
        List.length_singleton, pairs, Nat.add_right_comm p.length 1 q.length] at h
    rw [List.length_cons, ← Nat.add_assoc]
    have h' := append_score p a
    omega

theorem score_bound (p : List Nat) : score p ≤ pairs p.length := by
  have h := prefix_bound [] p
  have h₀ : score [] = 0 := by rfl
  simpa only [List.nil_append, List.length_nil, h₀, pairs, Nat.zero_add, Nat.add_zero] using h

/-- Count completions reaching t. The argument k is the number of
columns still free. The initial state has k = n and rows = range n. -/
def tally (t : Nat) : Nat → List Nat → List Nat → Nat
  | 0, p, [] => if t ≤ score p then 1 else 0
  | 0, _, _ :: _ => 0
  | k + 1, p, rows =>
      if score p + pairs (p.length + (k+1)) < t + pairs p.length then 0
      else (rows.map fun a => tally t k (p ++ [a]) (rows.erase a)).sum

/-- No branch is discarded if even one completion could reach t. -/
theorem tally_eq (t k : Nat) (p rows : List Nat) :
    tally t k p rows = (arrange k rows).countP (fun q => decide (t ≤ score (p ++ q))) := by
  induction k generalizing p rows with
  | zero =>
    cases rows <;> simp [arrange, tally]
  | succ k ih =>
    rw [tally]
    split
    · rename_i prune
      symm
      apply List.countP_eq_zero.mpr
      intro q hq
      have len := ((mem_arrange _ _ _).mp hq).1
      have h := prefix_bound p q
      rw [len] at h
      simp only [decide_eq_true_eq]
      omega
    · rw [arrange, List.countP_flatMap]
      apply congrArg List.sum
      apply List.map_congr_left
      intro a _
      simp only [ih, Function.comp_apply, List.countP_map, List.append_assoc,
                 List.singleton_append, Function.comp_def]

/-- A branch for each distinct first row gives a disjoint partition.
In particular no board contributes twice to the count. -/
theorem arrange_nodup (k : Nat) (rows : List Nat) (nd : rows.Nodup) :
    (arrange k rows).Nodup := by
  induction k generalizing rows with
  | zero => cases rows <;> simp [arrange]
  | succ k ih =>
    rw [arrange]
    apply List.pairwise_flatMap.mpr
    constructor
    · intro a _
      apply List.pairwise_map.mpr
      exact List.Pairwise.imp (fun h eq => h (List.cons.inj eq).2)
        (ih (rows.erase a) (nd.erase a))
    · apply List.Pairwise.imp _ nd
      intro a b hab x hx y hy eq
      obtain ⟨_, _, ex⟩ := List.mem_map.mp hx
      obtain ⟨_, _, ey⟩ := List.mem_map.mp hy
      exact hab (List.cons.inj (ex.trans (eq.trans ey.symm))).1

/-- The number of boards of size n with score at least t. -/
def atLeast (n t : Nat) := tally t n [] (List.range n)

theorem atLeast_eq (n t : Nat) :
    atLeast n t = ((boards n).filter fun b => decide (t ≤ score b)).length := by
  simp [atLeast, tally_eq, boards, List.countP_eq_length_filter]

/-- A board exists at every size. For positive t, use the least-upper-bound
property of maximum at t−1. This avoids computing the reference maximum. -/
theorem atLeast_pos (n t : Nat) : 0 < atLeast n t ↔ t ≤ maximum n := by
  rw [atLeast_eq, List.length_pos_iff_exists_mem]
  simp only [List.mem_filter, mem_boards, decide_eq_true_eq]
  constructor
  · rintro ⟨p, hp, h⟩
    exact Nat.le_trans h ((maximum_le_iff n (maximum n)).mp (Nat.le_refl _) p hp)
  · intro h
    cases t with
    | zero => exact ⟨List.range n, List.Perm.refl _, Nat.zero_le _⟩
    | succ m =>
      apply Classical.byContradiction
      intro empty
      have upper : maximum n ≤ m := by
        apply (maximum_le_iff n m).mpr
        intro p hp
        have neg : ¬m+1 ≤ score p := fun le => empty ⟨p,hp,le⟩
        omega
      omega

theorem count_ties (n : Nat) : atLeast n (maximum n) = (counts n).2.1 := by
  obtain ⟨xs, nd, ok, eq, _⟩ := winners_eq n
  rw [atLeast_eq, eq]
  let ys := (boards n).filter fun b => decide (maximum n ≤ score b)
  have nd' : ys.Nodup :=
    List.filter_sublist.nodup (arrange_nodup n (List.range n) List.nodup_range)
  have mem : ∀ p, p ∈ ys ↔ p ∈ xs := by
    intro p
    unfold ys
    rw [List.mem_filter, mem_boards, decide_eq_true_eq, ok, maximum_le_iff]
    rfl
  have perm : ys.Perm xs := by
    apply List.perm_iff_count.mpr
    intro p
    simp only [nd'.count, nd.count, mem p]
  exact perm.length_eq

theorem maximum_bound (n : Nat) : maximum n ≤ pairs n := by
  apply (maximum_le_iff n _).mpr
  intro p hp
  have len := List.Perm.length_eq hp
  rw [List.length_range] at len
  have h := score_bound p
  rwa [len] at h

/-- Start at an upper bound and decrease the threshold until the
first positive count. All ties are counted on the successful pass. -/
def descend (n : Nat) : Nat → Nat × Nat
  | 0 => (0, atLeast n 0)
  | m+1 =>
      let c := atLeast n (m+1)
      if 0 < c then (m+1, c) else descend n m

theorem descend_correct (n m : Nat) (bound : maximum n ≤ m) :
    descend n m = (maximum n, (counts n).2.1) := by
  induction m with
  | zero =>
    have h : maximum n = 0 := by omega
    rw [descend, ← count_ties, h]
  | succ m ih =>
    rw [descend]
    split
    · rename_i h
      have eq : m+1 = maximum n := Nat.le_antisymm ((atLeast_pos _ _).mp h) bound
      rw [eq, count_ties]
    · rename_i h
      rw [atLeast_pos] at h
      exact ih (by omega)

/-- The ordered pair (A321531(n), A321532(n)). -/
def solve (n : Nat) := descend n (pairs n)

/-- Agreement with the two independently defined OEIS quantities
for every natural n. No assumption about the growth of either one. -/
theorem solve_correct (n : Nat) :
    solve n = ((counts n).1, (counts n).2.1) :=
  descend_correct n (pairs n) (maximum_bound n)

#print axioms prefix_bound
#print axioms tally_eq
#print axioms solve_correct

/-!
## Count repeats instead of setting a score target

Each pair contributes one direction to the list. Only its first
occurrence contributes to the score. Extra occurrences are repeats.
-/

theorem directionList_length (p : List Nat) :
    (directionList p).length = pairs p.length := by
  unfold directionList
  generalize p.length = n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih, pairs]
    simp

def repeats (p : List Nat) := pairs p.length - score p

theorem repeat_accounting (p : List Nat) :
    score p + repeats p = (directionList p).length := by
  rw [directionList_length, repeats]
  exact Nat.add_sub_of_le (score_bound p)

/-- Adding more rooks cannot undo any repeat already present. -/
theorem repeats_append (p q : List Nat) : repeats p ≤ repeats (p ++ q) := by
  unfold repeats
  rw [List.length_append]
  have h := prefix_bound p q
  omega

private theorem pairs_extend (m k : Nat) : pairs m ≤ pairs (m+k) := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [← Nat.add_assoc, pairs]
    omega

/-- Count completions with at most r repeats. Discard a branch only
after the allowance is exceeded. The next column may use any free row. -/
def repeatTally (r : Nat) : Nat → List Nat → List Nat → Nat
  | 0, p, [] => if repeats p ≤ r then 1 else 0
  | 0, _, _ :: _ => 0
  | k + 1, p, rows =>
      if r < repeats p then 0
      else (rows.map fun a => repeatTally r k (p ++ [a]) (rows.erase a)).sum

/-- The two searches agree even at partial placements. -/
theorem repeatTally_eq (r k : Nat) (p rows : List Nat) :
    repeatTally r k p rows = tally (pairs (p.length + k) - r) k p rows := by
  induction k generalizing p rows with
  | zero =>
    cases rows with
    | nil =>
      simp only [repeatTally, tally, repeats, Nat.add_zero]
      split <;> split <;> omega
    | cons a rows => rfl
  | succ k ih =>
    have h := pairs_extend p.length (k+1)
    have prune : r < repeats p ↔
        score p + pairs (p.length + (k+1)) <
          pairs (p.length + (k+1)) - r + pairs p.length := by
      unfold repeats
      omega
    rw [repeatTally, tally]
    simp only [prune]
    split
    · rfl
    · apply congrArg List.sum
      apply List.map_congr_left
      intro a _
      rw [ih, List.length_append, List.length_singleton, Nat.add_right_comm p.length 1 k, Nat.add_assoc]

def countRepeats (n r : Nat) := repeatTally r n [] (List.range n)

theorem countRepeats_eq (n r : Nat) :
    countRepeats n r = atLeast n (pairs n - r) := by
  simp only [countRepeats, repeatTally_eq, List.length_nil, Nat.zero_add, atLeast]

/-- Every legal board is counted once when its repeats fit the allowance. -/
theorem countRepeats_spec (n r : Nat) :
    countRepeats n r = ((boards n).filter fun p => decide (repeats p ≤ r)).length := by
  rw [countRepeats_eq, atLeast_eq]
  apply congrArg List.length
  apply List.filter_congr
  intro p hp
  have len : p.length = n := ((mem_arrange _ _ _).mp hp).1
  simp only [repeats, len]
  apply decide_eq_decide.mpr
  omega

theorem countRepeats_pos (n r : Nat) :
    0 < countRepeats n r ↔ pairs n - maximum n ≤ r := by
  rw [countRepeats_eq, atLeast_pos]
  omega

/-- The first allowance with a positive count is the minimum repeat count. -/
theorem first_success (n r : Nat) :
    (0 < countRepeats n r ∧ ∀ s < r, countRepeats n s = 0) ↔
      r = pairs n - maximum n := by
  constructor
  · rintro ⟨pos, least⟩
    rw [countRepeats_pos] at pos
    have hits := (countRepeats_pos n (pairs n - maximum n)).mpr (Nat.le_refl _)
    by_cases e : pairs n - maximum n < r
    · exact False.elim (Nat.ne_of_gt hits (least _ e))
    · omega
  · intro hr
    constructor
    · rw [countRepeats_pos, hr]
      exact Nat.le_refl _
    · intro s hs
      have h : ¬0 < countRepeats n s := by rw [countRepeats_pos]; omega
      omega

/-- For every order the first successful allowance r yields both entries.
The score is the total number of pairs minus r. Every survivor is a winner. -/
theorem repeat_solution (n r : Nat)
    (pos : 0 < countRepeats n r) (least : ∀ s < r, countRepeats n s = 0) :
    (pairs n - r, countRepeats n r) = ((counts n).1, (counts n).2.1) := by
  have eq := (first_success n r).mp ⟨pos, least⟩
  have bound := maximum_bound n
  have target : pairs n - r = maximum n := by omega
  rw [countRepeats_eq, target, count_ties]
  rfl


/-- A first success always exists, including at order one or on the empty board. -/
theorem exists_first (n : Nat) :
    ∃ r ≤ pairs n, 0 < countRepeats n r ∧ ∀ s < r, countRepeats n s = 0 :=
  ⟨pairs n - maximum n, Nat.sub_le _ _, (first_success n _).mpr rfl⟩

/-- The number of boards at an exact score is the drop between successive
threshold counts. This is the coefficient interpreted in the polynomial formula. -/
theorem score_bin (n t : Nat) :
    atLeast n t - atLeast n (t+1) =
      ((boards n).filter fun p => decide (score p = t)).length := by
  have split (ps : List (List Nat)) :
      ps.countP (fun p => decide (t ≤ score p)) =
        ps.countP (fun p => decide (t + 1 ≤ score p)) +
        ps.countP (fun p => decide (score p = t)) := by
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      simp only [List.countP_cons, decide_eq_true_eq]
      split <;> split <;> split <;> omega
  rw [atLeast_eq, atLeast_eq, ← List.countP_eq_length_filter,
      ← List.countP_eq_length_filter, ← List.countP_eq_length_filter, split]
  omega

/-- At r = 0 the earlier count is zero. At all larger allowances, subtract
the previous count to recover the full number of boards scoring N − r. -/
theorem repeat_bin (n r : Nat) (hr : r ≤ pairs n) :
    countRepeats n r - (if r = 0 then 0 else countRepeats n (r-1)) =
      ((boards n).filter fun p => decide (score p = pairs n - r)).length := by
  rw [countRepeats_eq, ← score_bin]
  by_cases h : r = 0
  · have empty : atLeast n (pairs n + 1) = 0 := by
      have h' : ¬ 0 < atLeast n (pairs n + 1) := by
        rw [atLeast_pos]
        have bound := maximum_bound n
        omega
      omega
    simp only [h, if_true, Nat.sub_zero, empty]
  · rw [if_neg h, countRepeats_eq, show pairs n - (r - 1) = pairs n - r + 1 by omega]

#print axioms repeats_append
#print axioms countRepeats_eq
#print axioms countRepeats_spec
#print axioms first_success
#print axioms exists_first
#print axioms repeat_solution
#print axioms repeat_bin

end RookRecurrence
