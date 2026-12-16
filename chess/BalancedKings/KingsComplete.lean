import Std

/-!
# Nonattacking kings on a square board

OEIS A387098, posed by Hamidreza Maleki Tirabadi.
This AI-assisted formalization uses only the standard library of Lean 4.24.0.

The main theorem Kings.existence_iff states that with n,k positive, an n by n
board admits k nonattacking kings per row and column exactly when n ≥ 4k or
n = k = 1. Coordinates start at zero. Kings.singleton proves uniqueness
for n = k = 1. Kings.exactly_two classifies all boards at n = 4k.

The proof gives executable examples for each range.
* Kings.boundaryBoard k when n = 4k,
* Kings.oddBoard n k when n > 4k is odd,
* Kings.extendedBoard (n-1) k when n > 4k is even.
-/

namespace Kings

abbrev Board (n : Nat) := Fin n → Fin n → Bool

variable {n k : Nat}

/-- Two indices are equal or adjacent. -/
def Near (u v : Fin n) : Prop :=
  u.val ≤ v.val + 1 ∧ v.val ≤ u.val + 1

/-- Two occupied squares with equal or adjacent coordinates on each axis
must be the same square. -/
def Nonattacking (b : Board n) : Prop :=
  ∀ (i x j y : Fin n), b i x = true → b j y = true →
    Near i j → Near x y → i = j ∧ x = y

def columnsInRow (b : Board n) (i : Fin n) :=
  (List.finRange n).filter fun x => b i x

def rowsInColumn (b : Board n) (x : Fin n) :=
  (List.finRange n).filter fun i => b i x

def Balanced (b : Board n) (k : Nat) : Prop :=
  (∀ i, (columnsInRow b i).length = k) ∧
  (∀ x, (rowsInColumn b x).length = k)

private theorem row_nodup (b : Board n) (i : Fin n) :
    (columnsInRow b i).Nodup := by
  have eq : (List.finRange n).map Fin.val = List.range n := by
    apply List.ext_getElem (by simp)
    intro x h h'
    rw [List.getElem_map, List.getElem_finRange, List.getElem_range]
    rfl
  have nd : ((List.finRange n).map Fin.val).Nodup := by
    rw [eq]
    exact List.nodup_range
  have orig : (List.finRange n).Nodup := by
    apply List.nodup_iff_pairwise_ne.mpr
    exact List.Pairwise.of_map Fin.val (fun _ _ ne h => ne (congrArg Fin.val h))
      (List.nodup_iff_pairwise_ne.mp nd)
  exact List.Nodup.sublist List.filter_sublist orig

/-- An injective assignment to a list of slots cannot exceed its length. -/
private theorem packing {xs ys : List Nat} (nd : xs.Nodup) (sub : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp nd
    have hx : x ∈ ys := sub (by simp)
    have tail : xs ⊆ ys.erase x := by
      intro y hy
      have ne : y ≠ x := by
        intro e
        exact fresh (e ▸ hy)
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons.mpr (Or.inr hy)))
    have h := ih rest tail
    have pos : 0 < ys.length := List.length_pos_iff.mpr (by
      intro e
      rw [e] at hx
      simp at hx)
    rw [List.length_erase_of_mem hx] at h
    rw [List.length_cons]
    omega

/-- Ignore the first column and group the others as (1,2), (3,4), ...
with a possible singleton at the end. -/
private def slot (x : Fin n) := (x.val - 1) / 2

/-- Two neighbouring rows containing a king in the second column together
have at most floor(n/2) kings. -/
theorem two_rows (b : Board n) (safe : Nonattacking b)
    (i j c : Fin n) (hij : i ≠ j) (adj : Near i j)
    (hc : c.val = 1) (king : b i c = true) :
    (columnsInRow b i).length + (columnsInRow b j).length ≤ n / 2 := by
  let xs := columnsInRow b i ++ columnsInRow b j
  have nd : xs.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨row_nodup b i, row_nodup b j, ?_⟩
    intro x hx y hy he
    have near : Near x y := by unfold Near; rw [he]; omega
    exact hij (safe i x j y (List.mem_filter.mp hx).2 (List.mem_filter.mp hy).2 adj near).1
  have witness (x : Fin n) (hx : x ∈ xs) : ∃ r, (r = i ∨ r = j) ∧ b r x = true := by
    rcases List.mem_append.mp hx with h | h
    · exact ⟨i, Or.inl rfl, (List.mem_filter.mp h).2⟩
    · exact ⟨j, Or.inr rfl, (List.mem_filter.mp h).2⟩
  have close (r s : Fin n) (hr : r = i ∨ r = j) (hs : s = i ∨ s = j) : Near r s := by
    unfold Near at adj ⊢
    rcases hr with e|e <;> rcases hs with f|f <;> rw [e,f] <;> omega
  have positive (x : Fin n) (hx : x ∈ xs) : 1 ≤ x.val := by
    obtain ⟨r, hr, h⟩ := witness x hx
    by_cases z : x.val = 0
    · have near : Near x c := by unfold Near; omega
      have e := (safe r x i c h king (close r i hr (Or.inl rfl)) near).2
      rw [e] at z
      omega
    · omega
  have unique : (xs.map slot).Nodup := by
    apply List.nodup_iff_pairwise_ne.mpr
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ (List.nodup_iff_pairwise_ne.mp nd)
    intro x y hx hy ne eq
    obtain ⟨r, hr, rx⟩ := witness x hx
    obtain ⟨s, hs, sy⟩ := witness y hy
    have near : Near x y := by
      have := positive x hx
      have := positive y hy
      unfold slot at eq
      unfold Near
      omega
    exact ne (safe r x s y rx sy (close r s hr hs) near).2
  have bound : xs.map slot ⊆ List.range (n/2) := by
    intro z hz
    obtain ⟨x, hx, e⟩ := List.mem_map.mp hz
    rw [← e]
    apply List.mem_range.mpr
    have h := x.isLt
    have hp := positive x hx
    unfold slot
    omega
  have h := packing unique bound
  simpa only [List.length_map, List.length_range, xs, List.length_append] using h

/-- Every such square board has side length at least four times its line count. -/
theorem side_lower (b : Board n) (hn : 2 ≤ n) (hk : 0 < k)
    (safe : Nonattacking b) (regular : Balanced b k) : 4*k ≤ n := by
  let c : Fin n := ⟨1, by omega⟩
  have h : 0 < (rowsInColumn b c).length := by rw [regular.2 c]; exact hk
  obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp h)
  have king : b i c = true := (List.mem_filter.mp hi).2
  let j : Fin n := ⟨if i.val = 0 then 1 else i.val - 1, by split <;> omega⟩
  have diff : i ≠ j := by
    intro e
    have eq := congrArg Fin.val e
    simp only [j] at eq
    split at eq <;> omega
  have near : Near i j := by
    simp only [Near, j]
    split <;> omega
  have pairs := two_rows b safe i j c diff near rfl king
  rw [regular.1 i, regular.1 j] at pairs
  omega

/-- A positive order below 4k can support a balanced placement only at (1,1). -/
theorem oeis_A387098 (b : Board n) (hn : 0 < n) (hk : 0 < k)
    (small : n < 4*k) (safe : Nonattacking b) (regular : Balanced b k) :
    n = 1 ∧ k = 1 := by
  have one : n = 1 := by
    apply Classical.byContradiction
    intro h
    have bound := side_lower b (by omega) hk safe regular
    omega
  subst n
  have row := regular.1 (0 : Fin 1)
  have bound : (columnsInRow b 0).length ≤ 1 := by
    unfold columnsInRow
    simpa using List.length_filter_le (fun x => b 0 x) (List.finRange 1)
  exact ⟨rfl, by omega⟩

/-- The one-square exception exists and is unique. -/
theorem singleton : ∃ b : Board 1, (Nonattacking b ∧ Balanced b 1) ∧
    ∀ c : Board 1, Nonattacking c ∧ Balanced c 1 → c = b := by
  refine ⟨fun _ _ => true, ⟨?_, ?_⟩, ?_⟩
  · intro i x j y _ _ _ _
    exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  · constructor
    · intro i
      rfl
    · intro j
      rfl
  · intro c hc
    funext i j
    have row := hc.2.1 i
    have j0 : j = 0 := Subsingleton.elim _ _
    subst j
    change ([0].filter (fun x : Fin 1 => c i x)).length = 1 at row
    cases e : c i 0 with
    | false => simp [e] at row
    | true => rfl

#print axioms two_rows
#print axioms side_lower
#print axioms oeis_A387098
#print axioms singleton

end Kings

namespace Kings

variable {n k : Nat}

private theorem in_domain (x : Fin n) : x ∈ List.finRange n := by
  refine List.mem_iff_getElem.mpr ⟨x.val, by simp, ?_⟩
  rw [List.getElem_finRange]
  rfl

private theorem domain_nodup (n : Nat) : (List.finRange n).Nodup := by
  have eq : (List.finRange n).map Fin.val = List.range n := by
    apply List.ext_getElem (by simp)
    intro x h h'
    rw [List.getElem_map, List.getElem_finRange, List.getElem_range]
    rfl
  have nd : ((List.finRange n).map Fin.val).Nodup := by
    rw [eq]
    exact List.nodup_range
  apply List.nodup_iff_pairwise_ne.mpr
  exact List.Pairwise.of_map Fin.val (fun _ _ ne h => ne (congrArg Fin.val h))
    (List.nodup_iff_pairwise_ne.mp nd)

/-- A line with exactly one square of each of k distinct labels has k kings. -/
private theorem count_line (p : Fin n → Bool) (R : Fin k → Fin n → Prop)
    (spec : ∀ x, p x = true ↔ ∃ t, R t x)
    (exists_sq : ∀ t, ∃ x, R t x)
    (unique_sq : ∀ t x y, R t x → R t y → x = y)
    (unique_tag : ∀ x t u, R t x → R u x → t = u) :
    ((List.finRange n).filter p).length = k := by
  let f (t : Fin k) := Classical.choose (exists_sq t)
  have hf (t : Fin k) : R t (f t) := Classical.choose_spec (exists_sq t)
  have inj (t u : Fin k) (e : f t = f u) : t = u :=
    unique_tag (f u) t u (e ▸ hf t) (hf u)
  have nd1 : ((List.finRange n).filter p).Nodup :=
    List.Nodup.sublist List.filter_sublist (domain_nodup n)
  have nd2 : ((List.finRange k).map f).Nodup := by
    apply List.nodup_iff_pairwise_ne.mpr
    exact List.Pairwise.map f (fun t u ne e => ne (inj t u e))
      (List.nodup_iff_pairwise_ne.mp (domain_nodup k))
  have mem (x : Fin n) :
      x ∈ (List.finRange n).filter p ↔ x ∈ (List.finRange k).map f := by
    rw [List.mem_filter, List.mem_map, spec]
    constructor
    · rintro ⟨_, t, ht⟩
      exact ⟨t, in_domain t, unique_sq t _ _ (hf t) ht⟩
    · rintro ⟨t, _, rfl⟩
      exact ⟨in_domain _, t, hf t⟩
  have perm : ((List.finRange n).filter p).Perm ((List.finRange k).map f) := by
    apply List.perm_iff_count.mpr
    intro x
    rw [nd1.count, nd2.count]
    simp only [mem]
  simpa using perm.length_eq

/-- Put kings in row i at the k columns (2i+4t+1) mod n, 0 ≤ t < k. -/
def oddBoard (n k : Nat) : Board n := fun i x =>
  (List.finRange k).any fun t => (2*i.val + 4*t.val + 1) % n == x.val

/-- At most two wraps are possible. This linear description makes all
separation, parity and uniqueness arguments elementary. -/
private def Hit (i x : Fin n) (t : Fin k) : Prop :=
  2*i.val + 4*t.val + 1 = x.val ∨
  2*i.val + 4*t.val + 1 = x.val + n ∨
  2*i.val + 4*t.val + 1 = x.val + 2*n

private theorem hit_iff (large : 4*k < n) (i x : Fin n) (t : Fin k) :
    Hit i x t ↔ (2*i.val + 4*t.val + 1) % n = x.val := by
  have hx := x.isLt
  have hi := i.isLt
  have ht := t.isLt
  unfold Hit
  constructor
  · rintro (e | e | e)
    · rw [e, Nat.mod_eq_of_lt hx]
    · rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
    · rw [e, Nat.two_mul, ← Nat.add_assoc, Nat.add_mod_right, Nat.add_mod_right,
          Nat.mod_eq_of_lt hx]
  · by_cases h : 2*i.val + 4*t.val + 1 < n
    · rw [Nat.mod_eq_of_lt h]
      omega
    rw [Nat.mod_eq_sub_mod (by omega : 2*i.val + 4*t.val + 1 ≥ n)]
    by_cases g : 2*i.val + 4*t.val + 1 - n < n
    · rw [Nat.mod_eq_of_lt g]
      omega
    rw [Nat.mod_eq_sub_mod (by omega : 2*i.val + 4*t.val + 1 - n ≥ n),
        Nat.mod_eq_of_lt (by omega : 2*i.val + 4*t.val + 1 - n - n < n)]
    omega

private theorem oddBoard_spec (large : 4*k < n) (i x : Fin n) :
    oddBoard n k i x = true ↔ ∃ t : Fin k, Hit i x t := by
  simp only [oddBoard, List.any_eq_true, in_domain, true_and, beq_iff_eq, hit_iff large]

private theorem hit_row (large : 4*k < n) (i : Fin n) (t : Fin k) :
    ∃ x, Hit i x t :=
  ⟨⟨_, Nat.mod_lt (2*i.val + 4*t.val + 1) (by omega : 0 < n)⟩,
   (hit_iff large i _ t).mpr rfl⟩

private theorem hit_col (large : 4*k < n) (odd : n%2 = 1) (x : Fin n) (t : Fin k) :
    ∃ i, Hit i x t := by
  have hx := x.isLt
  have ht := t.isLt
  by_cases modone : x.val % 2 = 1
  · by_cases h : 4*t.val + 1 ≤ x.val
    · refine ⟨⟨(x.val - 4*t.val - 1)/2, by omega⟩, Or.inl ?_⟩
      dsimp
      omega
    · refine ⟨⟨(x.val + 2*n - 4*t.val - 1)/2, by omega⟩, Or.inr (Or.inr ?_)⟩
      dsimp
      omega
  · refine ⟨⟨(x.val + n - 4*t.val - 1)/2, by omega⟩, Or.inr (Or.inl ?_)⟩
    dsimp
    omega

private theorem hit_unique_row (odd : n%2 = 1) (x : Fin n) (t : Fin k)
    (i j : Fin n) (hi : Hit i x t) (hj : Hit j x t) : i = j := by
  apply Fin.ext
  have := i.isLt
  have := j.isLt
  unfold Hit at hi hj
  omega

private theorem hit_unique_tag (large : 4*k < n) (i x : Fin n) (t u : Fin k)
    (ht : Hit i x t) (hu : Hit i x u) : t = u := by
  apply Fin.ext
  have := t.isLt
  have := u.isLt
  unfold Hit at ht hu
  omega

theorem odd_balanced (large : 4*k < n) (odd : n%2 = 1) :
    Balanced (oddBoard n k) k := by
  constructor
  · intro i
    apply count_line (oddBoard n k i) (fun t x => Hit i x t)
      (oddBoard_spec large i) (hit_row large i) _ (hit_unique_tag large i)
    intro t x y hx hy
    exact Fin.ext (((hit_iff large _ _ _).mp hx).symm.trans ((hit_iff large _ _ _).mp hy))
  · intro x
    exact count_line (fun i => oddBoard n k i x) (fun t i => Hit i x t)
      (fun i => oddBoard_spec large i x) (hit_col large odd x) (hit_unique_row odd x)
      (fun i => hit_unique_tag large i x)

theorem odd_nonattacking (large : 4*k < n) :
    Nonattacking (oddBoard n k) := by
  intro i x j y a b rows cols
  obtain ⟨t, ht⟩ := (oddBoard_spec large i x).mp a
  obtain ⟨u, hu⟩ := (oddBoard_spec large j y).mp b
  have := t.isLt
  have := u.isLt
  unfold Hit at ht hu
  unfold Near at rows cols
  constructor <;> apply Fin.ext <;> omega

/-- Existence at every odd n ≥ 4k+1. -/
theorem odd_exists (large : 4*k < n) (odd : n%2 = 1) :
    ∃ b : Board n, Nonattacking b ∧ Balanced b k :=
  ⟨oddBoard n k, odd_nonattacking large, odd_balanced large odd⟩

#print axioms odd_exists
end Kings

namespace Kings

variable {n k : Nat}

/-- Append a row and a column to the odd construction. Replace (2a,4a+1)
by (2a,n) and (n,4a+1) for each 0 ≤ a < k. The labels t,u index the
k kings in row i and in column x respectively. They coincide for all
old kings that remain on the board. -/
private abbrev Extended (i x : Fin (n+1)) (t u : Fin k) : Prop :=
  (i.val < n ∧ x.val < n ∧ t.val = u.val ∧
   (2*i.val + 4*t.val + 1 = x.val ∨
    2*i.val + 4*t.val + 1 = x.val + n ∨
    2*i.val + 4*t.val + 1 = x.val + 2*n) ∧
   ¬ (i.val < 2*k ∧ i.val % 2 = 0 ∧ x.val = 2*i.val + 1)) ∨
  (x.val = n ∧ t.val = 0 ∧ i.val = 2*u.val) ∨
  (i.val = n ∧ u.val = 0 ∧ x.val = 4*t.val + 1)

def extendedBoard (n k : Nat) : Board (n+1) := fun i x =>
  decide (∃ t u : Fin k, Extended i x t u)

private theorem ext_spec (i x : Fin (n+1)) :
    extendedBoard n k i x = true ↔ ∃ t u : Fin k, Extended i x t u := by
  simp only [extendedBoard, decide_eq_true_eq]

private theorem ext_row (large : 4*k < n) (i : Fin (n+1)) (t : Fin k) :
    ∃ x, ∃ u : Fin k, Extended i x t u := by
  have ht := t.isLt
  by_cases hi : i.val < n
  · obtain ⟨x, hx⟩ := hit_row large ⟨i.val,hi⟩ t
    unfold Hit at hx
    dsimp only at hx
    by_cases move : i.val < 2*k ∧ i.val%2 = 0 ∧ x.val = 2*i.val + 1
    · refine ⟨Fin.last n, ⟨i.val/2, by omega⟩, Or.inr (Or.inl ?_)⟩
      simp only [Fin.val_last, true_and]
      omega
    · exact ⟨x.castSucc, t, Or.inl ⟨hi, x.isLt, rfl, hx, move⟩⟩
  · exact ⟨⟨4*t.val+1, by omega⟩, ⟨0, by omega⟩, Or.inr (Or.inr ⟨by omega, rfl, rfl⟩)⟩

private theorem ext_col (large : 4*k < n) (odd : n%2 = 1) (x : Fin (n+1)) (u : Fin k) :
    ∃ i, ∃ t : Fin k, Extended i x t u := by
  have hu := u.isLt
  by_cases hx : x.val < n
  · obtain ⟨i, hi⟩ := hit_col large odd ⟨x.val,hx⟩ u
    unfold Hit at hi
    dsimp only at hi
    by_cases move : i.val < 2*k ∧ i.val%2 = 0 ∧ x.val = 2*i.val + 1
    · refine ⟨Fin.last n, ⟨i.val/2, by omega⟩, Or.inr (Or.inr ?_)⟩
      simp only [Fin.val_last, true_and]
      omega
    · exact ⟨i.castSucc, u, Or.inl ⟨i.isLt, hx, rfl, hi, move⟩⟩
  · exact ⟨⟨2*u.val, by omega⟩, ⟨0, by omega⟩, Or.inr (Or.inl ⟨by omega, rfl, rfl⟩)⟩

private theorem ext_unique_col (large : 4*k < n) (i : Fin (n+1)) (t : Fin k)
    (x y : Fin (n+1)) (hx : ∃ u : Fin k, Extended i x t u)
    (hy : ∃ v : Fin k, Extended i y t v) : x = y := by
  obtain ⟨u, hu⟩ := hx
  obtain ⟨v, hv⟩ := hy
  apply Fin.ext
  unfold Extended at hu hv
  omega

private theorem ext_unique_row (large : 4*k < n) (odd : n%2 = 1)
    (x : Fin (n+1)) (u : Fin k) (i j : Fin (n+1))
    (hi : ∃ t : Fin k, Extended i x t u)
    (hj : ∃ r : Fin k, Extended j x r u) : i = j := by
  obtain ⟨t, ht⟩ := hi
  obtain ⟨r, hr⟩ := hj
  apply Fin.ext
  unfold Extended at ht hr
  omega

private theorem ext_unique_tags (large : 4*k < n) (i x : Fin (n+1)) (t u r v : Fin k)
    (h : Extended i x t u) (g : Extended i x r v) : t = r ∧ u = v := by
  unfold Extended at h g
  constructor <;> apply Fin.ext <;> omega

theorem extended_balanced (large : 4*k < n) (odd : n%2 = 1) :
    Balanced (extendedBoard n k) k := by
  constructor
  · intro i
    apply count_line (extendedBoard n k i) (fun t x => ∃ u : Fin k, Extended i x t u)
      (ext_spec i) (ext_row large i) (ext_unique_col large i)
    rintro x t r ⟨u, hu⟩ ⟨v, hv⟩
    exact (ext_unique_tags large i x t u r v hu hv).1
  · intro x
    refine count_line (fun i => extendedBoard n k i x) (fun u i => ∃ t : Fin k, Extended i x t u)
      ?_ (ext_col large odd x) (ext_unique_row large odd x) ?_
    · intro i
      rw [ext_spec]
      exact ⟨fun ⟨t,u,h⟩ => ⟨u,t,h⟩, fun ⟨u,t,h⟩ => ⟨t,u,h⟩⟩
    · rintro i u v ⟨t, ht⟩ ⟨r, hr⟩
      exact (ext_unique_tags large i x t u r v ht hr).2

theorem extended_nonattacking (large : 4*k < n) (odd : n%2 = 1) :
    Nonattacking (extendedBoard n k) := by
  intro i x j y a b rows cols
  obtain ⟨t, u, ht⟩ := (ext_spec i x).mp a
  obtain ⟨r, v, hr⟩ := (ext_spec j y).mp b
  unfold Extended at ht hr
  unfold Near at rows cols
  rcases ht with h|h|h <;> rcases hr with g|g|g <;>
    constructor <;> apply Fin.ext <;> omega

/-- A solution on each even board above the boundary. -/
theorem extended_exists (large : 4*k < n) (odd : n%2 = 1) :
    ∃ b : Board (n+1), Nonattacking b ∧ Balanced b k :=
  ⟨extendedBoard n k, extended_nonattacking large odd, extended_balanced large odd⟩

#print axioms extended_exists
end Kings

namespace Kings

variable {n k : Nat}

/-- Inside each 2 by 2 block, choose the left square in the upper half
of the board, the right square in the lower half, the bottom square in
the left half and the top square in the right half. -/
private abbrev Boundary (k i x : Nat) : Prop :=
  (x % 2 = 0 ↔ i < 2*k) ∧ (i % 2 = 1 ↔ x < 2*k)

def boundaryBoard (k : Nat) : Board (4*k) := fun i x => decide (Boundary k i.val x.val)

/-- Every other square in a half-line of length 2k gives k kings. -/
private theorem half_line (p : Fin (4*k) → Bool) (start : Nat)
    (offset : start ≤ 2*k+1)
    (spec : ∀ x, p x = true ↔ ∃ t : Fin k, x.val = start + 2*t.val) :
    ((List.finRange (4*k)).filter p).length = k := by
  refine count_line p (fun t x => x.val = start + 2*t.val) spec ?_ ?_ ?_
  · intro t
    exact ⟨⟨start + 2*t.val, by omega⟩, rfl⟩
  · intro t x y hx hy
    apply Fin.ext
    omega
  · intro x t u ht hu
    apply Fin.ext
    omega

theorem boundary_balanced (k : Nat) : Balanced (boundaryBoard k) k := by
  constructor
  · intro i
    let start := (if i.val%2 = 1 then 0 else 2*k) + (if i.val < 2*k then 0 else 1)
    refine half_line (boundaryBoard k i) start (by unfold start; split <;> split <;> omega) ?_
    intro x
    simp only [boundaryBoard, decide_eq_true_eq, Boundary]
    constructor
    · intro h
      refine ⟨⟨(x.val-start)/2, ?_⟩, ?_⟩ <;>
        dsimp only [start] <;> split <;> split <;> omega
    · rintro ⟨t, ht⟩
      unfold start at ht
      split at ht <;> split at ht <;> omega
  · intro x
    let start := (if x.val%2 = 0 then 0 else 2*k) + (if x.val < 2*k then 1 else 0)
    refine half_line (fun i => boundaryBoard k i x) start
      (by unfold start; split <;> split <;> omega) ?_
    intro i
    simp only [boundaryBoard, decide_eq_true_eq, Boundary]
    constructor
    · intro h
      refine ⟨⟨(i.val-start)/2, ?_⟩, ?_⟩ <;>
        dsimp only [start] <;> split <;> split <;> omega
    · rintro ⟨t, ht⟩
      unfold start at ht
      split at ht <;> split at ht <;> omega

theorem boundary_nonattacking (k : Nat) : Nonattacking (boundaryBoard k) := by
  intro i x j y a b rows cols
  simp only [boundaryBoard, decide_eq_true_eq, Boundary] at a b
  unfold Near at rows cols
  constructor <;> apply Fin.ext <;> omega

theorem boundary_exists (k : Nat) :
    ∃ b : Board (4*k), Nonattacking b ∧ Balanced b k :=
  ⟨boundaryBoard k, boundary_nonattacking k, boundary_balanced k⟩

/-- Every side length at least 4k admits a legal placement. -/
theorem above_threshold (large : 4*k ≤ n) :
    ∃ b : Board n, Nonattacking b ∧ Balanced b k := by
  by_cases eq : n = 4*k
  · subst n
    exact boundary_exists k
  by_cases odd : n%2 = 1
  · exact odd_exists (by omega) odd
  cases n with
  | zero => omega
  | succ m => exact extended_exists (by omega) (by omega)

/-- Full support of A387098 at positive side lengths and positive line counts. -/
theorem existence_iff (hn : 0 < n) (hk : 0 < k) :
    (∃ b : Board n, Nonattacking b ∧ Balanced b k) ↔
      4*k ≤ n ∨ (n = 1 ∧ k = 1) := by
  constructor
  · rintro ⟨b, safe, regular⟩
    by_cases large : 4*k ≤ n
    · exact Or.inl large
    exact Or.inr (oeis_A387098 b hn hk (by omega) safe regular)
  · rintro (large | ⟨rfl,rfl⟩)
    · exact above_threshold large
    obtain ⟨b,h,_⟩ := singleton
    exact ⟨b,h⟩

#print axioms boundary_exists
#print axioms above_threshold
#print axioms existence_iff
end Kings

namespace Kings
variable {k : Nat} {b : Board (4*k)}

def tr (b : Board (4*k)) : Board (4*k) := fun i x => b x i

private structure Good (b : Board (4*k)) : Prop where
  safe : Nonattacking b
  reg : Balanced b k

private theorem Good.flip (g : Good b) : Good (tr b) :=
  ⟨fun i x j y a e u v => (g.safe x i y j a e v u).symm, g.reg.2, g.reg.1⟩

private def Cell (b : Board (4*k)) (i x : Nat) : Prop :=
  ∃ a r, a.val = i ∧ r.val = x ∧ b a r = true

private theorem Good.touch (g : Good b) {i x j y : Nat} (a : Cell b i x) (e : Cell b j y)
    (r1 : i ≤ j+1) (r2 : j ≤ i+1) (c1 : x ≤ y+1) (c2 : y ≤ x+1) :
    i = j ∧ x = y := by
  obtain ⟨i,x,rfl,rfl,a⟩ := a
  obtain ⟨j,y,rfl,rfl,e⟩ := e
  obtain ⟨rfl,rfl⟩ := g.safe i x j y a e ⟨r1,r2⟩ ⟨c1,c2⟩
  exact ⟨rfl,rfl⟩

private def Uses (b : Board (4*k)) (i c : Nat) : Prop :=
  ∃ x, Cell b i x ∧ x/2 = c

private def used (b : Board (4*k)) (i : Fin (4*k)) : List Nat :=
  (columnsInRow b i).map (fun x => x.val/2)

private theorem used_iff (i : Fin (4*k)) (c : Nat) :
    c ∈ used b i ↔ Uses b i.val c := by
  simp only [used, columnsInRow, List.mem_map, List.mem_filter, in_domain, true_and]
  constructor
  · rintro ⟨x, a, e⟩
    exact ⟨x.val, ⟨i,x,rfl,rfl,a⟩, e⟩
  · rintro ⟨x, ⟨j,y,h,rfl,a⟩,e⟩
    obtain rfl := Fin.ext h
    exact ⟨y,a,e⟩

private theorem Good.used_length (g : Good b) (i : Fin (4*k)) : (used b i).length = k := by
  rw [used, List.length_map, g.reg.1]

private theorem Good.used_nodup (g : Good b) (i : Fin (4*k)) : (used b i).Nodup := by
  apply List.nodup_iff_pairwise_ne.mpr
  apply List.pairwise_map.mpr
  refine List.Pairwise.imp_of_mem ?_ (List.nodup_iff_pairwise_ne.mp (row_nodup b i))
  intro x y hx hy ne eq
  exact ne (g.safe i x i y (List.mem_filter.mp hx).2 (List.mem_filter.mp hy).2
    (by unfold Near; omega) (by unfold Near; omega)).2

private theorem used_bound (i : Fin (4*k)) (c : Nat) (hc : c ∈ used b i) : c < 2*k := by
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hc
  omega

private theorem Good.disjoint (g : Good b) {i c : Nat} (a : Uses b i c) (e : Uses b (i+1) c) :
    False := by
  obtain ⟨x,hx,h⟩ := a
  obtain ⟨y,hy,l⟩ := e
  have := g.touch hx hy (by omega) (by omega) (by omega) (by omega)
  omega

/-- Two adjacent rows contain 2k kings. Each pair of columns therefore contains
exactly one of these kings. -/
private theorem Good.alternate (g : Good b) {i c : Nat} (hi : i+1 < 4*k) (hc : c < 2*k) :
    Uses b (i+1) c ↔ ¬ Uses b i c := by
  refine ⟨fun e a => g.disjoint a e, ?_⟩
  intro a
  apply Classical.byContradiction
  intro e
  let j : Fin (4*k) := ⟨i,by omega⟩
  let l : Fin (4*k) := ⟨i+1,hi⟩
  have nd : (c :: (used b j ++ used b l)).Nodup := by
    rw [List.nodup_cons, List.mem_append, List.nodup_append]
    refine ⟨?_,g.used_nodup j,g.used_nodup l,?_⟩
    · rw [used_iff, used_iff]
      exact fun z => z.elim a e
    · intro x hx y hy eq
      subst y
      exact g.disjoint ((used_iff j x).mp hx) ((used_iff l x).mp hy)
  have sub : c :: (used b j ++ used b l) ⊆ List.range (2*k) := by
    intro x hx
    rw [List.mem_cons, List.mem_append] at hx
    apply List.mem_range.mpr
    rcases hx with rfl|h|h
    · exact hc
    · exact used_bound j x h
    · exact used_bound l x h
  have h := packing nd sub
  rw [List.length_cons, List.length_append, g.used_length, g.used_length, List.length_range] at h
  omega

private def Bit (b : Board (4*k)) (c : Nat) : Prop := Uses b 0 c

private theorem Good.parity (g : Good b) {i c : Nat} (hi : i < 4*k) (hc : c < 2*k) :
    Uses b i c ↔ (i%2 = 0 ↔ Bit b c) := by
  induction i with
  | zero => simp [Bit]
  | succ i ih =>
    rw [g.alternate hi hc, ih (by omega)]
    by_cases h : Bit b c <;> simp only [h, iff_true, iff_false] <;> omega

private theorem Good.shape (g : Good b) {i x : Nat} (hi : i < 4*k) (hx : x < 4*k) :
    Cell b i x ↔ ((i%2 = 0 ↔ Bit b (x/2)) ∧ (x%2 = 0 ↔ Bit (tr b) (i/2))) := by
  rw [← g.parity hi (by omega : x/2 < 2*k), ← g.flip.parity hx (by omega : i/2 < 2*k)]
  constructor
  · rintro ⟨i,x,rfl,rfl,h⟩
    exact ⟨⟨x.val,⟨i,x,rfl,rfl,h⟩,rfl⟩, ⟨i.val, ⟨x,i,rfl,rfl,h⟩,rfl⟩⟩
  · rintro ⟨⟨y,a,h⟩,⟨j,⟨x',j',ex,ej,h'⟩,l⟩⟩
    have e : Cell b j x := ⟨j',x',ej,ex,h'⟩
    have := g.touch a e (by omega) (by omega) (by omega) (by omega)
    exact this.2 ▸ a

end Kings


namespace Kings

variable {k : Nat} {b : Board (4*k)}

private def Left (b : Board (4*k)) (row : Nat) : Prop :=
  ∀ c, c+1 < 2*k → Uses b row (c+1) → Uses b row c

private theorem closed {row i j : Nat} (h : Left b row) (hi : i ≤ j) (hj : j < 2*k)
    (a : Uses b row j) : Uses b row i := by
  induction j with
  | zero => exact (show i = 0 by omega).symm ▸ a
  | succ j ih =>
    by_cases e : i = j+1
    · exact e.symm ▸ a
    exact ih (by omega) (by omega) (h j hj a)

/-- A line whose occupied pairs form an initial segment uses exactly
the first k pairs, since there are k kings in this line. -/
private theorem Good.prefix_iff (g : Good b) {row c : Nat} (h : Left b row)
    (hr : row < 4*k) (hc : c < 2*k) :
    Uses b row c ↔ c < k := by
  let r : Fin (4*k) := ⟨row,hr⟩
  constructor
  · intro a
    apply Classical.byContradiction
    intro he
    have sub : List.range (k+1) ⊆ used b r := by
      intro x hx
      rw [used_iff]
      rw [List.mem_range] at hx
      exact closed h (by omega) hc a
    have := packing List.nodup_range sub
    rw [g.used_length, List.length_range] at this
    omega
  · intro hck
    apply Classical.byContradiction
    intro he
    have sub : used b r ⊆ List.range c := by
      intro x hx
      apply List.mem_range.mpr
      apply Classical.byContradiction
      intro hcx
      exact he (closed h (by omega) (used_bound r x hx) ((used_iff r x).mp hx))
    have := packing (g.used_nodup r) sub
    rw [g.used_length, List.length_range] at this
    omega

private theorem Good.first (g : Good b) (l : Left b 0) (c : Nat) (hc : c < 2*k) :
    Bit b c ↔ c < k :=
  g.prefix_iff l (by omega) hc

private theorem Good.second (g : Good b) (l : Left b 1) (c : Nat) (hc : c < 2*k) :
    Bit b c ↔ ¬ c < k := by
  rw [← g.prefix_iff l (by omega) hc, g.alternate (i := 0) (by omega) hc]
  exact ⟨fun h e => e h, fun h => Classical.byContradiction h⟩

private theorem Good.incompatible (g : Good b) (hk : 0 < k) (l : Left b 0) (r : Left b 1) :
    False :=
  (g.second r 0 (by omega)).mp ((g.first l 0 (by omega)).mpr hk) hk

/-- A simultaneous change from odd to even in both parity sequences
would give two kings touching along a diagonal. -/
private theorem Good.first_direction (g : Good b) : Left b 0 ∨ Left (tr b) 0 := by
  apply Classical.or_iff_not_imp_left.mpr
  intro h i hi a
  apply Classical.byContradiction
  intro e
  apply h
  intro x hx u
  apply Classical.byContradiction
  intro v
  have p : Cell b (2*i+1) (2*x+1) := by
    rw [g.shape (by omega) (by omega)]
    rw [show (2*i+1)/2 = i by omega, show (2*x+1)/2 = x by omega]
    change (_ ↔ Uses b 0 x) ∧ (_ ↔ Uses (tr b) 0 i)
    simp only [v,e,iff_false]
    omega
  have q : Cell b (2*i+2) (2*x+2) := by
    rw [g.shape (by omega) (by omega)]
    rw [show (2*i+2)/2 = i+1 by omega, show (2*x+2)/2 = x+1 by omega]
    change (_ ↔ Uses b 0 (x+1)) ∧ (_ ↔ Uses (tr b) 0 (i+1))
    simp only [u,a,iff_true]
    omega
  have := g.touch p q (by omega) (by omega) (by omega) (by omega)
  omega

/-- The reverse simultaneous change gives contact on the other diagonal. -/
private theorem Good.second_direction (g : Good b) : Left b 1 ∨ Left (tr b) 1 := by
  apply Classical.or_iff_not_imp_left.mpr
  intro h i hi a
  apply Classical.byContradiction
  intro e
  apply h
  intro x hx u
  apply Classical.byContradiction
  intro v
  have ai : Bit (tr b) i := Classical.byContradiction
    (fun z => e ((g.flip.alternate (i := 0) (by omega) (by omega : i < 2*k)).mpr z))
  have bi : ¬ Bit (tr b) (i+1) := (g.flip.alternate (i := 0) (by omega) hi).mp a
  have ax : Bit b x := Classical.byContradiction
    (fun z => v ((g.alternate (i := 0) (by omega) (by omega : x < 2*k)).mpr z))
  have bx : ¬ Bit b (x+1) := (g.alternate (i := 0) (by omega) hx).mp u
  have p : Cell b (2*i+1) (2*x+2) := by
    rw [g.shape (by omega) (by omega)]
    rw [show (2*i+1)/2 = i by omega, show (2*x+2)/2 = x+1 by omega]
    simp only [bx,ai,iff_true,iff_false]
    omega
  have q : Cell b (2*i+2) (2*x+1) := by
    rw [g.shape (by omega) (by omega)]
    rw [show (2*i+2)/2 = i+1 by omega, show (2*x+1)/2 = x by omega]
    simp only [ax,bi,iff_true,iff_false]
    omega
  have := g.touch p q (by omega) (by omega) (by omega) (by omega)
  omega

end Kings


namespace Kings
variable {k : Nat} {b : Board (4*k)}

private theorem Good.identify (g : Good b) (h : Left b 1) (e : Left (tr b) 0) :
    b = boundaryBoard k := by
  funext i x
  apply Bool.eq_iff_iff.mpr
  have rel : b i x = true ↔ Cell b i.val x.val := by
    constructor
    · exact fun a => ⟨i,x,rfl,rfl,a⟩
    · rintro ⟨j,y,eq,eq',a⟩
      obtain rfl := Fin.ext eq
      obtain rfl := Fin.ext eq'
      exact a
  rw [rel, g.shape i.isLt x.isLt, g.second h _ (by omega), g.flip.first e _ (by omega)]
  simp only [boundaryBoard, decide_eq_true_eq, Boundary]
  omega

theorem boundary_classification (hk : 0 < k) (safe : Nonattacking b) (reg : Balanced b k) :
    b = boundaryBoard k ∨ b = tr (boundaryBoard k) := by
  have g : Good b := ⟨safe,reg⟩
  rcases g.first_direction with a|a <;> rcases g.second_direction with e|e
  · exact False.elim (g.incompatible hk a e)
  · exact Or.inr (congrArg tr (g.flip.identify e a))
  · exact Or.inl (g.identify e a)
  · exact False.elim (g.flip.incompatible hk a e)

/-- The boundary board and its transpose are different. -/
theorem boundary_distinct (hk : 0 < k) : boundaryBoard k ≠ tr (boundaryBoard k) := by
  let i : Fin (4*k) := ⟨0,by omega⟩
  let x : Fin (4*k) := ⟨1,by omega⟩
  intro eq
  have h := congrFun (congrFun eq i) x
  have a : boundaryBoard k i x = false := by
    simp [boundaryBoard, Boundary, i, x]
    omega
  have e : tr (boundaryBoard k) i x = true := by
    simp [tr, boundaryBoard, Boundary, i, x]
    omega
  rw [a,e] at h
  contradiction

/-- Exactly two balanced nonattacking placements exist on a board of side 4k. -/
theorem exactly_two (hk : 0 < k) :
    ∃ p q : Board (4*k), p ≠ q ∧ ∀ a : Board (4*k),
      (Nonattacking a ∧ Balanced a k) ↔ (a = p ∨ a = q) := by
  have g : Good (boundaryBoard k) := ⟨boundary_nonattacking k, boundary_balanced k⟩
  refine ⟨boundaryBoard k, tr (boundaryBoard k), boundary_distinct hk, ?_⟩
  intro a
  constructor
  · exact fun h => boundary_classification hk h.1 h.2
  · rintro (rfl | rfl)
    · exact ⟨g.safe, g.reg⟩
    · exact ⟨g.flip.safe, g.flip.reg⟩

#print axioms boundary_classification
#print axioms exactly_two
end Kings
