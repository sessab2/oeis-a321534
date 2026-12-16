import Std

/-!
# Row-restricted nonattacking kings, OEIS A390419

A row is a zero-based sequence of bits, zero outside the board.
Each row has k kings, with no prescribed column counts.

Two consecutive rows need at least 4k-1 columns. At widths 4k-1 and 4k,
each column pair has exactly one king in those rows. Its row alternates.
This gives a word at the smaller width and a word plus a walk at the larger.

AI-assisted proof, using only the standard library of Lean 4.24.0.
-/

namespace RowKings

abbrev Row := Nat → Nat
abbrev Board := Nat → Row

/-- Sum over the indices strictly below n. -/
def total : Nat → Row → Nat
  | 0, _ => 0
  | n+1, f => total n f + f n

variable {n m k r c : Nat} {f g : Row} {b : Board}

theorem total_congr (h : ∀ i < n, f i = g i) : total n f = total n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [total, h n (Nat.lt_succ_self _), ih (fun i hi => h i (by omega))]

theorem total_add (n : Nat) (f g : Row) :
    total n (fun i => f i + g i) = total n f + total n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total, ih]; omega

theorem total_le (h : ∀ i < n, f i ≤ 1) : total n f ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have := h n (Nat.lt_succ_self _)
    have := ih (fun i hi => h i (by omega))
    rw [total]
    omega

theorem total_sat (h : ∀ i < n, f i ≤ 1) (all : total n f = n) :
    ∀ i < n, f i = 1 := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    have h₁ := h n (Nat.lt_succ_self _)
    have h₂ : ∀ i < n, f i ≤ 1 := fun i hi => h i (by omega)
    have h₃ := total_le h₂
    rw [total] at all
    intro i hi
    by_cases hi' : i = n
    · subst i; omega
    exact ih h₂ (by omega) i (by omega)

theorem total_zero (n : Nat) : total n (fun _ => 0) = 0 := by
  induction n <;> simp_all [total]

theorem total_ones (n : Nat) : total n (fun _ => 1) = n := by
  induction n <;> simp_all [total]

theorem total_pairs (m : Nat) (f : Row) :
    total (2*m) f = total m (fun j => f (2*j) + f (2*j+1)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 2*(m+1) = 2*m+2 by omega]
    simp only [total, ih, Nat.add_assoc]

theorem total_mono (h : m ≤ n) (f : Row) : total m f ≤ total n f := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [total]; exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem total_prefix (h : m ≤ n) (f : Row) :
    total n (fun j => if j < m then f j else 0) = total m f := by
  induction h with
  | refl => exact total_congr (fun i hi => if_pos hi)
  | step h ih => rw [total, if_neg (Nat.not_lt.mpr h), Nat.add_zero, ih]

theorem total_less_iff (hi : f c = 1) :
    total c f < total m f ↔ c < m := by
  constructor
  · exact fun h => Nat.lt_of_not_ge fun le => Nat.not_le.mpr h (total_mono le f)
  intro h
  have e := total_mono (show c+1 ≤ m from h) f
  rw [total, hi] at e
  exact e

/-! ## Counting by bijection -/

/-- The count is witnessed by a duplicate-free enumeration containing
every solution and no nonsolution. -/
def HasCount {α : Type} (P : α → Prop) (a : Nat) : Prop :=
  ∃ xs : List α, xs.Nodup ∧ (∀ x, x ∈ xs ↔ P x) ∧ xs.length = a

private theorem bound {α : Type} {xs ys : List α}
    (nd : xs.Nodup) (sub : xs ⊆ ys) : xs.length ≤ ys.length := by
  classical
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp nd
    have hx : x ∈ ys := sub (by simp)
    have tail : xs ⊆ ys.erase x := by
      intro y hy
      have ne : y ≠ x := fun e => fresh (e ▸ hy)
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons.mpr (Or.inr hy)))
    have h := ih rest tail
    have pos := List.length_pos_of_mem hx
    rw [List.length_erase_of_mem hx] at h
    rw [List.length_cons]
    omega

theorem HasCount.unique {α : Type} {P : α → Prop} {a b : Nat}
    (one : HasCount P a) (two : HasCount P b) : a = b := by
  obtain ⟨xs, xd, hx, rfl⟩ := one
  obtain ⟨ys, yd, hy, rfl⟩ := two
  exact Nat.le_antisymm
    (bound xd (fun {x} h => (hy x).mpr ((hx x).mp h)))
    (bound yd (fun {x} h => (hx x).mpr ((hy x).mp h)))

private theorem map_unique {α β : Type} {xs : List α} {F : α → β}
    (nd : xs.Nodup) (inj : ∀ x ∈ xs, ∀ y ∈ xs, F x = F y → x = y) :
    (xs.map F).Nodup :=
  List.pairwise_map.mpr (nd.imp_of_mem fun hx hy ne eq => ne (inj _ hx _ hy eq))

/-- Writing in a position formerly equal to a fixed value preserves uniqueness.
We use this when appending a bit, a walk vertex, or a whole row. -/
private theorem write_nodup {α : Type} {xs : List (Nat → α)}
    (i : Nat) (value old : α) (nd : xs.Nodup) (off : ∀ x ∈ xs, x i = old) :
    (xs.map fun x j => if j = i then value else x j).Nodup := by
  apply map_unique nd
  intro x hx y hy eq
  funext j
  by_cases e : j = i
  · rw [e, off _ hx, off _ hy]
  simpa only [if_neg e] using congrFun eq j

/-- An injection missing a known element gives a strict inequality. -/
theorem HasCount.lt_of_missing {α β : Type} {P : α → Prop} {Q : β → Prop}
    (hp : HasCount P m) (hq : HasCount Q n) (F : α → β)
    (maps : ∀ x, P x → Q (F x))
    (inj : ∀ x y, P x → P y → F x = F y → x = y)
    {extra : β} (ok : Q extra) (miss : ∀ x, P x → F x ≠ extra) : m < n := by
  obtain ⟨xs, nd, hx, rfl⟩ := hp
  obtain ⟨ys, _, hy, rfl⟩ := hq
  have unique : (extra :: xs.map F).Nodup := by
    refine List.nodup_cons.mpr ⟨?_, map_unique nd ?_⟩
    · intro h
      obtain ⟨x, h, eq⟩ := List.mem_map.mp h
      exact miss x ((hx _).mp h) eq
    · exact fun x a y b => inj x y ((hx _).mp a) ((hx _).mp b)
  have sub : extra :: xs.map F ⊆ ys := by
    intro y h
    apply (hy y).mpr
    rcases List.mem_cons.mp h with rfl | elt
    · exact ok
    obtain ⟨x, a, rfl⟩ := List.mem_map.mp elt
    exact maps x ((hx _).mp a)
  simpa only [List.length_cons, List.length_map] using bound unique sub

theorem by_bijection {α β : Type} {P : α → Prop} {Q : β → Prop}
    (F : α → β) (G : β → α)
    (forward : ∀ x, P x → Q (F x) ∧ G (F x) = x)
    (backward : ∀ y, Q y → P (G y) ∧ F (G y) = y)
    (h : HasCount P n) : HasCount Q n := by
  obtain ⟨xs, nd, mem, rfl⟩ := h
  refine ⟨xs.map F, map_unique nd ?_, ?_, List.length_map _⟩
  · intro x a y b e
    rw [← (forward x ((mem x).mp a)).2, ← (forward y ((mem y).mp b)).2, e]
  intro y
  rw [List.mem_map]
  constructor
  · rintro ⟨x, a, rfl⟩
    exact (forward x ((mem x).mp a)).1
  · intro h
    exact ⟨G y, (mem _).mpr (backward y h).1, (backward y h).2⟩

/-! ## Binary words with exactly k ones -/

/-- The ordinary binomial coefficient, by Pascal recursion. -/
def binom : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _+1 => 0
  | m+1, 0 => binom m 0
  | m+1, k+1 => binom m (k+1) + binom m k

structure Word (m k : Nat) (w : Row) : Prop where
  bit : ∀ j, w j ≤ 1
  zero : ∀ j, m ≤ j → w j = 0
  sum : total m w = k

def setLast (m : Nat) (w : Row) : Row := fun j => if j = m then 1 else w j

def words : Nat → Nat → List Row
  | 0, 0 => [fun _ => 0]
  | 0, _+1 => []
  | m+1, 0 => words m 0
  | m+1, k+1 => words m (k+1) ++ (words m k).map (setLast m)

theorem words_length (m k : Nat) : (words m k).length = binom m k := by
  induction m generalizing k with
  | zero => cases k <;> rfl
  | succ m ih => cases k <;> simp only [words, binom, List.length_append,
      List.length_map, ih]

theorem Word.zero_step (h : Word m k f) : Word (m+1) k f :=
  ⟨h.bit, fun j hj => h.zero j (by omega), by
   rw [total, h.zero m (Nat.le_refl _), h.sum, Nat.add_zero]⟩

theorem Word.one_step (h : Word m k f) : Word (m+1) (k+1) (setLast m f) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j
    unfold setLast
    split
    · exact Nat.le_refl _
    exact h.bit j
  · intro j hj
    rw [setLast, if_neg (by omega), h.zero j (by omega)]
  · have eq : total m (setLast m f) = total m f :=
      total_congr (fun _ hi => if_neg (Nat.ne_of_lt hi))
    rw [total, eq, h.sum, setLast, if_pos rfl]

theorem Word.back_zero (h : Word (m+1) k f) (hm : f m = 0) : Word m k f := by
  refine ⟨h.bit, ?_, ?_⟩
  · intro j hj
    by_cases he : j = m
    · exact he ▸ hm
    exact h.zero j (by omega)
  · simpa only [total, hm, Nat.add_zero] using h.sum

theorem Word.back_one (h : Word (m+1) (k+1) f) (hm : f m = 1) :
    ∃ w, Word m k w ∧ setLast m w = f := by
  let w : Row := fun j => if j < m then f j else 0
  have e : total m w = total m f := total_congr (fun i hi => if_pos hi)
  refine ⟨w, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro j
    dsimp [w]
    split
    · exact h.bit _
    omega
  · intro j hj
    exact if_neg (by omega)
  · have hs := h.sum
    rw [total, hm] at hs
    omega
  · funext j
    unfold setLast
    by_cases he : j = m
    · simp [he, hm]
    rw [if_neg he]
    by_cases hj : j < m
    · exact if_pos hj
    exact (if_neg hj).trans (h.zero j (by omega)).symm

theorem words_mem : f ∈ words m k ↔ Word m k f := by
  induction m generalizing k f with
  | zero =>
    cases k with
    | zero =>
      rw [words, List.mem_singleton]
      constructor
      · rintro rfl
        exact ⟨fun _ => Nat.zero_le _, fun _ _ => rfl, rfl⟩
      · exact fun h => funext (fun j => h.zero _ (Nat.zero_le j))
    | succ k =>
      rw [words]
      constructor
      · intro h; cases h
      · intro h; have e := h.sum; rw [total] at e; omega
  | succ m ih =>
    cases k with
    | zero =>
      rw [words, ih]
      constructor
      · exact Word.zero_step
      · intro h
        have := h.sum
        rw [total] at this
        exact h.back_zero (by omega)
    | succ k =>
      rw [words, List.mem_append, List.mem_map, ih]
      constructor
      · rintro (h | ⟨w, hw, rfl⟩)
        · exact h.zero_step
        exact (ih.mp hw).one_step
      · intro h
        by_cases he : f m = 0
        · exact Or.inl (h.back_zero he)
        have := h.bit m
        obtain ⟨w, hw, eq⟩ := h.back_one (by omega)
        exact Or.inr ⟨w, ih.mpr hw, eq⟩

theorem words_nd (m k : Nat) : (words m k).Nodup := by
  induction m generalizing k with
  | zero => cases k <;> simp [words]
  | succ m ih =>
    cases k with
    | zero => exact ih _
    | succ k =>
      rw [words, List.nodup_append]
      refine ⟨ih _, write_nodup m 1 0 (ih _) ?_, ?_⟩
      · exact fun x hx => (words_mem.mp hx).zero _ (Nat.le_refl _)
      · intro x hx y hy
        obtain ⟨w, _, rfl⟩ := List.mem_map.mp hy
        intro e
        have eq := congrFun e m
        simp [(words_mem.mp hx).zero m (Nat.le_refl _), setLast] at eq

theorem words_count (m k : Nat) : HasCount (Word m k) (binom m k) :=
  ⟨words m k, words_nd _ _, fun _ => words_mem, words_length _ _⟩

/-! ## Adjacent rows and column pairs -/

/-- A board has k occupied squares in every row of [0,n) and no marks
outside the square. Any two kings in a common 2 by 2 block attack. -/
structure Legal (n k : Nat) (b : Board) : Prop where
  row : ∀ i < n, Word n k (b i)
  outside : ∀ i, n ≤ i → ∀ j, b i j = 0
  safe : ∀ i j, b i j + b i (j+1) + b (i+1) j + b (i+1) (j+1) ≤ 1

/-- It is enough to check pairs of rows inside the board. -/
theorem legal_of_inside (hn : 2 ≤ n) (rows : ∀ i < n, Word n k (b i))
    (off : ∀ i, n ≤ i → ∀ j, b i j = 0)
    (adj : ∀ i, i+1 < n → ∀ j, b i j + b i (j+1) + b (i+1) j + b (i+1) (j+1) ≤ 1) :
    Legal n k b := by
  refine ⟨rows, off, ?_⟩
  intro i j
  by_cases hi : i+1 < n
  · exact adj _ hi _
  rw [off (i+1) (by omega), off (i+1) (by omega)]
  by_cases he : n ≤ i
  · rw [off _ he, off _ he]
    omega
  have := adj (i-1) (by omega) j
  rw [show i-1+1 = i by omega] at this
  omega

def pair (b : Board) (i j : Nat) : Nat := b i (2*j) + b i (2*j+1)

/-- Pair the columns, padding an odd width with one empty column. -/
private theorem pair_sum (h : Legal n k b) (hr : r < n)
    (lo : n ≤ 2*m) (hi : 2*m ≤ n+1) : total m (pair b r) = k := by
  unfold pair
  rw [← total_pairs]
  have row := h.row r hr
  by_cases even : 2*m = n
  · rw [even, row.sum]
  rw [show 2*m = n+1 by omega, total, row.zero n (Nat.le_refl _), row.sum, Nat.add_zero]

private theorem pair_cap (h : Legal n k b) (i j : Nat) :
    pair b i j + pair b (i+1) j ≤ 1 := by
  unfold pair
  rw [← Nat.add_assoc]
  exact h.safe i (2*j)

/-- Two adjacent rows require at least 4k-1 columns. -/
theorem narrow_bound (hn : 2 ≤ n) (h : Legal n k b) : 4*k-1 ≤ n := by
  let p := (n+1)/2
  have add (i : Nat) (hi : i < n) : total p (pair b i) = k :=
    pair_sum h hi (by unfold p; omega) (by unfold p; omega)
  have upper : total p (fun j => pair b 0 j + pair b 1 j) ≤ p :=
    total_le (fun j _ => pair_cap h 0 j)
  rw [total_add _ (pair b 0) (pair b 1), add 0 (by omega), add 1 (by omega)] at upper
  unfold p at upper
  omega

structure Tight (n k : Nat) : Prop where
  pos : 0 < k
  low : 4*k-1 ≤ n
  high : n ≤ 4*k

private theorem tight_narrow (hk : 0 < k) : Tight (4*k-1) k := ⟨hk, by omega, by omega⟩
private theorem tight_wide (hk : 0 < k) : Tight (4*k) k := ⟨hk, by omega, by omega⟩

theorem Tight.padded (t : Tight n k) (h : Legal n k b) (hi : r < n) :
    total (2*k) (pair b r) = k := by
  have := t.low
  have := t.high
  exact pair_sum h hi (by omega) (by omega)

/-- If the two rows fill every pair on average, they fill each pair exactly. -/
theorem Tight.block (t : Tight n k) (h : Legal n k b) (hr : r+1 < n) (hc : c < 2*k) :
    pair b r c + pair b (r+1) c = 1 := by
  have full : total (2*k) (fun j => pair b r j + pair b (r+1) j) = 2*k := by
    rw [total_add _ (pair b r) (pair b (r+1)), t.padded h (by omega), t.padded h hr]
    omega
  exact total_sat (fun j _ => pair_cap h r j) full c hc

def initial (b : Board) (j : Nat) : Nat := pair b 0 j

theorem Tight.initial_word (t : Tight n k) (h : Legal n k b) :
    Word (2*k) k (initial b) := by
  have := t.pos
  have := t.low
  have := t.high
  have hn : 0 < n := by omega
  refine ⟨?_, ?_, t.padded h hn⟩
  · intro j
    have := h.safe 0 (2*j)
    unfold initial pair
    omega
  · intro j hj
    have row := h.row 0 hn
    unfold initial pair
    rw [row.zero _ (by omega), row.zero _ (by omega)]

def owner (w : Row) (r j : Nat) : Nat :=
  if r%2 = 0 then w j else 1 - w j

theorem owner_step (hw : Word (2*k) k f) (i j : Nat) :
    owner f i j + owner f (i+1) j = 1 := by
  have := hw.bit j
  unfold owner
  split <;> split <;> omega

theorem owner_bit (hw : Word (2*k) k f) (i j : Nat) :
    owner f i j ≤ 1 := by
  have := owner_step hw i j
  omega

theorem owner_size (hw : Word (2*k) k f) (i : Nat) :
    total (2*k) (owner f i) = k := by
  by_cases even : i%2 = 0
  · have e : owner f i = f := by funext j; simp [owner, even]
    rw [e, hw.sum]
  have eq : total (2*k) (fun j => f j + owner f i j) = total (2*k) (fun _ => 1) := by
    apply total_congr
    intro j _
    have := hw.bit j
    simp only [owner, if_neg even]
    omega
  rw [total_add _ f (owner f i), hw.sum, total_ones] at eq
  omega

theorem Tight.alternate (t : Tight n k) (h : Legal n k b) (hr : r < n) (hc : c < 2*k) :
    pair b r c = owner (initial b) r c := by
  induction r with
  | zero => simp [owner, initial]
  | succ r ih =>
    have := ih (by omega)
    have := t.block h hr hc
    have := owner_step (t.initial_word h) r c
    omega

/-- In a pair of neighboring rows, the king of block j sits on its left
square or on its right square. -/
def left (b : Board) (i j : Nat) := b i (2*j) + b (i+1) (2*j)
def right (b : Board) (i j : Nat) := b i (2*j+1) + b (i+1) (2*j+1)

theorem Tight.lr (t : Tight n k) (h : Legal n k b) (hr : r+1 < n) (hc : c < 2*k) :
    left b r c + right b r c = 1 := by
  have eq := t.block h hr hc
  unfold pair at eq
  unfold left right
  omega

/-- A right choice followed by a left choice would put two kings side by side. -/
theorem Tight.order (t : Tight n k) (h : Legal n k b) (hr : r+1 < n)
    (i j : Nat) (hi : i ≤ j) (hj : j < 2*k) : left b r j ≤ left b r i := by
  induction hi with
  | refl => exact Nat.le_refl _
  | @step j _ ih =>
    have h₁ := ih (by omega)
    have h₂ := t.lr h hr (show j < 2*k by omega)
    have h₃ := h.safe r (2*j+1)
    rw [show 2*j+1+1 = 2*j.succ by omega] at h₃
    unfold left right at *
    omega

private theorem cut_exists (hf : ∀ i < m, f i ≤ 1)
    (ho : ∀ i j, i ≤ j → j < m → f j ≤ f i) :
    ∃ l ≤ m, ∀ i < m, f i = if i < l then 1 else 0 := by
  induction m with
  | zero => exact ⟨0, Nat.le_refl _, fun i hi => by omega⟩
  | succ m ih =>
    by_cases ef : f m = 0
    · obtain ⟨l, hl, h⟩ := ih (fun j hj => hf j (by omega))
        (fun i j hij hj => ho i j hij (by omega))
      refine ⟨l, by omega, ?_⟩
      intro i hi
      by_cases e : i = m
      · rw [e, ef, if_neg (by omega)]
      exact h _ (by omega)
    refine ⟨m+1, Nat.le_refl _, ?_⟩
    intro i hi
    have := hf i hi
    have := ho i m (by omega) (by omega)
    rw [if_pos hi]
    omega

/-- Row r chooses the left squares in its occupied blocks before l. -/
def Split (m : Nat) (b : Board) (r l : Nat) : Prop :=
  ∀ j < m, b r (2*j) = if j < l then pair b r j else 0

theorem Tight.threshold (t : Tight n k) (h : Legal n k b) (hr : r+1 < n) :
    ∃ l ≤ 2*k, Split (2*k) b r l ∧ Split (2*k) b (r+1) l := by
  have hf : ∀ i < 2*k, left b r i ≤ 1 := fun i hi => by
    have := t.lr h hr hi; omega
  obtain ⟨l, hl, cut⟩ := cut_exists hf (t.order h hr)
  refine ⟨l, hl, ?_, ?_⟩ <;> intro j hj <;>
    have co := cut j hj <;> have aa := t.lr h hr hj <;>
    unfold left right pair at * <;> split <;> split at co <;> omega

/-- A property proved for both members of each adjacent pair holds at every row. -/
private theorem row_of_pairs {P : Nat → Prop} (hn : 2 ≤ n) (hr : r < n)
    (both : ∀ i, i+1 < n → P i ∧ P (i+1)) : P r := by
  by_cases next : r+1 < n
  · exact (both r next).1
  have eq : r-1+1 = r := by omega
  exact eq ▸ (both (r-1) (by omega)).2

theorem Tight.rows (t : Tight n k) (h : Legal n k b) (hr : r < n) :
    ∃ l ≤ 2*k, Split (2*k) b r l := by
  have := t.low
  have := t.pos
  apply row_of_pairs (P := fun i => ∃ l ≤ 2*k, Split (2*k) b i l) (by omega) hr
  intro i hi
  obtain ⟨l, hl, a, b⟩ := t.threshold h hi
  exact ⟨⟨l, hl, a⟩, ⟨l, hl, b⟩⟩

theorem Tight.legal_of_blocks (t : Tight n k) (hw : Word (2*k) k f)
    (off : ∀ i j, n ≤ i ∨ n ≤ j → b i j = 0)
    (own : ∀ i < n, ∀ j < 2*k, pair b i j = owner f i j)
    (cuts : ∀ i, i+1 < n → ∃ l ≤ 2*k, Split (2*k) b i l ∧ Split (2*k) b (i+1) l) :
    Legal n k b := by
  have := t.low
  have := t.high
  have := t.pos
  refine legal_of_inside (by omega) ?_ (fun i hi j => off i j (Or.inl hi)) ?_
  · intro i hi
    refine ⟨?_, fun j hj => off i j (Or.inr hj), ?_⟩
    · intro j
      by_cases hj : j < n
      · have p : pair b i (j/2) ≤ 1 := by
          rw [own i hi _ (by omega)]
          exact owner_bit hw _ _
        unfold pair at p
        rcases show j = 2*(j/2) ∨ j = 2*(j/2)+1 by omega with e | e <;> rw [e] <;> omega
      rw [off i j (Or.inr (by omega))]
      omega
    · have pad : total (2*(2*k)) (b i) = k := by
        rw [total_pairs]
        exact (total_congr (own i hi)).trans (owner_size hw i)
      by_cases eq : n = 2*(2*k)
      · rw [eq]; exact pad
      rw [show 2*(2*k) = n+1 by omega, total, off i n (Or.inr (Nat.le_refl _)),
        Nat.add_zero] at pad
      exact pad
  -- A 2 × 2 window either is a block or straddles two consecutive blocks.
  intro i hi x
  have small : i < n := by omega
  have blocks (j : Nat) : pair b i j + pair b (i+1) j ≤ 1 := by
    by_cases hj : j < 2*k
    · rw [own i small j hj, own (i+1) hi j hj, owner_step hw]; omega
    unfold pair
    rw [off _ _ (Or.inr (by omega)), off _ _ (Or.inr (by omega)),
      off _ _ (Or.inr (by omega)), off _ _ (Or.inr (by omega))]
    omega
  rcases show x = 2*(x/2) ∨ x = 2*(x/2)+1 by omega with e|e
  · have := blocks (x/2)
    unfold pair at this
    rw [e]
    omega
  let j := x/2
  have he : x = 2*j+1 := e
  rw [he, show 2*j+1+1 = 2*(j+1) by omega]
  have hb := blocks j
  have hc := blocks (j+1)
  unfold pair at hb hc
  by_cases hj : j+1 < 2*k
  · obtain ⟨l, _, a, d⟩ := cuts i hi
    by_cases hcut : j < l
    · have a' := a j (by omega)
      have d' := d j (by omega)
      rw [if_pos hcut] at a' d'
      unfold pair at a' d'
      omega
    have a' := a _ hj
    have d' := d _ hj
    rw [if_neg (by omega)] at a' d'
    omega
  rw [off i (2*(j+1)) (Or.inr (by omega)), off (i+1) (2*(j+1)) (Or.inr (by omega))]
  omega

/-! ## The narrow board has one solution for each word -/

def narrow (k : Nat) (w : Row) : Board := fun i j =>
  if i < 4*k-1 ∧ j < 4*k-1 ∧ j%2 = 0 then owner w i (j/2) else 0

theorem narrow_values (hi : r < 4*k-1) (hj : c < 2*k) (w : Row) :
    narrow k w r (2*c) = owner w r c ∧ narrow k w r (2*c+1) = 0 := by
  unfold narrow
  rw [if_pos (by omega), if_neg (by omega), show 2*c/2 = c by omega]
  exact ⟨rfl,rfl⟩

theorem narrow_legal (hk : 0 < k) (hw : Word (2*k) k f) :
    Legal (4*k-1) k (narrow k f) := by
  have t := tight_narrow hk
  have cut (i : Nat) (hi : i < 4*k-1) : Split (2*k) (narrow k f) i (2*k) := by
    intro j hj
    unfold pair
    rw [if_pos hj, (narrow_values hi hj f).2, Nat.add_zero]
  refine t.legal_of_blocks hw ?_ ?_ ?_
  · intro i j e
    exact if_neg (by omega)
  · intro i hi j hj
    unfold pair
    rw [(narrow_values hi hj f).1, (narrow_values hi hj f).2, Nat.add_zero]
  · intro i hi
    exact ⟨2*k, Nat.le_refl _, cut i (by omega), cut (i+1) hi⟩

theorem narrow_initial (hk : 0 < k) (hw : Word (2*k) k f) :
    initial (narrow k f) = f := by
  have h := narrow_legal hk hw
  have t := tight_narrow hk
  funext j
  by_cases hj : j < 2*k
  · obtain ⟨l,r⟩ := narrow_values (show 0 < 4*k-1 by omega) hj f
    simp [initial, pair, l, r, owner]
  rw [(t.initial_word h).zero j (by omega), hw.zero j (by omega)]

theorem narrow_forced (hk : 0 < k) (h : Legal (4*k-1) k b) (hi : r < 4*k-1) (hj : c < 2*k) :
    b r (2*c) = owner (initial b) r c ∧ b r (2*c+1) = 0 := by
  have t := tight_narrow hk
  have head (i : Nat) (ha : i+1 < 4*k-1) : right b i c = 0 := by
    -- The last pair has no right square. Every earlier pair must also use its left.
    let j := 2*k-1
    have clip : 2*j+1 = 4*k-1 := by unfold j; omega
    have edge := t.lr h ha (show j < 2*k by unfold j; omega)
    have z : right b i j = 0 := by
      unfold right
      rw [clip, (h.row i (by omega)).zero _ (Nat.le_refl _),
          (h.row (i+1) ha).zero _ (Nat.le_refl _)]
    have := t.order h ha c j (by unfold j; omega) (by unfold j; omega)
    have := t.lr h ha hj
    omega
  have zero : b r (2*c+1) = 0 := by
    apply row_of_pairs (P := fun i => b i (2*c+1) = 0) (by omega) hi
    intro i ha
    have := head i ha
    unfold right at this
    exact Nat.add_eq_zero_iff.mp this
  have own := t.alternate h hi hj
  unfold pair at own
  exact ⟨by omega, zero⟩

theorem narrow_recover (hk : 0 < k) (h : Legal (4*k-1) k b) :
    narrow k (initial b) = b := by
  funext i j
  by_cases hi : i < 4*k-1
  · by_cases hj : j < 4*k-1
    · have le : j/2 < 2*k := by omega
      have z := narrow_values hi le (initial b)
      have y := narrow_forced hk h hi le
      rcases show j = 2*(j/2) ∨ j = 2*(j/2)+1 by omega with e|e
      · rw [e, z.1, y.1]
      rw [e, z.2, y.2]
    rw [(h.row i hi).zero j (by omega)]
    exact if_neg (by omega)
  rw [h.outside i (by omega) j]
  exact if_neg (by omega)

/-- Exactly binom(2k,k) legal boards have the minimum width. -/
theorem narrow_count (hk : 0 < k) :
    HasCount (Legal (4*k-1) k) (binom (2*k) k) := by
  have t := tight_narrow hk
  exact by_bijection (narrow k) initial
    (fun _ hw => ⟨narrow_legal hk hw, narrow_initial hk hw⟩)
    (fun _ h => ⟨t.initial_word h, narrow_recover hk h⟩) (words_count _ _)
#print axioms narrow_bound
#print axioms narrow_count

/-! ## One more column

A step of the walk is permitted if the indicated pair of vertex indices
is given by the counts of each letter in a common prefix of the word.
A row chooses the left square exactly in the first p(i) blocks it owns.
-/

/-- Prefix length l has rank w i l letters owned by row i. -/
def rank (w : Row) (i l : Nat) : Nat := total l (owner w i)

def connected (k : Nat) (w : Row) (i a b : Nat) : Bool :=
  (List.range (2*k+1)).any fun l => rank w i l == a && rank w (i+1) l == b

theorem connected_spec (w : Row) (i a z : Nat) :
    connected k w i a z = true ↔
      ∃ l ≤ 2*k, rank w i l = a ∧ rank w (i+1) l = z := by
  simp only [connected, List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq,
    Nat.lt_succ_iff]

/-- A length-m walk starts at vertex p 0 on the even (zero-based) side.
Off-walk entries are zero, so a walk has a unique function representation. -/
structure Walk (k : Nat) (w : Row) (m : Nat) (p : Row) : Prop where
  vertex : ∀ i ≤ m, p i ≤ k
  stop : ∀ i, m < i → p i = 0
  edge : ∀ i < m, connected k w i (p i) (p (i+1)) = true

def vertex (k : Nat) (b : Board) (i : Nat) :=
  total (2*k) (fun j => b i (2*j))

theorem vertex_eq (hk : 0 < k) (h : Legal (4*k) k b)
    (hi : r < 4*k) (hl : m ≤ 2*k) (hc : Split (2*k) b r m) :
    rank (initial b) r m = vertex k b r := by
  have t := tight_wide hk
  unfold rank vertex
  rw [← total_prefix hl (owner (initial b) r)]
  apply total_congr
  intro j hj
  rw [hc j hj, t.alternate h hi hj]

theorem board_walk (hk : 0 < k) (h : Legal (4*k) k b) :
    Walk k (initial b) (4*k-1) (vertex k b) := by
  have t := tight_wide hk
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨l, hl, cut⟩ := t.rows h (show i < 4*k by omega)
    rw [← vertex_eq hk h (by omega) hl cut]
    unfold rank
    exact Nat.le_trans (total_mono hl _) (Nat.le_of_eq (owner_size (t.initial_word h) i))
  · intro i hi
    unfold vertex
    exact (total_congr (fun j _ => h.outside i (by omega) (2*j))).trans (total_zero _)
  · intro i hi
    obtain ⟨l, hl, cut, cut'⟩ := t.threshold h (show i+1 < 4*k by omega)
    exact (connected_spec _ _ _ _).mpr
      ⟨l, hl, vertex_eq hk h (by omega) hl cut, vertex_eq hk h (by omega) hl cut'⟩

def display (k : Nat) (w p : Row) : Board := fun i x =>
  if i < 4*k ∧ x < 4*k then
    if (x%2 = 0 ↔ rank w i (x/2) < p i) then owner w i (x/2) else 0
  else 0

theorem display_off (w p : Row) (i j : Nat) (h : 4*k ≤ i ∨ 4*k ≤ j) :
    display k w p i j = 0 := by
  unfold display
  rw [if_neg (by omega)]

theorem display_pair (hi : r < 4*k) (hj : c < 2*k) (w p : Row) :
    pair (display k w p) r c = owner w r c := by
  unfold pair display
  rw [if_pos (by omega : r < 4*k ∧ 2*c < 4*k),
      if_pos (by omega : r < 4*k ∧ 2*c+1 < 4*k),
      show 2*c/2 = c by omega, show (2*c+1)/2 = c by omega]
  split <;> split <;> omega

theorem display_left (hi : r < 4*k) (hj : c < 2*k) (w p : Row) :
    display k w p r (2*c) = if rank w r c < p r then owner w r c else 0 := by
  unfold display
  rw [if_pos (by omega : r < 4*k ∧ 2*c < 4*k), show 2*c/2 = c by omega]
  simp only [show 2*c%2 = 0 by omega, true_iff]

theorem display_split {p : Row} (hw : Word (2*k) k f) (hi : r < 4*k)
    (eq : rank f r m = p r) : Split (2*k) (display k f p) r m := by
  intro j hj
  rw [display_left hi hj, display_pair hi hj, ← eq]
  by_cases bit : owner f r j = 0
  · simp [bit]
  have := owner_bit hw r j
  simp only [rank, total_less_iff (show owner f r j = 1 by omega)]

theorem display_legal {p : Row} (hk : 0 < k) (hw : Word (2*k) k f)
    (hp : Walk k f (4*k-1) p) : Legal (4*k) k (display k f p) := by
  have t := tight_wide hk
  refine t.legal_of_blocks hw (display_off f p) (fun _ hi _ hj => display_pair hi hj _ _) ?_
  intro i hi
  obtain ⟨l, hl, a, z⟩ := (connected_spec _ _ _ _).mp (hp.edge i (by omega))
  exact ⟨l, hl, display_split hw (by omega) a, display_split hw hi z⟩

theorem display_initial (hk : 0 < k) (hw : Word (2*k) k f) (p : Row) :
    initial (display k f p) = f := by
  funext j
  by_cases hj : j < 2*k
  · unfold initial
    rw [display_pair (by omega) hj]
    simp [owner]
  unfold initial pair
  rw [display_off _ _ _ _ (Or.inr (by omega)), display_off _ _ _ _ (Or.inr (by omega)),
      hw.zero j (by omega)]

theorem display_vertex {p : Row} (hk : 0 < k) (hw : Word (2*k) k f)
    (hp : Walk k f (4*k-1) p) :
    vertex k (display k f p) = p := by
  let y := display k f p
  have h := display_legal hk hw hp
  have init := display_initial hk hw p
  have atCut (i : Nat) (hi : i < 4*k) (l : Nat) (hl : l ≤ 2*k) (e : rank f i l = p i) :
      vertex k y i = p i := by
    have eq := vertex_eq hk h hi hl (display_split hw hi e)
    rw [init, e] at eq
    exact eq.symm
  funext i
  by_cases hi : i < 4*k
  · apply row_of_pairs (P := fun j => vertex k y j = p j) (by omega) hi
    intro j hj
    obtain ⟨l, hl, a, b⟩ := (connected_spec _ _ _ _).mp (hp.edge j (by omega))
    exact ⟨atCut j (by omega) l hl a, atCut (j+1) hj l hl b⟩
  rw [(board_walk hk h).stop i (by omega), hp.stop i (by omega)]

theorem display_recover (hk : 0 < k) (h : Legal (4*k) k b) :
    display k (initial b) (vertex k b) = b := by
  have t := tight_wide hk
  let y := display k (initial b) (vertex k b)
  funext i x
  by_cases hi : i < 4*k
  · by_cases hx : x < 4*k
    · have hj : x/2 < 2*k := by omega
      obtain ⟨l, hl, cut⟩ := t.rows h hi
      have eq := vertex_eq hk h hi hl cut
      have cut' := display_split (t.initial_word h) hi eq
      have pair_eq : pair y i (x/2) = pair b i (x/2) :=
        (display_pair hi hj _ _).trans (t.alternate h hi hj).symm
      have first : y i (2*(x/2)) = b i (2*(x/2)) := by
        rw [cut _ hj, ← pair_eq]
        exact cut' _ hj
      unfold pair at pair_eq
      change y i x = b i x
      rcases show x = 2*(x/2) ∨ x = 2*(x/2)+1 by omega with e|e <;> rw [e] <;> omega
    rw [display_off _ _ _ _ (Or.inr (by omega)), (h.row i hi).zero _ (by omega)]
  rw [display_off _ _ _ _ (Or.inl (by omega)), h.outside i (by omega) x]

/-! ## Counting walks by their last vertex -/

def assign (i a : Nat) (p : Row) : Row := fun j => if j = i then a else p j

theorem assign_undo (p : Row) (i z : Nat) :
    assign i (p i) (assign i z p) = p := by
  funext j
  by_cases eq : j = i <;> simp [assign, eq]

theorem walk_succ {p : Row} (i : Nat) :
    Walk k f (i+1) p ↔
      Walk k f i (assign (i+1) 0 p) ∧ p (i+1) ≤ k ∧
      connected k f i (p i) (p (i+1)) = true := by
  constructor
  · intro h
    refine ⟨⟨?_, ?_, ?_⟩, h.vertex _ (Nat.le_refl _), h.edge _ (Nat.lt_succ_self _)⟩
    · intro j hj
      rw [assign, if_neg (by omega)]
      exact h.vertex j (by omega)
    · intro j hj
      unfold assign
      split
      · rfl
      exact h.stop j (by omega)
    · intro j hj
      unfold assign
      rw [if_neg (by omega), if_neg (by omega)]
      exact h.edge j (by omega)
  rintro ⟨h, le, last⟩
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    by_cases e : j = i+1
    · exact e ▸ le
    have z := h.vertex j (by omega)
    rw [assign, if_neg e] at z
    exact z
  · intro j hj
    have z := h.stop j (by omega)
    rw [assign, if_neg (by omega)] at z
    exact z
  · intro j hj
    by_cases e : j = i
    · rw [e]; exact last
    have z := h.edge j (by omega)
    unfold assign at z
    rw [if_neg (by omega), if_neg (by omega)] at z
    exact z

private theorem flat_unique {α β : Type} {xs : List α} {F : α → List β}
    (G : β → α) (nd : xs.Nodup) (each : ∀ x ∈ xs, (F x).Nodup)
    (owner : ∀ x ∈ xs, ∀ y ∈ F x, G y = x) :
    (xs.flatMap F).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp nd
    rw [List.flatMap_cons, List.nodup_append]
    have sub {x} (hx : x ∈ xs) : x ∈ a::xs := List.mem_cons.mpr (Or.inr hx)
    refine ⟨each _ (by simp),
      ih rest (fun _ h => each _ (sub h)) (fun _ h => owner _ (sub h)), ?_⟩
    intro x hx y hy e
    obtain ⟨u, hu, hv⟩ := List.mem_flatMap.mp hy
    have eq : u = a := by
      rw [← owner u (sub hu) y hv, ← owner a (by simp) x hx, e]
    exact fresh (eq ▸ hu)

/-- The walks ending in a specified vertex b after i steps. -/
def endings (k : Nat) (w : Row) : Nat → Nat → List Row
  | 0, b => [assign 0 b (fun _ => 0)]
  | i+1, b =>
    ((List.range (k+1)).flatMap fun a =>
      if connected k w i a b then endings k w i a else []).map (assign (i+1) b)

theorem endings_mem (k : Nat) (w : Row) (m z : Nat) (hz : z ≤ k) (p : Row) :
    p ∈ endings k w m z ↔ Walk k w m p ∧ p m = z := by
  induction m generalizing z p with
  | zero =>
    rw [endings, List.mem_singleton]
    constructor
    · rintro rfl
      refine ⟨⟨?_, ?_, ?_⟩, by simp [assign]⟩
      · intro j hj
        rw [show j = 0 by omega, assign, if_pos rfl]
        exact hz
      · intro j hj
        exact if_neg (by omega)
      · intro i hi; omega
    · rintro ⟨h, e⟩
      funext j
      by_cases eq : j = 0
      · simp [assign, eq, e]
      rw [h.stop _ (by omega), assign, if_neg eq]
  | succ i ih =>
    rw [endings, List.mem_map, walk_succ]
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨a, ha, hq⟩ := List.mem_flatMap.mp hq
      have le : a ≤ k := Nat.lt_succ_iff.mp (List.mem_range.mp ha)
      split at hq
      next hc =>
        obtain ⟨good, em⟩ := (ih a le q).mp hq
        have zero := good.stop (i+1) (Nat.lt_succ_self _)
        have e : assign (i+1) 0 (assign (i+1) z q) = q := by
          rw [← zero, assign_undo]
        rw [e]
        refine ⟨⟨good, ?_, ?_⟩, ?_⟩ <;> simp [assign, em, hz, hc]
      next => cases hq
    · rintro ⟨⟨h, _, e⟩, rfl⟩
      let q := assign (i+1) 0 p
      have eq : q i = p i := by simp [q, assign]
      have le : p i ≤ k := eq ▸ h.vertex i (Nat.le_refl _)
      refine ⟨q, List.mem_flatMap.mpr ⟨p i, List.mem_range.mpr (by omega), ?_⟩,
        assign_undo _ _ _⟩
      rw [if_pos e]
      exact (ih (p i) le q).mpr ⟨h, eq⟩

theorem endings_nd (k : Nat) (w : Row) (m z : Nat) :
    (endings k w m z).Nodup := by
  induction m generalizing z with
  | zero => simp [endings]
  | succ i ih =>
    let F := fun a => if connected k w i a z then endings k w i a else []
    have sub (a : Nat) (ha : a ∈ List.range (k+1)) (x : Row) (hx : x ∈ F a) :
        Walk k w i x ∧ x i = a := by
      unfold F at hx
      split at hx
      · exact (endings_mem k w i a (Nat.lt_succ_iff.mp (List.mem_range.mp ha)) x).mp hx
      cases hx
    have preND : ((List.range (k+1)).flatMap F).Nodup := by
      apply flat_unique (fun x => x i) List.nodup_range
      · intro a _
        unfold F
        split
        · exact ih _
        simp
      exact fun a ha x hx => (sub a ha x hx).2
    have off (x : Row) (hx : x ∈ (List.range (k+1)).flatMap F) : x (i+1) = 0 := by
      obtain ⟨a, ha, hx⟩ := List.mem_flatMap.mp hx
      exact (sub a ha x hx).1.stop _ (by omega)
    rw [endings]
    exact write_nodup (i+1) z 0 preND off

def walks (k : Nat) (w : Row) (m : Nat) : List Row :=
  (List.range (k+1)).flatMap (endings k w m)

theorem walks_mem (k : Nat) (w : Row) (m : Nat) (p : Row) :
    p ∈ walks k w m ↔ Walk k w m p := by
  rw [walks, List.mem_flatMap]
  constructor
  · rintro ⟨z, hz, e⟩
    exact ((endings_mem k w m z (Nat.lt_succ_iff.mp (List.mem_range.mp hz)) p).mp e).1
  intro h
  have le := h.vertex m (Nat.le_refl _)
  exact ⟨p m, List.mem_range.mpr (Nat.lt_succ_iff.mpr le), (endings_mem _ _ _ _ le _).mpr ⟨h,rfl⟩⟩

theorem walks_nd (k : Nat) (w : Row) (m : Nat) : (walks k w m).Nodup := by
  unfold walks
  apply flat_unique (fun x => x m) List.nodup_range (fun a _ => endings_nd _ _ _ a)
  intro z hz p hp
  exact ((endings_mem k w m z (Nat.lt_succ_iff.mp (List.mem_range.mp hz)) p).mp hp).2

/-! ## Matrix formula

Vectors and matrices have entries indexed by the natural numbers.
Products sum only over 0,...,k. The alternating transition matrices
are exactly P and its transpose. -/

abbrev Matrix := Nat → Nat → Nat

def P (k : Nat) (w : Row) : Matrix := fun i j =>
  if connected k w 0 i j then 1 else 0

def transpose (A : Matrix) : Matrix := fun i j => A j i

def mul (k : Nat) (v : Row) (A : Matrix) : Row := fun j =>
  ((List.range (k+1)).map (fun i => v i * A i j)).sum

def ones : Row := fun _ => 1

def dotOnes (k : Nat) (v : Row) : Nat := ((List.range (k+1)).map v).sum

def step (k : Nat) (w : Row) (i : Nat) : Matrix :=
  if i % 2 = 0 then P k w else transpose (P k w)

theorem rank_parity (w : Row) (i j : Nat) (h : i%2 = j%2) :
    rank w i = rank w j := by
  have e : owner w i = owner w j := by
    funext c
    simp only [owner, h]
  funext l
  simp only [rank, e]

theorem step_eq (k : Nat) (w : Row) (i a z : Nat) :
    step k w i a z = if connected k w i a z then 1 else 0 := by
  unfold step P transpose
  split
  next e =>
    have same : connected k w i a z = connected k w 0 a z := by
      apply Bool.eq_iff_iff.mpr
      rw [connected_spec, connected_spec, rank_parity w i 0 (by omega),
          rank_parity w (i+1) 1 (by omega)]
    rw [same]
  next e =>
    have swap : connected k w i a z = connected k w 0 z a := by
      apply Bool.eq_iff_iff.mpr
      rw [connected_spec, connected_spec, rank_parity w i 1 (by omega),
          rank_parity w (i+1) 0 (by omega)]
      constructor <;> rintro ⟨l, hl, a, b⟩ <;> exact ⟨l, hl, b, a⟩
    rw [swap]

def vector (k : Nat) (w : Row) : Nat → Row
  | 0 => ones
  | i+1 => mul k (vector k w i) (step k w i)

theorem endings_length (k : Nat) (w : Row) (m z : Nat) :
    (endings k w m z).length = vector k w m z := by
  induction m generalizing z with
  | zero => rfl
  | succ i ih =>
    rw [endings, List.length_map, List.length_flatMap, vector, mul]
    apply congrArg List.sum
    apply List.map_congr_left
    intro a _
    simp only [step_eq]
    split <;> simp [ih]

theorem walks_length (k : Nat) (w : Row) (m : Nat) :
    (walks k w m).length = dotOnes k (vector k w m) := by
  simp only [walks, List.length_flatMap, endings_length, dotOnes]

/-- Row vector 1ᵀ(PPᵀ)^m evaluated by repeated right multiplication. -/
def paired (k : Nat) (w : Row) : Nat → Row
  | 0 => ones
  | m+1 => mul k (mul k (paired k w m) (P k w)) (transpose (P k w))

theorem vector_paired (k : Nat) (w : Row) (m : Nat) :
    vector k w (2*m) = paired k w m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 2*(m+1) = 2*m+2 by omega, vector, vector, ih, paired]
    simp only [step, if_pos (by omega : (2*m)%2 = 0), if_neg (by omega : (2*m+1)%2 ≠ 0)]

/-- The walk count contributed by w is 1ᵀ(PPᵀ)^(2k-1)P1. -/
def weight (k : Nat) (w : Row) :=
  dotOnes k (mul k (paired k w (2*k-1)) (P k w))

theorem walk_weight (hk : 0 < k) (w : Row) :
    (walks k w (4*k-1)).length = weight k w := by
  rw [walks_length, show 4*k-1 = 2*(2*k-1)+1 by omega, vector, vector_paired]
  unfold step weight
  rw [if_pos (by omega)]

def formula (k : Nat) := ((words (2*k) k).map (weight k)).sum

def codes (k : Nat) : List (Row × Row) :=
  (words (2*k) k).flatMap fun w => (walks k w (4*k-1)).map (Prod.mk w)

def Valid (k : Nat) (z : Row × Row) :=
  Word (2*k) k z.1 ∧ Walk k z.1 (4*k-1) z.2

theorem codes_mem (k : Nat) (z : Row × Row) :
    z ∈ codes k ↔ Valid k z := by
  rw [codes, List.mem_flatMap]
  constructor
  · rintro ⟨w, hw, ez⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ez
    exact ⟨words_mem.mp hw, (walks_mem _ _ _ _).mp hp⟩
  rintro ⟨hw, hp⟩
  exact ⟨z.1, words_mem.mpr hw, List.mem_map.mpr
    ⟨z.2, (walks_mem _ _ _ _).mpr hp, rfl⟩⟩

theorem codes_nd (k : Nat) : (codes k).Nodup := by
  unfold codes
  apply flat_unique Prod.fst (words_nd _ _)
  · intro w _
    apply map_unique (walks_nd _ _ _)
    exact fun _ _ _ _ e => congrArg Prod.snd e
  intro w _ z ez
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp ez
  rfl

theorem codes_count (hk : 0 < k) : HasCount (Valid k) (formula k) := by
  refine ⟨codes k, codes_nd _, codes_mem _, ?_⟩
  simp only [codes, List.length_flatMap, List.length_map, walk_weight hk, formula]

def encode (k : Nat) (b : Board) := (initial b, vertex k b)
def decode (k : Nat) (z : Row × Row) := display k z.1 z.2

theorem forward (hk : 0 < k) (z : Row × Row) (hz : Valid k z) :
    Legal (4*k) k (decode k z) ∧ encode k (decode k z) = z := by
  obtain ⟨hw, hp⟩ := hz
  refine ⟨display_legal hk hw hp, ?_⟩
  unfold encode decode
  rw [display_initial hk hw, display_vertex hk hw hp]

theorem backward (hk : 0 < k) (b : Board) (h : Legal (4*k) k b) :
    Valid k (encode k b) ∧ decode k (encode k b) = b := by
  have t := tight_wide hk
  exact ⟨⟨t.initial_word h, board_walk hk h⟩, display_recover hk h⟩

/-- The exact all-k formula for U(4k,k), summing the matrix weight over
all binary words of length 2k with k ones. -/
theorem wide_count (hk : 0 < k) :
    HasCount (Legal (4*k) k) (formula k) :=
  by_bijection (decode k) (encode k) (forward hk) (backward hk) (codes_count hk)

#print axioms forward
#print axioms backward
#print axioms wide_count

/-! ## Reference count for the original problem

For every n and k, first list all arrays with k occupied squares
in each of n rows. Then keep just those without attacks.
This direct implementation is only useful for small boards.
-/

structure ArrayOf (n k m : Nat) (b : Board) : Prop where
  rows : ∀ i < m, Word n k (b i)
  off : ∀ i, m ≤ i → ∀ j, b i j = 0

def putRow (m : Nat) (w : Row) (b : Board) : Board :=
  fun i => if i = m then w else b i

def arrays (n k : Nat) : Nat → List Board
  | 0 => [fun _ _ => 0]
  | m+1 => (words n k).flatMap fun w => (arrays n k m).map (putRow m w)

theorem arrays_mem : b ∈ arrays n k m ↔ ArrayOf n k m b := by
  induction m generalizing b with
  | zero =>
    rw [arrays, List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨fun i hi => by omega, fun _ _ _ => rfl⟩
    intro h
    exact funext (fun i => funext (fun j => h.off _ (Nat.zero_le i) j))
  | succ m ih =>
    rw [arrays, List.mem_flatMap]
    constructor
    · rintro ⟨w, hw, p⟩
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp p
      refine ⟨?_, ?_⟩
      · intro i hi
        unfold putRow
        split
        · exact words_mem.mp hw
        exact (ih.mp ha).rows _ (by omega)
      · intro i hi j
        rw [putRow, if_neg (by omega)]
        exact (ih.mp ha).off _ (by omega) j
    · intro h
      let a := putRow m (fun _ => 0) b
      refine ⟨b m, words_mem.mpr (h.rows m (by omega)), List.mem_map.mpr
        ⟨a, ih.mpr ⟨?_, ?_⟩, ?_⟩⟩
      · intro i hi
        simp only [a, putRow, if_neg (show i ≠ m by omega)]
        exact h.rows _ (by omega)
      · intro i hi j
        unfold a putRow
        split
        · rfl
        exact h.off _ (by omega) j
      · funext i
        by_cases he : i = m <;> simp [a, putRow, he]

theorem arrays_nd (n k m : Nat) : (arrays n k m).Nodup := by
  induction m with
  | zero => simp [arrays]
  | succ m ih =>
    rw [arrays]
    apply flat_unique (fun a => a m) (words_nd _ _)
    · intro w _
      exact write_nodup m w (fun _ => 0) ih
        (fun x hx => funext ((arrays_mem.mp hx).off m (Nat.le_refl _)))
    · intro w _ a ha
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
      simp [putRow]

def safeCheck (n : Nat) (b : Board) : Bool :=
  (List.range n).all fun i => (List.range n).all fun j =>
    decide (b i j + b i (j+1) + b (i+1) j + b (i+1) (j+1) ≤ 1)

def boards (n k : Nat) := (arrays n k n).filter (safeCheck n)

theorem boards_mem : b ∈ boards n k ↔ Legal n k b := by
  simp only [boards, List.mem_filter, arrays_mem, safeCheck, List.all_eq_true, List.mem_range,
    decide_eq_true_eq]
  constructor
  · rintro ⟨h, hs⟩
    refine ⟨h.rows, h.off, ?_⟩
    have zero (i j : Nat) (edge : n ≤ i ∨ n ≤ j) : b i j = 0 := by
      by_cases hi : i < n
      · exact (h.rows i hi).zero j (by omega)
      exact h.off i (by omega) j
    intro i j
    by_cases inside : i < n ∧ j < n
    · exact hs _ inside.1 _ inside.2
    rw [zero i j (by omega), zero i (j+1) (by omega), zero (i+1) j (by omega),
      zero (i+1) (j+1) (by omega)]
    exact Nat.zero_le _
  intro h
  exact ⟨⟨h.row, h.outside⟩, fun i _ j _ => h.safe i j⟩

/-- A390419(n,k) by direct enumeration. -/
def U (n k : Nat) := (boards n k).length

theorem U_count (n k : Nat) : HasCount (Legal n k) (U n k) :=
  ⟨boards n k, List.Nodup.sublist List.filter_sublist (arrays_nd n k n), fun _ => boards_mem, rfl⟩

theorem below_minimum (hn : 2 ≤ n) (small : n < 4*k-1) : U n k = 0 := by
  apply (U_count _ _).unique
  refine ⟨[], by simp, ?_, rfl⟩
  intro x
  exact iff_of_false (List.not_mem_nil) (fun h => Nat.not_le.mpr small (narrow_bound hn h))

theorem narrow_formula (hk : 0 < k) : U (4*k-1) k = binom (2*k) k :=
  (U_count _ _).unique (narrow_count hk)

theorem wide_formula (hk : 0 < k) : U (4*k) k = formula k :=
  (U_count _ _).unique (wide_count hk)

#print axioms below_minimum
#print axioms narrow_formula
#print axioms wide_formula

/-! ## Faster evaluation of the proven recurrence -/

/-- Store each of the k+1 active vector coordinates once. -/
def tabulate (k : Nat) (v : Row) : List Nat := (List.range (k+1)).map v

def atIndex (xs : List Nat) : Row := fun i => xs.getD i 0

theorem tabulate_get (v : Row) (hi : r ≤ k) : atIndex (tabulate k v) r = v r := by
  simp only [tabulate, atIndex, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (show r < k+1 by omega), Option.map_some, Option.getD_some]

def fastVector (k : Nat) (w : Row) : Nat → List Nat
  | 0 => tabulate k ones
  | m+1 => tabulate k (mul k (atIndex (fastVector k w m)) (step k w m))

theorem fast_eq (k : Nat) (w : Row) (m j : Nat) (hj : j ≤ k) :
    atIndex (fastVector k w m) j = vector k w m j := by
  induction m generalizing j with
  | zero => exact tabulate_get ones hj
  | succ i ih =>
    rw [fastVector, tabulate_get _ hj, vector, mul, mul]
    apply congrArg List.sum
    apply List.map_congr_left
    intro a ha
    rw [ih _ (Nat.lt_succ_iff.mp (List.mem_range.mp ha))]

def fastWeight (k : Nat) (w : Row) :=
  dotOnes k (atIndex (fastVector k w (4*k-1)))

def fast (k : Nat) := ((words (2*k) k).map (fastWeight k)).sum

theorem fast_formula (hk : 0 < k) : U (4*k) k = fast k := by
  rw [wide_formula hk, formula, fast]
  apply congrArg List.sum
  apply List.map_congr_left
  intro w _
  rw [← walk_weight hk, walks_length, fastWeight, dotOnes, dotOnes]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  exact (fast_eq _ _ _ _ (Nat.lt_succ_iff.mp (List.mem_range.mp ha))).symm
#print axioms fast_formula
end RowKings
