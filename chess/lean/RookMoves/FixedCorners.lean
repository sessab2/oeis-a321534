import FixedLines

/-!
# A278215 · Four corner diagonals and isolated rooks

Every interior row outside the central band has a rook near each end.
The first and last rows fill the spaces between the corner diagonals,
except where the band reserves a column for an isolated rook.
-/
namespace RookMoves.Fixed

structure Fits (n a b d s l : Nat) : Prop where
  ha : 0 < a
  hb : 0 < b
  hd : 0 < d
  has : a ≤ s
  hbs : b ≤ s
  hnb : s+l+b ≤ n
  hnd : s+l+d ≤ n

/-- Four inward diagonals, border runs, and l isolated diagonal rooks. -/
def corner (n a b d s l : Nat) : Grid := fun i j => decide (
    (i+j+1 = a ∨ i+n = j+b ∨ j+n = i+b ∨ i+j+d+1 = 2*n) ∨
    (i = j ∧ s ≤ i ∧ i < s+l) ∨
    ((i = 0 ∧ a ≤ j ∧ j+b < n ∨ i+1 = n ∧ b ≤ j ∧ j+d < n) ∧ ¬ (s ≤ j ∧ j < s+l)) ∨
    ((j = 0 ∧ a ≤ i ∧ i+b < n ∨ j+1 = n ∧ b ≤ i ∧ i+d < n) ∧ ¬ (s ≤ i ∧ i < s+l)))

variable {n a b d s l i j : Nat}

theorem corner_symm (n a b d s l : Nat) : tr (corner n a b d s l) = corner n a b d s l := by
  funext i j
  apply Bool.eq_iff_iff.mpr
  simp only [tr, corner, decide_eq_true_eq, Nat.add_comm j i]
  refine or_congr ?_ (or_congr ?_ or_comm)
  · exact or_congr Iff.rfl or_left_comm
  · omega

theorem corner_top (h : Fits n a b d s l) (hj : j < n) :
    corner n a b d s l 0 j = true ↔
      a-1 ≤ j ∧ j ≤ n-b ∧ ¬(s ≤ j ∧ j < s+l) := by
  cases h
  simp only [corner, decide_eq_true_eq, true_and]
  omega

theorem corner_bottom (h : Fits n a b d s l) (hj : j < n) :
    corner n a b d s l (n-1) j = true ↔
      b-1 ≤ j ∧ j ≤ n-d ∧ ¬(s ≤ j ∧ j < s+l) := by
  cases h
  simp only [corner, decide_eq_true_eq]
  omega

theorem corner_single (h : Fits n a b d s l) (hs : s ≤ i ∧ i < s+l) (hj : j < n) :
    corner n a b d s l i j = true ↔ j = i := by
  cases h
  simp only [corner, decide_eq_true_eq]
  omega

def inset (n a b i : Nat) := (a-1-i) + (b-1-(n-1-i))

theorem corner_pair (h : Fits n a b d s l) (hi : i < n) (ht : i ≠ 0) (hu : i ≠ n-1)
    (hs : ¬(s ≤ i ∧ i < s+l)) (hj : j < n) :
    corner n a b d s l i j = true ↔ j = inset n a b i ∨ j = n-1-inset n b d i := by
  cases h
  simp only [corner, decide_eq_true_eq, inset]
  omega

theorem inset_lt (h : Fits n a b d s l) (hi : i < n) :
    inset n a b i + inset n b d i < n-1 := by
  cases h
  unfold inset
  omega

/-- Count a border run with a central gap and record its outermost rooks. -/
private theorem edge_row {x y : Nat} {line : Line}
    (hx : 0 < x) (hy : 0 < y) (ht : x ≤ s) (hu : s+l+y ≤ n)
    (h : ∀ j, j < n → (line j = true ↔ x-1 ≤ j ∧ j ≤ n-y ∧ ¬(s ≤ j ∧ j < s+l))) :
    pop n line = n+2-x-y-l ∧ Ends n line (x-1) (y-1) := by
  refine ⟨?_, by omega, by omega, ?_, ?_, ?_⟩
  · rw [pop_cut (x-1) (n-y) s l (by omega) (by omega) (by omega) h]
    omega
  · exact (h _ (by omega)).mpr (by omega)
  · exact (h _ (by omega)).mpr (by omega)
  · intro j hj hit
    have p := (h j hj).mp hit
    omega

theorem corner_row (h : Fits n a b d s l) (hi : i < n) :
    pop n (corner n a b d s l i) =
      (if i=0 then n+2-a-b-l else if i=n-1 then n+2-b-d-l else
       if s ≤ i ∧ i < s+l then 1 else 2) ∧
    Ends n (corner n a b d s l i)
      (if s ≤ i ∧ i < s+l then i else inset n a b i)
      (if s ≤ i ∧ i < s+l then n-1-i else inset n b d i) := by
  have ⟨fa, fb, fd, sa, sb, nb, nd⟩ := h
  by_cases ht : i = 0
  · subst i
    simp only [if_neg (by omega : ¬(s ≤ 0 ∧ 0 < s+l)),
      show inset n a b 0 = a-1 by unfold inset; omega,
      show inset n b d 0 = b-1 by unfold inset; omega]
    exact edge_row fa fb sa nb (fun _ => corner_top h)
  rw [if_neg ht]
  by_cases hu : i = n-1
  · subst i
    simp only [if_neg (by omega : ¬(s ≤ n-1 ∧ n-1 < s+l)),
      show inset n a b (n-1) = b-1 by unfold inset; omega,
      show inset n b d (n-1) = d-1 by unfold inset; omega]
    exact edge_row fb fd sb nd (fun _ => corner_bottom h)
  rw [if_neg hu]
  by_cases hs : s ≤ i ∧ i < s+l
  · simp only [if_pos hs]
    exact ⟨pop_one i hi (fun _ => corner_single h hs), ends_one i hi (fun _ => corner_single h hs)⟩
  simp only [if_neg hs]
  have gap := inset_lt h hi
  have hp := fun j => corner_pair h hi ht hu hs (j := j)
  have e := ends_two _ _ (by omega) (by omega) (by omega) hp
  rw [show n-1-(n-1-inset n b d i) = inset n b d i by omega] at e
  exact ⟨pop_two _ _ (by omega) (by omega) (by omega) hp, e⟩

theorem corners (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (ht : max a b ≤ s) (hu : s+l+max b d ≤ n) :
    ∃ g : Grid, tr g = g ∧
      (∀ i, i < n → pop n (g i) =
        (if i=0 then n+2-a-b-l else if i=n-1 then n+2-b-d-l else
         if s ≤ i ∧ i < s+l then 1 else 2)) ∧
      ∃ L R : Nat → Nat, (∀ i, i < n → Ends n (g i) (L i) (R i)) ∧
        (∀ i, i < n → L i + R i = (a-1-i)+(b-1-i)+(b-1-(n-1-i))+
          (d-1-(n-1-i))+(if s ≤ i ∧ i < s+l then n-1 else 0)) := by
  have fit : Fits n a b d s l := ⟨ha, hb, hd, by omega, by omega, by omega, by omega⟩
  refine ⟨corner n a b d s l, corner_symm .., fun _ hi => (corner_row fit hi).1,
    fun i => if s ≤ i ∧ i < s+l then i else inset n a b i,
    fun i => if s ≤ i ∧ i < s+l then n-1-i else inset n b d i,
    fun _ hi => (corner_row fit hi).2, ?_⟩
  intro i hi
  simp only [inset]
  split <;> omega

#print axioms corners
end RookMoves.Fixed
