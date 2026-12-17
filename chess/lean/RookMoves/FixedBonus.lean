import FixedCorners
import FixedTotals
import FixedMax

/-!
# A278215 · The extra move at side 3q

Start with q rooks on each corner diagonal and l+1 singletons.
Put one more rook in the bottom row in the first singleton's column.
The row ends stay fixed. The column loses its bottom gap of n−1−q.
-/

namespace RookMoves.Fixed

/-- Inserting one rook in column q gives an extra move in the exceptional case. -/
theorem bonus_board {n k l t q : Nat} (hn : n=3*q) (hq : 1≤q) (ht : t=4*q+2)
    (hs : k+3*l+t=4*n) (hl : 2*q+1+l ≤ n) :
    ∃ b : Board n, count b = k ∧ score b + 4*k + 2*((n-1)*l+F t) = 4*n^2+1 := by
  let base := corner n q q q q (l+1)
  let g : Grid := fun i j => base i j || decide (i=n-1 ∧ j=q)
  let L i := if q ≤ i ∧ i < q+(l+1) then i else inset n q q i
  let R i := if q ≤ i ∧ i < q+(l+1) then n-1-i else inset n q q i
  let B i := if i=q then 0 else R i
  have fit : Fits n q q q q (l+1) := ⟨hq,hq,hq,by omega,by omega,by omega,by omega⟩
  have s : max q q ≤ q := by omega
  have u : q+(l+1)+max q q ≤ n := by omega
  have baseCnt : total n (fun i => pop n (base i)) = k-1 :=
    counted hq hq hq s u (by omega) (fun _ hi => (corner_row fit hi).1)
  have baseSum := cornerLoss (L:=L) (R:=R) hq hq hq s u (by
    intro i hi
    unfold L R inset
    split <;> omega)
  have baseEnds (i : Nat) (hi : i < n) : Ends n (base i) (L i) (R i) :=
    (corner_row fit hi).2
  have rows (i : Nat) (hi : i < n) : Ends n (g i) (L i) (R i) := by
    obtain ⟨a,b,c,d,e⟩ := baseEnds i hi
    refine ⟨a,b,by simp [g,c],by simp [g,d],?_⟩
    intro j hj h
    simp only [g, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h|⟨rfl,rfl⟩
    · exact e j hj h
    unfold L R inset
    split <;> omega
  have col (i j : Nat) : tr g i j = true ↔ base i j = true ∨ (i=q ∧ j=n-1) := by
    have sym : base j i = base i j := congrFun (congrFun (corner_symm n q q q q (l+1)) i) j
    simp only [tr,g,sym,Bool.or_eq_true,decide_eq_true_eq,and_comm]
  have other (i : Nat) (hi : i ≠ q) : tr g i = base i := by
    funext j
    exact Bool.eq_iff_iff.mpr (by simp [col,hi])
  have pair (j : Nat) (hj : j < n) : tr g q j = true ↔ j=q ∨ j=n-1 := by
    rw [col, show base q j = true ↔ j=q from corner_single fit (by omega) hj]
    simp
  have cols (i : Nat) (hi : i < n) : Ends n (tr g i) (L i) (B i) := by
    by_cases hit : i = q
    · subst i
      have e := ends_two q (n-1) (by omega) (by omega) (by omega) pair
      simpa [L,B,show q < q+(l+1) by omega] using e
    rw [other i hit, show B i = R i from if_neg hit]
    exact baseEnds i hi
  have cnt : total n (fun i => pop n (g i)) = k := by
    have eq : total n (fun i => pop n (tr g i)) =
        total n (fun i => pop n (base i) + (if q ≤ i ∧ i < q+1 then 1 else 0)) := by
      apply total_congr
      intro i hi
      by_cases hit : i=q
      · subst i
        rw [pop_two q (n-1) (by omega) (by omega) (by omega) pair]
        have z : pop n (base q) = 1 :=
          pop_one q (by omega) (fun _ hj => corner_single fit (by omega) hj)
        simp [z]
      rw [other i hit, if_neg (by omega), Nat.add_zero]
    rw [transpose_total, total_add, baseCnt, total_band q 1 1 0 (by omega)] at eq
    omega
  have gain : total n (fun i => L i + R i) =
      total n (fun i => L i + B i) + (n-1-q) := by
    have eq : total n (fun i => L i + R i) =
        total n (fun i => L i + B i + (if q ≤ i ∧ i < q+1 then n-1-q else 0)) := by
      apply total_congr
      intro i _
      unfold B R
      by_cases hit : i=q
      · subst i
        simp [show q < q+(l+1) by omega]
      simp only [if_neg hit, if_neg (by omega : ¬(q ≤ i ∧ i < q+1)), Nat.add_zero]
    rw [eq, total_add, total_band q 1 _ 0 (by omega)]
    simp
  have scoreEq := score_of_ends (by omega) cnt L R L B rows cols rfl rfl
  refine ⟨board n g, scoreEq.1, ?_⟩
  have pro := scoreEq.2
  unfold F
  rw [show t/4=q by omega, show t%4=2 by omega]
  rw [Nat.mul_add (n-1) l, Nat.mul_one, Nat.mul_assoc 2 q] at baseSum
  rw [Nat.mul_assoc 2 q]
  omega

#print axioms bonus_board
end RookMoves.Fixed
