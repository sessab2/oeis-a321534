import FixedTotals
import FixedCorners
import FixedSplit

/-!
# Four corners as equal in size as possible

A corner of size a contributes a(a−1)/2 vacant end squares on each axis.
The middle band contributes n−1 per singleton. The split construction
handles the one case where the corner blocks do not fit side by side.
-/
namespace RookMoves.Fixed

private theorem balanced {n k l t a b d s : Nat}
    (ha : 0<a) (hb : 0<b) (hd : 0<d) (ht : max a b ≤ s)
    (hu : s+l+max b d ≤ n) (hk : k+3*l+t = 4*n) (he : t = a+b+b+d)
    (hf : a*(a-1)+2*b*(b-1)+d*(d-1) = 2*F t) :
    ∃ x : Board n, count x = k ∧ score x + 4*k + 2*((n-1)*l + F t) = 4*n^2 := by
  obtain ⟨g, sym, pops, L, R, rows, ends⟩ := corners ha hb hd ht hu
  have cnt := counted ha hb hd ht hu (show k+3*l+(a+b+b+d)=4*n by omega) pops
  have sum := cornerLoss ha hb hd ht hu ends
  have h := score_of_ends (by omega) cnt L R L R rows (by rwa [sym]) rfl rfl
  exact ⟨board n g, h.1, by have := h.2; omega⟩

theorem balanced_board {n k l t : Nat} (h : Fit n k l t) (hb : ¬ (n%3=0 ∧ t=4*(n/3)+2)) :
    ∃ x : Board n, count x = k ∧ score x + 4*k + 2*((n-1)*l + F t) = 4*n^2 := by
  obtain ⟨hk, hl, ht, cap, _⟩ := h
  let q := t/4
  have hq : 0 < q := by omega
  have h1 : q-1+1 = q := by omega
  have cases : t%4=0 ∨ t%4=1 ∨ t%4=2 ∨ t%4=3 := by omega
  rcases cases with u|u|u|u
  · refine balanced (a:=q) (b:=q) (d:=q) (s:=q) hq hq hq
      (by omega) (by omega) hk (by omega) ?_
    unfold F; rw [u]; dsimp [q]; grind
  · refine balanced (a:=q+1) (b:=q) (d:=q) (s:=q+1) (by omega) hq hq
      (by omega) (by omega) hk (by omega) ?_
    unfold F; rw [u, show t/4=q by rfl, Nat.add_sub_cancel]; grind
  · by_cases eq : n = 2*q+1+l
    · have e : t = 4*q+2 := by omega
      have pos : 1 ≤ l := by
        by_cases z : l = 0
        · have y : q = 1 := by omega
          have : n = 3 := by omega
          omega
        omega
      rw [e]
      exact split_board eq pos (by omega)
    refine balanced (a:=q+1) (b:=q) (d:=q+1) (s:=q+1) (by omega) hq (by omega)
      (by omega) (by omega) hk (by omega) ?_
    unfold F; rw [u, show t/4=q by rfl, Nat.add_sub_cancel]; grind
  · refine balanced (a:=q) (b:=q+1) (d:=q+1) (s:=q+1) hq (by omega) (by omega)
      (by omega) (by omega) hk (by omega) ?_
    unfold F; rw [u, show t/4=q by rfl, Nat.add_sub_cancel]; grind

#print axioms balanced_board
end RookMoves.Fixed
