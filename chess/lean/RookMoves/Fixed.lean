import RookSmall
import FixedEdges
import FixedBalanced
import FixedBonus

/-!
# A278215 · The maximum number of moves of exactly k friendly rooks

The formula takes constant many integer operations. Its proof bounds
every board and constructs a witness at every admissible (n,k).
-/
namespace RookMoves.Fixed

def cap (n : Nat) := 4 + 4*(n-1)/3

/-- The least l ≥ 0 with l ≥ 2n − k and 4n − k − 3l ≤ cap n. -/
def singles (n k : Nat) := max (2*n-k) ((4*n-k+2-cap n)/3)

def middle (n k : Nat) :=
  let l := singles n k
  let t := 4*n-k-3*l
  4*n^2 + bonus n t - (4*k + 2*((n-1)*l + F t))

def value (n k : Nat) :=
  if k ≤ n then 2*k*(n-1)
  else if 4*n ≤ k+4 then 4*(n*n-k)
  else middle n k

private theorem fitted {n k : Nat} (hn : 2 ≤ n) (lo : n+2 ≤ k) (hi : k+4 < 4*n) :
    Fit n k (singles n k) (4*n-k-3*singles n k) := by
  unfold singles cap
  constructor <;> omega

private theorem sharp {n k l t : Nat} (h : Fit n k l t) :
    ∃ b : Board n, count b = k ∧
      score b + 4*k + 2*((n-1)*l+F t) = 4*n^2 + bonus n t := by
  unfold bonus
  split
  · next yes =>
      have hk := h.size
      have ht := h.minimum
      have hl := h.lower
      exact bonus_board (q:=n/3) (by omega) (by omega) yes.2 hk (by omega)
  · next no => exact balanced_board h no

private theorem middleCase {n k : Nat} (hn : 2 ≤ n) (lo : n < k) (hi : k+4 < 4*n) :
    (∀ b : Board n, count b = k → score b ≤ middle n k) ∧
    ∃ b : Board n, count b = k ∧ score b = middle n k := by
  let l := singles n k
  let t := 4*n-k-3*l
  suffices ((∀ b : Board n, count b = k →
      score b + 4*k + 2*((n-1)*l+F t) ≤ 4*n^2 + bonus n t) ∧
      ∃ b : Board n, count b = k ∧
      score b + 4*k + 2*((n-1)*l+F t) = 4*n^2 + bonus n t) by
    obtain ⟨upper, w, hw, eq⟩ := this
    exact ⟨fun b hb => by have := upper b hb; unfold middle; dsimp [t,l] at *; omega,
      w, hw, by unfold middle; dsimp [t,l] at *; omega⟩
  by_cases small : k = n+1
  · have e : l = n-1 := by unfold l singles cap; omega
    have f : t = 2 := by unfold t; omega
    have no : bonus n t = 0 := by unfold bonus; split <;> omega
    have z : F t = 0 := by rw [f]; rfl
    rw [no,z]
    constructor
    · intro b hb
      have h := bound b hn 0 (by omega)
      have j := short_bound b
      have m := Nat.mul_le_mul_left (n-1) (show 2*l ≤ E b by omega)
      simp only [Nat.zero_mul, Nat.mul_zero, Nat.add_zero] at h ⊢
      rw [Nat.mul_left_comm] at m
      omega
    · have s := split_board (q:=0) (n:=n) (l:=l) (k:=k) (by omega) (by omega) (by omega)
      rw [show F (4*0+2)=0 by rfl] at s
      exact s
  have h : Fit n k l t := fitted hn (by omega) hi
  refine ⟨?_, sharp h⟩
  intro b hb
  have u := maximum b hn (l:=l) (t:=t) (by rwa [hb])
  unfold target at u
  rwa [hb] at u

/-- Both directions of the OEIS claim, including empty and full boards. -/
theorem oeis_A278215 (n k : Nat) (hn : 1 ≤ n) (hk : k ≤ n*n) :
    (∀ b : Board n, count b = k → Small.legalMoves b ≤ value n k) ∧
    ∃ b : Board n, count b = k ∧ Small.legalMoves b = value n k := by
  by_cases one : n = 1
  · subst n
    have hv : value 1 k = 0 := by simp [value, show k ≤ 1 by omega]
    rw [hv]
    refine ⟨fun _ _ => Nat.le_refl 0, fun _ _ => decide (k=1), ?_, rfl⟩
    rcases (show k=0 ∨ k=1 by omega) with rfl|rfl <;> rfl
  have h : 2 ≤ n := by omega
  simp only [Small.legalMoves, show ¬ n < 2 by omega, if_false, value]
  split
  · next low => exact sparse h low
  · next low =>
      split
      · next high => exact dense h high hk
      · next high => exact middleCase h (by omega) (by omega)

#print axioms oeis_A278215
end RookMoves.Fixed
