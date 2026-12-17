import FixedLines
import FixedMax

/-!
# When two enlarged corners would share a line

Four equal corner diagonals leave a middle square of side l+1.
Three of its vertices and the inner diagonal supply the remaining rooks.
The case q = 0 includes all boards with k = n+1.
-/
namespace RookMoves.Fixed

private def splitGrid (n q : Nat) : Grid := fun i j => decide (
  i+j+1 = q ∨ i+(n-1-j)+1 = q ∨ (n-1-i)+j+1 = q ∨
  (n-1-i)+(n-1-j)+1 = q ∨
  (q ≤ i ∧ i < n-1-q ∧ i = j) ∨ (i = q ∧ j = n-1-q) ∨ (i = n-1-q ∧ j = q))

private def leftEnd (n q i : Nat) :=
  if i < q then q-1-i else if n ≤ i+q then i+q-n else if i = n-1-q then q else i

private def rightEnd (n q i : Nat) :=
  if i < q then q-1-i else if n ≤ i+q then i+q-n else if i = q then q
  else if i = n-1-q then n-1-q else n-1-i

private theorem splitRow {q n l i : Nat} (hn : n = 2*q+1+l) (hl : 1 ≤ l) (hi : i < n) :
    Ends n (splitGrid n q i) (leftEnd n q i) (rightEnd n q i) ∧
    pop n (splitGrid n q i) = (if q+1 ≤ i ∧ i < q+1+l then 1 else 2) := by
  let a := leftEnd n q i
  let b := n-1-rightEnd n q i
  have h : ∀ j, j < n → (splitGrid n q i j = true ↔ j = a ∨ j = b) := by
    intro j hj
    simp only [splitGrid, decide_eq_true_eq, a, b, leftEnd, rightEnd]
    (repeat' split) <;> omega
  have ha : a < n := by unfold a leftEnd; grind
  have hb : rightEnd n q i < n := by unfold rightEnd; grind
  have ab : a ≤ b := by unfold a b leftEnd rightEnd; grind
  have bn : b < n := by unfold b; omega
  refine ⟨⟨ha, hb, (h a ha).mpr (.inl rfl), (h b bn).mpr (.inr rfl), ?_⟩, ?_⟩
  · intro j hj hj'
    change a ≤ j ∧ j ≤ b
    rcases (h j hj).mp hj' with rfl|rfl <;> omega
  · split
    · have e : a = b := by unfold a b leftEnd rightEnd; grind
      exact pop_one a ha (fun j hj => by simpa only [← e, or_self] using h j hj)
    · have e : a ≠ b := by unfold a b leftEnd rightEnd; grind
      exact pop_two a b ha bn e h

private theorem splitSum {q n l : Nat} (hn : n = 2*q+1+l) (hl : 1 ≤ l) :
    total n (fun i => leftEnd n q i + rightEnd n q i) = (n-1)*l + F (4*q+2) := by
  have h : total n (fun i => leftEnd n q i + rightEnd n q i) =
      total n (fun i => 2*(q-1-i)+2*(q-1-(n-1-i))+
        (if q ≤ i ∧ i < q+1 then 2*q else 0) +
        (if q+1 ≤ i ∧ i < q+1+l then n-1 else 0)) := by
    apply total_congr
    intro i hi
    unfold leftEnd rightEnd
    grind
  rw [h, total_add, total_add, total_add, total_flip n (fun i => 2*(q-1-i)),
      total_mul, ramp n (q-1) (by omega), total_band q 1 (2*q) 0 (by omega),
      total_band (q+1) l (n-1) 0 (by omega)]
  unfold F
  rw [show (4*q+2)/4 = q by omega, show (4*q+2)%4 = 2 by omega]
  cases q <;> grind

theorem split_board {n k q l : Nat} (hn : n = 2*q+1+l) (hl : 1 ≤ l)
    (hk : k+3*l+ (4*q+2) = 4*n) :
    ∃ b : Board n, count b = k ∧ score b + 4*k + 2*((n-1)*l + F (4*q+2)) = 4*n^2 := by
  have sym : tr (splitGrid n q) = splitGrid n q := by
    funext i j
    simp only [tr, splitGrid, decide_eq_decide]
    grind
  have cnt : total n (fun i => pop n (splitGrid n q i)) = k := by
    have g := total_congr (n:=n) (fun _ hi => (splitRow hn hl hi).2)
    rw [g, total_band (q+1) l 1 2 (by omega)]
    omega
  have row := fun i hi => (splitRow (i:=i) hn hl hi).1
  have sum := splitSum hn hl
  have h := score_of_ends (by omega) cnt _ _ (leftEnd n q) (rightEnd n q)
    row (by rwa [sym]) sum sum
  exact ⟨board n (splitGrid n q), h.1, by have := h.2; omega⟩

#print axioms split_board
end RookMoves.Fixed
