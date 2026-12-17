import FixedLines

/-! # Population and losses for the four-corner construction -/
namespace RookMoves.Fixed

theorem counted {n a b d s l k : Nat} {g : Grid}
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (ht : max a b ≤ s)
    (hu : s+l+max b d ≤ n) (hk : k+3*l+(a+b+b+d) = 4*n)
    (h : ∀ i, i<n → pop n (g i) =
      (if i=0 then n+2-a-b-l else if i=n-1 then n+2-b-d-l
       else if s ≤ i ∧ i < s+l then 1 else 2)) :
    total n (fun i => pop n (g i)) = k := by
  have eq : total n (fun i => pop n (g i)) =
      total n (fun i => (if s ≤ i ∧ i < s+l then 1 else 2) +
        (if 0 ≤ i ∧ i < 0+1 then n-a-b-l else 0) +
        (if n-1 ≤ i ∧ i < n-1+1 then n-b-d-l else 0)) := by
    apply total_congr
    intro i hi
    rw [h i hi]
    (repeat' split) <;> omega
  rw [eq, total_add, total_add, total_band s l 1 2 (by omega),
      total_band 0 1 _ _ (by omega), total_band (n-1) 1 _ _ (by omega)]
  omega

theorem cornerLoss {n a b d s l : Nat} {L R : Nat → Nat}
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (ht : max a b ≤ s)
    (hu : s+l+max b d ≤ n)
    (h : ∀ i, i<n → L i + R i = (a-1-i)+(b-1-i)+(b-1-(n-1-i))+(d-1-(n-1-i))+
      (if s ≤ i ∧ i < s+l then n-1 else 0)) :
    2 * total n (fun i => L i + R i) =
      a*(a-1)+2*b*(b-1)+d*(d-1)+2*((n-1)*l) := by
  rw [total_congr h, total_add, total_add, total_add, total_add,
      total_flip n (fun i => b-1-i), total_flip n (fun i => d-1-i),
      total_band s l (n-1) 0 (by omega)]
  simp only [Nat.mul_add, ramp n (a-1) (by omega), ramp n (b-1) (by omega),
    ramp n (d-1) (by omega), show a-1+1=a by omega,
    show b-1+1=b by omega, show d-1+1=d by omega]
  grind

#print axioms counted
#print axioms cornerLoss
end RookMoves.Fixed
