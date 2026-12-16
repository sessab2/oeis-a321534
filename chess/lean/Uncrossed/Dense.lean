import Uncrossed
/-!
Dense diagonal sweeps for A003192. On the board of side M+3, keep a
margin of two columns and two rows around the square [2,M] × [2,M].
Coordinates are zero-based. Lane r has alternating values of y−x,
namely 2r−2m and 2r−2m+3. Its vertices are ordered by t=x+y.
-/
namespace Uncrossed.Dense

set_option maxHeartbeats 2000000

/-- A common description of the segments in each vertical unit strip.
The endpoint heights are doubled as in Uncrossed.Piece. -/
def Allowed (M x a b : Nat) : Prop :=
  (x = 0 ∧ a % 4 = 0 ∧ (a + 1 = b ∨ b + 1 = a)) ∨
  (x = 1 ∧ b % 4 = 2 ∧ (a + 1 = b ∨ b + 1 = a)) ∨
  (x = M ∧ a % 4 = 2*M % 4 ∧ (a + 1 = b ∨ b + 1 = a)) ∨
  (x = M+1 ∧ b % 4 = (2*M+2) % 4 ∧ (a + 1 = b ∨ b + 1 = a)) ∨
  (2 ≤ x ∧ x < M ∧ (
    (4 ≤ a ∧ a ≤ 2*M ∧ 4 ≤ b ∧ b ≤ 2*M ∧
      (((a+2*x)%4=2 ∧ (a=b+4 ∨ a=b+1)) ∨ ((a+2*x)%4=3 ∧ a=b+1))) ∨
    (x%2 = 0 ∧ a=4 ∧ b=0) ∨ (x%2 = 1 ∧ a=0 ∧ b=4) ∨
    (x%2 ≠ M%2 ∧ a=2*M ∧ b=2*M+4) ∨ (x%2=M%2 ∧ a=2*M+4 ∧ b=2*M)))

private theorem compatible {M x a b c d : Nat} (hM : 4 ≤ M)
    (h : Allowed M x a b) (g : Allowed M x c d) :
    ((a ≤ c ∧ b ≤ d) ∨ (c ≤ a ∧ d ≤ b)) ∧ (a = c → a%2 = 1 → b = d) := by
  unfold Allowed at *
  rcases h with h|h|h|h|h <;> rcases g with g|g|g|g|g
  all_goals omega

def Edge (M : Nat) (p q : Point) : Prop :=
  Knight p q ∧ ∀ x a b, Piece p q x a b → Allowed M x a b

private theorem Edge.symm {M : Nat} {p q : Point} (h : Edge M p q) : Edge M q p := by
  obtain ⟨k, a⟩ := h
  exact ⟨by unfold Knight at *; omega, fun x y z f => a x y z (Or.symm f)⟩

def Inside (M : Nat) (p : Point) : Prop := 2 ≤ p.1 ∧ p.1 ≤ M ∧ 2 ≤ p.2 ∧ p.2 ≤ M

private theorem interior {M : Nat} {p q : Point} (hp : Inside M p) (hq : Inside M q)
    (v : (p.1+1 = q.1 ∧ q.2+2=p.2) ∨ (p.1+2 = q.1 ∧ q.2+1=p.2))
    (ho : (p.1+p.2)%2=1) : Edge M p q := by
  refine ⟨by unfold Knight; omega, ?_⟩
  intro x a b h
  unfold Inside at *
  unfold Piece Forward at h
  right; right; right; right
  refine ⟨by omega, by omega, Or.inl ?_⟩
  omega

/-- The two ends in the x+y coordinate. -/
def lo (m r : Nat) := if r+1 < m then 4 + 2*m - 2*r else 7 + 2*r - 2*m
def hi (M m r : Nat) := if r < m then 2*M + 2*r - 2*m else 2*M + 2*m - 2*r - 3

def point (m r t : Nat) : Point :=
  ((t+2*m-2*r-3*(t%2))/2, (t+2*r+3*(t%2)-2*m)/2)

def On (M m r t : Nat) (p : Point) : Prop :=
  Inside M p ∧ p.1+p.2=t ∧ p.2+2*m=p.1+2*r+3*(t%2)

structure Size (M m r : Nat) : Prop where
  room : 4 ≤ M
  half : m = (M-2)/2
  fits : r+4 ≤ M

private theorem nonempty {M m r : Nat} (sz : Size M m r) :
    lo m r ≤ hi M m r := by
  cases sz
  unfold lo hi
  split <;> split <;> omega

private theorem on {M m r t : Nat} (sz : Size M m r) (hl : lo m r ≤ t) (hh : t ≤ hi M m r) :
    On M m r t (point m r t) := by
  cases sz
  unfold lo at hl
  unfold hi at hh
  simp only [On, Inside, point]
  split at hl <;> split at hh <;> omega

private theorem neighbors {M m r t : Nat} {p q : Point}
    (hp : On M m r t p) (hq : On M m r (t+1) q) : Edge M p q := by
  obtain ⟨h,a,b⟩ := hp
  obtain ⟨k,c,d⟩ := hq
  by_cases h₁ : t%2=0
  · exact (interior k h (by omega) (by omega)).symm
  · exact interior h k (by omega) (by omega)

/-- Reverse each alternate lane. -/
def span (M m r : Nat) := hi M m r - lo m r
def indexT (M m r i : Nat) :=
  if (r+m)%2 = 0 then lo m r + i else hi M m r - i

def lane (M m r i : Nat) := point m r (indexT M m r i)

private theorem lane_on {M m r i : Nat} (sz : Size M m r) (hi : i ≤ span M m r) :
    On M m r (indexT M m r i) (lane M m r i) := by
  have hb := nonempty sz
  unfold span at hi
  apply on sz <;> unfold indexT <;> split <;> omega

private theorem move {M m r i : Nat} (sz : Size M m r) (h : i < span M m r) :
    Edge M (lane M m r i) (lane M m r (i+1)) := by
  have a := lane_on sz (Nat.le_of_lt h)
  have b := lane_on sz (show i+1 ≤ span M m r by omega)
  have hb := nonempty sz
  unfold span at h
  unfold indexT at a b
  split at a <;> split at b
  · rw [← Nat.add_assoc] at b
    exact neighbors a b
  · omega
  · omega
  · rw [show hi M m r - i = (hi M m r - (i+1))+1 by omega] at a
    exact (neighbors b a).symm

/-- A single turn point outside the interior square. -/
def turn (M m r : Nat) : Point :=
  if (r+m)%2 = 0 then
    if r < m then (M+2, M+2*r+1-2*m) else (M+2*m-2*r-4, M+2)
  else
    if r+1 < m then (1+2*m-2*r, 0) else (0, 6+2*r-2*m)

def Boundary (M : Nat) (p q : Point) : Prop :=
  (p.1 = 2 ∧ q.1 = 0 ∧ p.2%2 = 1 ∧ q.2%2 = 0 ∧ (p.2+1 = q.2 ∨ q.2+1=p.2)) ∨
  (p.1 = M ∧ q.1=M+2 ∧ p.2%2=M%2 ∧ q.2%2≠M%2 ∧ (p.2+1 = q.2 ∨ q.2+1=p.2)) ∨
  (p.2 = 2 ∧ q.2 = 0 ∧ p.1%2 = 0 ∧ (p.1+1=q.1 ∨ q.1+1=p.1)) ∨
  (p.2 = M ∧ q.2=M+2 ∧ p.1%2≠M%2 ∧ (p.1+1=q.1 ∨ q.1+1=p.1))

private theorem outer {M : Nat} {p q : Point} (hp : Inside M p)
    (hq : 2 ≤ q.1 ∧ q.1 ≤ M ∨ 2 ≤ q.2 ∧ q.2 ≤ M)
    (v : Boundary M p q) : Edge M p q := by
  unfold Inside at hp
  unfold Boundary at v
  refine ⟨by unfold Knight; omega, ?_⟩
  intro x a b h
  unfold Piece Forward at h
  unfold Allowed
  rcases v with v|v|v|v
  · by_cases ht : x=0
    · left; omega
    · right; left; omega
  · by_cases ht : x=M
    · right; right; left; omega
    · right; right; right; left; omega
  · right; right; right; right
    refine ⟨by omega, by omega, Or.inr ?_⟩
    by_cases ha : a=0
    · right; left; omega
    · left; omega
  · right; right; right; right
    refine ⟨by omega, by omega, Or.inr (Or.inr (Or.inr ?_))⟩
    omega

private theorem before {M m r : Nat} (sz : Size M m (r+1)) : Size M m r := by
  exact ⟨sz.room, sz.half, Nat.le_of_succ_le sz.fits⟩

private theorem endpoints {M m r : Nat} (sz : Size M m r) :
    point m r (lo m r) = (if r+1 < m then (2+2*m-2*r,2) else (2,5+2*r-2*m)) ∧
    point m r (hi M m r) = (if r < m then (M,M+2*r-2*m) else (M+2*m-2*r-3,M)) := by
  cases sz
  unfold point lo hi
  constructor <;> split <;> simp only [Prod.mk.injEq] <;> omega

private theorem ends {M m r : Nat} (sz : Size M m (r+1)) :
    Boundary M (lane M m r (span M m r)) (turn M m r) ∧
    Boundary M (lane M m (r+1) 0) (turn M m r) := by
  have he := endpoints (before sz)
  have hs := endpoints sz
  have hb := nonempty (before sz)
  have hf := sz.half
  have hr := sz.fits
  have hn := sz.room
  have h₀ : indexT M m r (span M m r) = if (r+m)%2 = 0 then hi M m r else lo m r := by
    unfold indexT span
    split <;> omega
  have h₁ : indexT M m (r+1) 0 = if (r+m)%2 = 0 then hi M m (r+1) else lo m (r+1) := by
    unfold indexT
    split <;> split <;> omega
  unfold lane turn
  rw [h₀,h₁]
  clear h₀ h₁ hb
  by_cases h : (r+m)%2 = 0
  · rw [if_pos h,if_pos h,if_pos h,he.2,hs.2]
    by_cases hr : r < m
    · have hr' : r+1 < m := by omega
      rw [if_pos hr, if_pos hr, if_pos hr']
      refine ⟨Or.inr (Or.inl ?_), Or.inr (Or.inl ?_)⟩
      all_goals simp only [true_and] <;> omega
    · have hr' : ¬ r+1 < m := by omega
      rw [if_neg hr, if_neg hr, if_neg hr']
      refine ⟨Or.inr (Or.inr (Or.inr ?_)), Or.inr (Or.inr (Or.inr ?_))⟩
      all_goals simp only [true_and] <;> omega
  · rw [if_neg h,if_neg h,if_neg h,he.1,hs.1]
    by_cases hr : r+1 < m
    · have hr' : r+1+1 < m := by omega
      rw [if_pos hr, if_pos hr, if_pos hr']
      refine ⟨Or.inr (Or.inr (Or.inl ?_)), Or.inr (Or.inr (Or.inl ?_))⟩
      all_goals simp only [true_and] <;> omega
    · have hr' : ¬ r+1+1 < m := by omega
      rw [if_neg hr, if_neg hr, if_neg hr']
      refine ⟨Or.inl ?_, Or.inl ?_⟩
      all_goals simp only [true_and] <;> omega

private theorem turn_shape {M m r : Nat} (sz : Size M m (r+1)) :
    let p := turn M m r
    ((p.1 = 0 ∨ p.1 = M+2) ∧ 2 ≤ p.2 ∧ p.2 ≤ M) ∨
    ((p.2 = 0 ∨ p.2 = M+2) ∧ 2 ≤ p.1 ∧ p.1 ≤ M) := by
  cases sz
  simp only [turn]
  repeat' split
  all_goals simp only [true_or, or_true, true_and] <;> omega

private theorem turn_inj {M m r s : Nat} (sz : Size M m (r+1)) (ss : Size M m (s+1))
    (e : turn M m r = turn M m s) : r = s := by
  cases sz; cases ss
  unfold turn at e
  repeat' split at e
  all_goals simp only [Prod.mk.injEq, true_and, and_true] at e <;> omega

private theorem disjoint {M m r s i : Nat} (hr : Size M m (r+1)) (hs : Size M m s)
    (hi : i ≤ span M m s) : turn M m r ≠ lane M m s i := by
  have h := turn_shape hr
  have hi' := (lane_on hs hi).1
  unfold Inside at hi'
  intro he
  rw [he] at h
  omega

private theorem lane_inj {M m r s i j : Nat} (hr : Size M m r) (hs : Size M m s)
    (hi : i ≤ span M m r) (hj : j ≤ span M m s)
    (e : lane M m r i = lane M m s j) : r=s ∧ i=j := by
  have h := lane_on hr hi
  have g := lane_on hs hj
  rw [e] at h
  unfold On at h g
  have ht : indexT M m r i = indexT M m s j := by omega
  rw [ht] at h
  have h' : r = s := by omega
  subst s
  refine ⟨rfl, ?_⟩
  have := nonempty hr
  unfold indexT at ht
  unfold span at hi hj
  split at ht <;> omega

def Used (M m r : Nat) (v : Point) : Prop :=
  (∃ s i, s ≤ r ∧ i ≤ span M m s ∧ v = lane M m s i) ∨ (∃ s, s < r ∧ v = turn M m s)

private theorem smaller {M m r s : Nat} (h : Size M m r) (g : s ≤ r) : Size M m s :=
  ⟨h.room, h.half, Nat.le_trans (Nat.add_le_add_right g _) h.fits⟩

private theorem fresh_turn {M m r : Nat} {v : Point} (sz : Size M m (r+1))
    (hu : Used M m r v) : v ≠ turn M m r := by
  rcases hu with ⟨s,i,h,g,rfl⟩|⟨s,h,rfl⟩
  · exact Ne.symm (disjoint sz (smaller sz (by omega)) g)
  · intro he
    have := turn_inj (smaller sz (by omega)) sz he
    omega

private theorem fresh_lane {M m r j : Nat} {v : Point} (sz : Size M m (r+1))
    (hu : Used M m r v) (hi : j ≤ span M m (r+1)) : v ≠ lane M m (r+1) j := by
  rcases hu with ⟨s,i,h,g,rfl⟩|⟨s,h,rfl⟩
  · intro he
    have := (lane_inj (smaller sz (by omega)) sz g hi he).1
    omega
  · exact disjoint (smaller sz (by omega)) sz hi

private theorem join {M m r : Nat} (sz : Size M m (r+1)) :
    Edge M (lane M m r (span M m r)) (turn M m r) ∧
    Edge M (turn M m r) (lane M m (r+1) 0) := by
  have g := turn_shape sz
  have ho : 2 ≤ (turn M m r).1 ∧ (turn M m r).1 ≤ M ∨
            2 ≤ (turn M m r).2 ∧ (turn M m r).2 ≤ M := by omega
  exact ⟨outer (lane_on (before sz) (Nat.le_refl _)).1 ho (ends sz).1,
    (outer (lane_on sz (Nat.zero_le _)).1 ho (ends sz).2).symm⟩

/-- Number of moves through the last vertex of lane r. -/
def total (M m : Nat) : Nat → Nat
  | 0 => span M m 0
  | r+1 => total M m r + 2 + span M m (r+1)

structure Prefix (M m r : Nat) (p : Nat → Point) : Prop where
  used : ∀ i, i ≤ total M m r → Used M m r (p i)
  simple : ∀ i j, i ≤ total M m r → j ≤ total M m r → p i = p j → i=j
  last : p (total M m r) = lane M m r (span M m r)
  ok : ∀ i, i < total M m r → Edge M (p i) (p (i+1))

private theorem makePrefix {M m r : Nat} (sz : Size M m r) : ∃ p, Prefix M m r p := by
  induction r with
  | zero =>
    refine ⟨lane M m 0, fun i h => Or.inl ⟨0,i, Nat.le_refl _,h,rfl⟩, ?_, rfl, ?_⟩
    · intro i j hi hj h
      exact (lane_inj sz sz hi hj h).2
    · exact fun _ h => move sz h
  | succ r ih =>
    obtain ⟨p,h⟩ := ih (before sz)
    let q := fun i =>
      if i ≤ total M m r then p i
      else if i = total M m r + 1 then turn M m r
      else lane M m (r+1) (i - (total M m r + 2))
    refine ⟨q, ?_, ?_, ?_, ?_⟩
    · intro i hi
      rw [total] at hi
      unfold q
      split
      · rename_i le
        rcases h.used i le with ⟨s,k,le',hk,he⟩|⟨s,lt,he⟩
        · exact Or.inl ⟨s,k,by omega,hk,he⟩
        · exact Or.inr ⟨s,by omega,he⟩
      · split
        · exact Or.inr ⟨r,by omega,rfl⟩
        · exact Or.inl ⟨r+1,_,Nat.le_refl _,by omega,rfl⟩
    · intro i j hi hj e
      rw [total] at hi hj
      unfold q at e
      split at e
      · rename_i li
        split at e
        · exact h.simple _ _ li (by omega) e
        · split at e
          · exact (fresh_turn sz (h.used i li) e).elim
          · exact (fresh_lane sz (h.used i li) (by omega) e).elim
      · split at e
        · split at e
          · exact (fresh_turn sz (h.used j (by omega)) e.symm).elim
          · split at e
            · omega
            · exact (disjoint sz sz (by omega) e).elim
        · split at e
          · exact (fresh_lane sz (h.used j (by omega)) (by omega) e.symm).elim
          · split at e
            · exact (disjoint sz sz (by omega) e.symm).elim
            · have := (lane_inj sz sz (by omega) (by omega) e).2
              omega
    · unfold q
      rw [total]
      split
      · omega
      · split
        · omega
        · congr 1; omega
    · intro i hi
      rw [total] at hi
      by_cases lt : i < total M m r
      · unfold q
        rw [if_pos (by omega), if_pos (by omega)]
        exact h.ok i lt
      by_cases eq : i = total M m r
      · subst i
        unfold q
        rw [if_pos (by omega), if_neg (by omega), if_pos rfl,h.last]
        exact (join sz).1
      by_cases mid : i = total M m r + 1
      · subst i
        unfold q
        rw [if_neg (by omega),if_pos rfl,if_neg (by omega),if_neg (by omega),
          show total M m r+1+1-(total M m r+2)=0 by omega]
        exact (join sz).2
      unfold q
      rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
          show i+1-(total M m r+2)=i-(total M m r+2)+1 by omega]
      exact move sz (by omega)

private theorem built {M m r : Nat} (sz : Size M m r) :
    ∃ p, Path (M+3) (total M m r) p := by
  obtain ⟨p,h⟩ := makePrefix sz
  refine ⟨p, ?_, h.simple, fun i hi => (h.ok i hi).1, ?_⟩
  · intro i hi
    rcases h.used i hi with ⟨s,k,le,hk,e⟩|⟨s,lt,e⟩
    · rw [e]
      have g := (lane_on (smaller sz le) hk).1
      unfold Inside at g
      omega
    · rw [e]
      have g := turn_shape (smaller sz (show s+1 ≤ r by omega))
      omega
  · intro i j hi hj x a b c d h₁ h₂
    exact compatible sz.room ((h.ok i hi).2 x a b h₁) ((h.ok j hj).2 x c d h₂)

/-- Total through r lanes with the last two connecting moves provisionally included. -/
def count (M m r : Nat) : Int :=
  let a := (M : Int)
  let h := (m : Int)
  let k := (r : Int)
  k*(2*a-4+2*k-4*h) +
  if r<m then 0 else 1 - (k-h)*(4*(k-h)+2)

private theorem increment {M m r : Nat} (sz : Size M m r) :
    count M m (r+1) = count M m r + (span M m r : Int) + 2 := by
  cases sz
  have e : (span M m r : Int) =
      if r+1 < m then 2*(M:Int)-4+4*r-4*m
      else if r < m then 2*(M:Int)-7 else 2*(M:Int)-10-4*r+4*m := by
    unfold span hi lo
    repeat' split
    all_goals omega
  rw [e]
  simp only [count, Int.natCast_add, Int.natCast_one]
  by_cases h : r+1 < m
  · have h' : r < m := by omega
    simp only [if_pos h, if_pos h']
    grind
  by_cases h' : r < m
  · simp only [if_neg h, if_pos h']
    have he : m=r+1 := by omega
    rw [he]
    grind
  simp only [if_neg h, if_neg h']
  grind

private theorem total_count {M m r : Nat} (sz : Size M m r) :
    (total M m r : Int) + 2 = count M m (r+1) := by
  induction r with
  | zero =>
    have hm : 0 < m := by cases sz; omega
    rw [increment sz, total]
    simp [count, hm]
  | succ r ih =>
    rw [increment sz, total, ← ih (before sz)]
    omega

private theorem full_count {M m r : Nat} (sz : Size M m r) (er : r+4=M) :
    total M m r + 11*(M+3) = (M+3)*(M+3)+29 := by
  have e := total_count sz
  have h : ¬ r+1 < m := by cases sz; omega
  have h' : M=2*m+2 ∨ M=2*m+3 := by cases sz; omega
  simp only [count, if_neg h, Int.natCast_add, Int.natCast_one] at e
  have air : (r : Int) + 4 = M := by omega
  have hc : (M : Int) = 2*m+2 ∨ (M : Int)=2*m+3 := by omega
  have eq : (total M m r : Int) + 11*(M+3) = (M+3:Int)*(M+3)+29 := by
    rcases hc with g|g <;> grind
  apply Int.ofNat_inj.mp
  simpa using eq

/-- Every square board of side n≥7 admits an uncrossed path with n²−11n+29 moves. -/
theorem lower_bound (n : Nat) (h : 7 ≤ n) : ∃ p, Path n (n*n+29-11*n) p := by
  let M := n-3
  let m := (M-2)/2
  let r := M-4
  have sz : Size M m r := ⟨by omega, rfl, by omega⟩
  have hs := built sz
  have ht := full_count sz (by omega)
  rw [show M+3=n by omega] at hs ht
  rw [show n*n+29-11*n=total M m r by omega]
  exact hs

#print axioms lower_bound
end Uncrossed.Dense
