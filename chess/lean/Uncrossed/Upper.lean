import Uncrossed
/-!
An upper bound for A003192. Each nonterminal boundary visit uses two
inward moves. Cut them one row inward. Their span contains a closed
unit interval centered at an interior column. The intervals assigned
to distinct visits are disjoint.
-/
namespace Uncrossed.Rim

set_option maxHeartbeats 1400000

def Adj (p : Nat → Point) (k : Nat) (u v : Point) : Prop :=
  ∃ i, i < k ∧ ((u = p i ∧ v = p (i+1)) ∨ (v = p i ∧ u = p (i+1)))

def Ordered (a b c d : Nat) : Prop :=
  ((a ≤ c ∧ b ≤ d) ∨ (c ≤ a ∧ d ≤ b)) ∧ (a = c → a%2=1 → b=d)

private theorem adjacent_order {n k : Nat} {p : Nat → Point} (h : Path n k p)
    {u v s t : Point} (h₁ : Adj p k u v) (h₂ : Adj p k s t)
    {x a b c d : Nat} (ha : Piece u v x a b) (hb : Piece s t x c d) : Ordered a b c d := by
  obtain ⟨i,hi,g⟩ := h₁
  obtain ⟨j,hj,f⟩ := h₂
  apply h.order i j hi hj x a b c d
  · rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ha
    · exact Or.symm ha
  · rcases f with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hb
    · exact Or.symm hb

/-- Doubled tangential coordinate after one step in the inward direction. -/
def hit (p q : Point) := if p.2+1 = q.2 ∨ q.2+1=p.2 then 2*q.1 else p.1+q.1

def Ahead (u v : Nat) : Prop := u ≤ v ∧ (u=v → u%2=0)

private theorem horizontal {p q s t : Point} (h : Knight p q) (g : Knight s t)
    (he : p.2=s.2) (hi : p.1<s.1) (hd : (p.2<q.2 ∧ s.2<t.2) ∨ (q.2<p.2 ∧ t.2<s.2))
    (hw : ¬ Ahead (hit p q) (hit s t)) :

    ∃ x a b c d, Piece p q x a b ∧ Piece s t x c d ∧ ¬ Ordered a b c d := by

  unfold Knight at h g
  unfold Ahead hit at hw
  unfold Ordered Piece Forward
  rcases h with ⟨a|a,b⟩|⟨a|a,b⟩ <;> rcases g with ⟨c|c,d⟩|⟨c|c,d⟩
  all_goals repeat' split at hw
  all_goals try solve | exfalso; omega
  · refine ⟨p.1, 2*p.2, 2*q.2, 2*t.2, 2*s.2, ?_, ?_, ?_⟩
    · left; left; omega
    · right; left; omega
    · omega
  · by_cases h1 : p.1+1=s.1
    · refine ⟨p.1, 2*p.2, 2*q.2, (s.2+t.2), 2*s.2, ?_, ?_, ?_⟩
      · left; left; omega
      · right; right; refine ⟨by omega, Or.inr ?_⟩; omega
      · omega
    · refine ⟨p.1, 2*p.2, 2*q.2, 2*t.2, (s.2+t.2), ?_, ?_, ?_⟩
      · left; left; omega
      · right; right; refine ⟨by omega, Or.inl ?_⟩; omega
      · omega
  · refine ⟨(p.1-1), 2*q.2, 2*p.2, 2*t.2, (s.2+t.2), ?_, ?_, ?_⟩
    · right; left; omega
    · right; right; refine ⟨by omega, Or.inl ?_⟩; omega
    · omega
  · refine ⟨(p.1+1), (p.2+q.2), 2*q.2, 2*s.2, 2*t.2, ?_, ?_, ?_⟩
    · left; right; refine ⟨by omega, Or.inr ?_⟩; omega
    · left; left; omega
    · omega
  · by_cases h1 : p.1+1=s.1
    · refine ⟨p.1, 2*p.2, (p.2+q.2), 2*t.2, 2*s.2, ?_, ?_, ?_⟩
      · left; right; refine ⟨by omega, Or.inl ?_⟩; omega
      · right; left; omega
      · omega
    · refine ⟨(p.1+1), (p.2+q.2), 2*q.2, 2*t.2, 2*s.2, ?_, ?_, ?_⟩
      · left; right; refine ⟨by omega, Or.inr ?_⟩; omega
      · right; left; omega
      · omega
  · by_cases h1 : p.1+1=s.1
    · refine ⟨p.1, 2*p.2, (p.2+q.2), (s.2+t.2), 2*s.2, ?_, ?_, ?_⟩
      · left; right; refine ⟨by omega, Or.inl ?_⟩; omega
      · right; right; refine ⟨by omega, Or.inr ?_⟩; omega
      · omega
    by_cases h2 : p.1+2=s.1
    · refine ⟨(p.1+1), (p.2+q.2), 2*q.2, (s.2+t.2), 2*s.2, ?_, ?_, ?_⟩
      · left; right; refine ⟨by omega, Or.inr ?_⟩; omega
      · right; right; refine ⟨by omega, Or.inr ?_⟩; omega
      · omega
    · refine ⟨(p.1+1), (p.2+q.2), 2*q.2, 2*t.2, (s.2+t.2), ?_, ?_, ?_⟩
      · left; right; refine ⟨by omega, Or.inr ?_⟩; omega
      · right; right; refine ⟨by omega, Or.inl ?_⟩; omega
      · omega

def view (b : Bool) (u : Point) : Point := if b then (u.2,u.1) else u

private theorem inside {p : Nat → Point} {n k i : Nat} (h : Path n k p)
    (hi : i ≤ k) (b : Bool) : (view b (p i)).1 < n ∧ (view b (p i)).2 < n := by
  cases b <;> simp only [view, Bool.false_eq_true, if_false, if_true]
  · exact h.inside i hi
  · exact (h.inside i hi).symm

private theorem adjacent {p : Nat → Point} {n k : Nat} {u v : Point} (h : Path n k p)
    (hu : Adj p k u v) (b : Bool) : Knight (view b u) (view b v) := by
  obtain ⟨i,hi,g⟩ := hu
  have m := h.move i hi
  unfold Knight at m ⊢
  cases b <;> rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  all_goals simp only [view, Bool.false_eq_true, if_false, if_true] <;> omega

private theorem vertical {u v s t : Point} {p : Nat → Point} {n k : Nat}
    (h : Path n k p) (ha : Adj p k u v) (hb : Adj p k s t)
    (he : u.1=s.1) (hi : u.2<s.2) (hd : (u.1<v.1 ∧ s.1<t.1) ∨ (v.1<u.1 ∧ t.1<s.1)) :
    Ahead (hit (view true u) (view true v)) (hit (view true s) (view true t)) := by
  have h₁ : Knight u v := adjacent h ha false
  have h₂ : Knight s t := adjacent h hb false
  unfold Knight at h₁ h₂
  let a := hit (view true u) (view true v)
  let b := hit (view true s) (view true t)
  change Ahead a b
  rcases hd with f|f
  · have h₃ : Piece u v u.1 (2*u.2) a := by
      left
      simp only [Forward, a, hit, view, if_true, true_and]
      split
      · left; omega
      · right; exact ⟨by omega, Or.inl (by omega)⟩
    have h₄ : Piece s t u.1 (2*s.2) b := by
      left
      simp only [Forward, b, hit, view, if_true, true_and]
      split
      · left; omega
      · right; exact ⟨by omega, Or.inl (by omega)⟩
    have h₅ := adjacent_order h ha hb h₃ h₄
    unfold Ordered at h₅
    refine ⟨by omega,?_⟩
    intro ab
    by_cases even : a%2=0
    · exact even
    have h₆ : Piece u v (u.1+1) a (2*v.2) := by
      left; right
      refine ⟨?_, Or.inr ?_⟩
      · simp only [a, hit, view, if_true] at even
        split at even <;> omega
      · simp only [a, hit, view, if_true, true_and, and_true] at even ⊢
        split at even <;> split <;> omega
    have h₇ : Piece s t (u.1+1) b (2*t.2) := by
      have odd : b%2 ≠ 0 := ab ▸ even
      left; right
      refine ⟨?_, Or.inr ?_⟩
      · simp only [b, hit, view, if_true] at odd
        split at odd <;> omega
      · simp only [b, hit, view, if_true, and_true] at odd ⊢
        split at odd <;> split <;> omega
    have h₈ := adjacent_order h ha hb h₆ h₇
    unfold Ordered at h₈
    have av : a=u.2+v.2 := by simp only [a, hit, view, if_true] at even ⊢; split at even <;> split <;> omega
    have bv : b=s.2+t.2 := by
      have odd : b%2 ≠ 0 := ab ▸ even
      simp only [b, hit, view, if_true] at odd ⊢
      split at odd <;> split <;> omega
    omega
  · have h₃ : Piece u v (u.1-1) a (2*u.2) := by
      right
      simp only [Forward, a, hit, view, if_true, and_true]
      split
      · left; omega
      · right; exact ⟨by omega, Or.inr (by omega)⟩
    have h₄ : Piece s t (u.1-1) b (2*s.2) := by
      right
      simp only [Forward, b, hit, view, if_true, and_true]
      split
      · left; omega
      · right; exact ⟨by omega, Or.inr (by omega)⟩
    have h₅ := adjacent_order h ha hb h₃ h₄
    unfold Ordered at h₅
    unfold Ahead
    omega

private theorem ahead {u v s t : Point} {p : Nat → Point} {n k : Nat}
    (h : Path n k p) (ha : Adj p k u v) (hb : Adj p k s t) (b : Bool)
    (he : (view b u).2=(view b s).2) (hi : (view b u).1<(view b s).1)
    (hd : ((view b u).2<(view b v).2 ∧ (view b s).2<(view b t).2) ∨
          ((view b v).2<(view b u).2 ∧ (view b t).2<(view b s).2)) :
    Ahead (hit (view b u) (view b v)) (hit (view b s) (view b t)) := by
  cases b
  · apply Classical.byContradiction
    intro hf
    obtain ⟨_,_,_,_,_,h₁,h₂,g⟩ := horizontal (adjacent h ha false) (adjacent h hb false) he hi hd hf
    exact g (adjacent_order h ha hb h₁ h₂)
  · exact vertical h ha hb he hi hd

private theorem view_inj {b : Bool} {p q : Point} (h : view b p = view b q) : p=q := by
  cases b <;> simp only [view, Bool.false_eq_true, if_false, if_true, Prod.mk.injEq] at h
  · exact h
  · exact Prod.ext h.2 h.1

private theorem centers {p q r : Point} {n : Nat} (hq : Knight p q) (hr : Knight p r)
    (x : p.1 < n) (y : q.1 < n) (z : r.1 < n)
    (h : (p.2<q.2 ∧ p.2<r.2) ∨ (q.2<p.2 ∧ r.2<p.2)) (hg : q ≠ r) :
    ∃ c, 1 ≤ c ∧ c+1<n ∧
      ((hit p q+1 ≤ 2*c ∧ 2*c+1 ≤ hit p r) ∨ (hit p r+1 ≤ 2*c ∧ 2*c+1 ≤ hit p q)) := by
  have ne : q.1 ≠ r.1 := by
    unfold Knight at hq hr
    intro e
    exact hg (Prod.ext e (by omega))
  unfold Knight at hq hr
  unfold hit
  by_cases hl : q.1 < p.1 ∧ r.1 < p.1
  · refine ⟨p.1-1, by omega, by omega, ?_⟩
    repeat' split
    all_goals omega
  by_cases ht : p.1 < q.1 ∧ p.1 < r.1
  · refine ⟨p.1+1, by omega, by omega, ?_⟩
    repeat' split
    all_goals omega
  refine ⟨p.1, by omega, by omega, ?_⟩
  repeat' split
  all_goals omega

def AtSide (n : Nat) (p : Point) : Prop := p.2=0 ∨ p.2+1=n

def Reserved (n k : Nat) (p : Nat → Point) (b : Bool) (u : Point) (c : Nat) : Prop :=
  AtSide n (view b u) ∧ 1 ≤ c ∧ c+1<n ∧
  ∃ l r, Adj p k u l ∧ Adj p k u r ∧
    hit (view b u) (view b l)+1 ≤ 2*c ∧ 2*c+1 ≤ hit (view b u) (view b r)

private theorem reserve {p : Nat → Point} {n k i : Nat} (h : Path n k p)
    (b : Bool) (hi : 0 < i) (ht : i < k) (hs : AtSide n (view b (p i))) :
    ∃ c, Reserved n k p b (p i) c := by
  have a : Adj p k (p i) (p (i-1)) :=
    ⟨i-1,by omega,Or.inr ⟨rfl,by rw [show i-1+1=i by omega]⟩⟩
  have d : Adj p k (p i) (p (i+1)) := ⟨i,ht,Or.inl ⟨rfl,rfl⟩⟩
  have hl := adjacent h a b
  have hr := adjacent h d b
  have u := inside h (show i-1 ≤ k by omega) b
  have v := inside h (show i+1 ≤ k by omega) b
  have ne : view b (p (i-1)) ≠ view b (p (i+1)) := by
    intro e
    have f := h.simple _ _ (by omega) (by omega) (view_inj e)
    omega
  have side := hs
  unfold AtSide at side
  obtain ⟨c,lc,hc,g⟩ := centers hl hr (inside h (by omega) b).1 u.1 v.1
    (by unfold Knight at hl hr; omega) ne
  refine ⟨c,hs,lc,hc,?_⟩
  cases g with
  | inl h₁ => exact ⟨_,_,a,d,h₁⟩
  | inr h₂ => exact ⟨_,_,d,a,h₂⟩

private theorem contained {p : Nat → Point} {n k : Nat} (h : Path n k p)
    {u v : Point} (a : Adj p k u v) (b : Bool) : (view b v).2 < n := by
  obtain ⟨i,hi,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := a
  · exact (inside h (show i+1 ≤ k by omega) b).2
  · exact (inside h (show i ≤ k by omega) b).2

private theorem separate {p : Nat → Point} {n k c d : Nat} (h : Path n k p)
    {u v : Point} {b : Bool} (f : Reserved n k p b u c) (g : Reserved n k p b v d)
    (he : (view b u).2=(view b v).2) (hi : (view b u).1<(view b v).1) :
    c+2 ≤ d := by
  obtain ⟨hs,_,_,_,_,_,a,_,s⟩ := f
  obtain ⟨_,_,_,_,_,e,_,t,_⟩ := g
  have hd := contained h a b
  have hz := contained h e b
  have h₁ := adjacent h a b
  have h₂ := adjacent h e b
  unfold AtSide at hs
  unfold Knight at h₁ h₂
  have w := ahead h a e b he hi (by omega)
  unfold Ahead at w
  omega

/-- Opposite sides use separate ranges of slots. -/
def sideSlot (n : Nat) (b : Bool) (u : Point) (c : Nat) :=
  (if b then 2*((n-1)/2) else 0) +
  (if (view b u).2=0 then 0 else ((n-1)/2)) + (c-1)/2

private theorem slot_lt {n k c : Nat} {p : Nat → Point} {b : Bool} {u : Point}
    (h : Reserved n k p b u c) : sideSlot n b u c < 4*((n-1)/2) := by
  obtain ⟨_,a,d,_⟩ := h
  unfold sideSlot
  split <;> split <;> omega

private theorem side_inj {n k c d : Nat} {p : Nat → Point} {b g : Bool} {u v : Point}
    (h : Path n k p) (a : Reserved n k p b u c) (e : Reserved n k p g v d)
    (he : sideSlot n b u c = sideSlot n g v d) : u=v := by
  have t := a.2.1
  have w := a.2.2.1
  have s := e.2.1
  have r := e.2.2.1
  have z := a.1
  have z' := e.1
  unfold AtSide at z z'
  unfold sideSlot at he
  have eq : b = g := by
    cases b <;> cases g <;> try rfl
    all_goals simp only [Bool.false_eq_true, if_false, if_true] at he
    all_goals repeat' split at he
    all_goals omega
  subst g
  have f : (view b u).2 = (view b v).2 ∧ (c-1)/2=(d-1)/2 := by
    repeat' split at he
    all_goals omega
  apply view_inj (b:=b)
  refine Prod.ext ?_ f.1
  by_cases l : (view b u).1 < (view b v).1
  · have := separate h a e f.1 l
    omega
  by_cases l' : (view b v).1 < (view b u).1
  · have := separate h e a f.1.symm l'
    omega
  omega

def Interior (n : Nat) (u : Point) : Prop :=
  1 ≤ u.1 ∧ u.1+1<n ∧ 1 ≤ u.2 ∧ u.2+1<n

def cell (n : Nat) (u : Point) := (u.1-1) + (u.2-1)*(n-2)

private theorem cell_lt {n : Nat} {u : Point} (h : Interior n u) :
    cell n u < (n-2)*(n-2) := by
  unfold Interior at h
  have e := Nat.mul_le_mul_right (n-2) (show u.2 ≤ n-2 by omega)
  rw [show u.2=(u.2-1)+1 by omega, Nat.add_mul, Nat.one_mul] at e
  unfold cell
  omega

private theorem cell_inj {n : Nat} {u v : Point} (h : Interior n u) (g : Interior n v)
    (he : cell n u = cell n v) : u=v := by
  unfold Interior at h g
  have hn : 0<n-2 := by omega
  have ht : u.1-1<n-2 := by omega
  have hs : v.1-1<n-2 := by omega
  unfold cell at he
  have q := congrArg (fun x => x/(n-2)) he
  have r := congrArg (fun x => x%(n-2)) he
  simp only [Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt ht, Nat.div_eq_of_lt hs] at q
  simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt hs] at r
  exact Prod.ext (by omega) (by omega)

def Slot (n k : Nat) (p : Nat → Point) (u : Point) (j : Nat) : Prop :=
  (Interior n u ∧ j = cell n u) ∨
  (∃ b c, Reserved n k p b u c ∧ j = (n-2)*(n-2) + sideSlot n b u c)

private theorem slot_exists {n k i : Nat} {p : Nat → Point} (h : Path n k p)
    (hi : 0<i) (ht : i<k) : ∃ j, Slot n k p (p i) j := by
  by_cases hs : AtSide n (view false (p i))
  · obtain ⟨c,v⟩ := reserve h false hi ht hs
    exact ⟨_, Or.inr ⟨false,c,v,rfl⟩⟩
  by_cases hv : AtSide n (view true (p i))
  · obtain ⟨c,v⟩ := reserve h true hi ht hv
    exact ⟨_, Or.inr ⟨true,c,v,rfl⟩⟩
  have := h.inside i (by omega)
  simp only [AtSide, view, Bool.false_eq_true, if_true, if_false] at hs hv
  exact ⟨_, Or.inl ⟨by unfold Interior; omega,rfl⟩⟩

private theorem slot_inj {n k j : Nat} {p : Nat → Point} {u v : Point} (h : Path n k p)
    (a : Slot n k p u j) (e : Slot n k p v j) : u=v := by
  rcases a with ⟨a,rfl⟩|⟨b,c,a,rfl⟩ <;> rcases e with ⟨e,m⟩|⟨g,d,e,m⟩
  · exact cell_inj a e m
  · have := cell_lt a; omega
  · have := cell_lt e; omega
  · exact side_inj h a e (Nat.add_left_cancel m)

/-- An injection from a to b numbered slots forces a ≤ b. -/
private theorem pigeon {a b : Nat} (f : Nat → Nat) (bound : ∀ i, i < a → f i < b)
    (inj : ∀ i j, i < a → j < a → f i=f j → i=j) : a ≤ b := by
  induction a generalizing b f with
  | zero => omega
  | succ a ih =>
    have hlast := bound a (by omega)
    let g := fun i => if f i < f a then f i else f i-1
    have ne : ∀ i, i < a → f i ≠ f a := by
      intro i h eq
      have := inj i a (by omega) (by omega) eq
      omega
    have bg : ∀ i, i<a → g i < b-1 := by
      intro i h
      have := bound i (by omega)
      have hn := ne i h
      unfold g
      split <;> omega
    have ig : ∀ i j, i<a → j<a → g i=g j → i=j := by
      intro i j hi hj eq
      have n₁ := ne i hi
      have n₂ := ne j hj
      apply inj i j (by omega) (by omega)
      unfold g at eq
      split at eq <;> split at eq <;> omega
    have := ih g bg ig
    omega

/-- A path has at most one more move than its number of nonterminal visits. -/
theorem upper_bound {n k : Nat} {p : Nat → Point} (h : Path n k p) :
    k ≤ (n-2)*(n-2) + 4*((n-1)/2) + 1 := by
  have hs : ∀ i, i < k-1 → ∃ j, Slot n k p (p (i+1)) j :=
    fun i hi => slot_exists h (by omega) (by omega)
  let f := fun i => if hlt : i < k-1 then Classical.choose (hs i hlt) else 0
  have used : ∀ i, i < k-1 → Slot n k p (p (i+1)) (f i) := by
    intro i hi
    unfold f
    rw [dif_pos hi]
    exact Classical.choose_spec (hs i hi)
  have hb : ∀ i, i < k-1 → f i < (n-2)*(n-2) + 4*((n-1)/2) := by
    intro i hi
    rcases used i hi with ⟨a,e⟩|⟨b,c,a,e⟩
    · have := cell_lt a; omega
    · have := slot_lt a; omega
  have hg : ∀ i j, i<k-1 → j<k-1 → f i=f j → i=j := by
    intro i j hi hj eq
    have hi' := used i hi
    rw [eq] at hi'
    have hm := slot_inj h hi' (used j hj)
    have := h.simple _ _ (by omega) (by omega) hm
    omega
  have := pigeon f hb hg
  omega

#print axioms upper_bound
end Uncrossed.Rim
