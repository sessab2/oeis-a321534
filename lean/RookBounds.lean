import Std

/-!
Integer parts of the A321534 argument.

All sums run over half-open intervals. The short-interval condition used here
is established in RookIntervals. RookGoodList provides the lower bound for
boards of side length at least 800.
-/

namespace RookBounds

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total f n + f n

theorem total_succ (f : Nat → Nat) (n : Nat) : total f (n+1) = total f n + f n := rfl

theorem total_mono (f : Nat → Nat) {a b : Nat} (h : a ≤ b) :
    total f a ≤ total f b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem total_add {f g h : Nat → Nat} (e : ∀ b, f b = g b + h b) (m : Nat) :
    total f m = total g m + total h m := by
  induction m with
  | zero => rfl
  | succ b ih =>
    rw [total_succ f b, total_succ g b, total_succ h b, e b]
    omega

/-- Convert an indicator sum to the size of the corresponding list.
Used both for reduced residues and for new directions after a swap. -/
theorem total_indicator (p : Nat → Prop) [DecidablePred p] (m : Nat) :
    total (fun i => if p i then 1 else 0) m =
    ((List.range m).filter (fun i => decide (p i))).length := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [total_succ _ m, ih, List.range_succ]
    by_cases h : p m <;> simp [List.filter_append, h]

theorem total_at (f : Nat → Nat) {a b : Nat} (h : a < b) :
    total f a + f a ≤ total f b :=
  total_mono f (a := a+1) h

theorem total_two (f : Nat → Nat) {x y b : Nat} (h : x < y) (k : y < b) :
    f x + f y ≤ total f b := by
  have hx := total_at f h
  have hy := total_at f k
  omega

theorem total_four (f : Nat → Nat) {x y z w b : Nat}
    (h : x < y) (i : y < z) (j : z < w) (k : w < b) :
    f x + f y + f z + f w ≤ total f b := by
  have hx := total_at f h
  have hy := total_at f i
  have hz := total_at f j
  have hw := total_at f k
  omega

def phi (q : Nat) := total (fun a => if Nat.gcd a q = 1 then 1 else 0) q

def residues (q : Nat) := (List.range q).filter fun a => decide (Nat.gcd a q = 1)

theorem mem_residues {a q : Nat} : a ∈ residues q ↔ a < q ∧ Nat.gcd a q = 1 := by
  simp [residues]

theorem phi_eq_length (q : Nat) : phi q = (residues q).length :=
  total_indicator (fun a => Nat.gcd a q = 1) q

theorem phi_le (q : Nat) : phi q ≤ q := by
  rw [phi_eq_length]
  exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_range)

def halfCap (φ : Nat → Nat) (n : Nat) :=
  total (fun q => min (φ q) (n-q+(n-q)%2)) n

def diagCap (φ : Nat → Nat) (n : Nat) :=
  total (fun q => min (φ q) (n-q)) n

def halfTerm (φ : Nat → Nat) (n q : Nat) :=
  if n ≤ 2*q then φ q - 2*(n-q) - 4 else 0

def half (φ : Nat → Nat) (n : Nat) := total (halfTerm φ n) n

def cost (φ : Nat → Nat) (B q : Nat) := B + 2 - φ q + 4*(B-q+1)

def diagTerm (φ : Nat → Nat) (B r q : Nat) :=
  if B < 2*q then r - cost φ B q else 0

def diag (φ : Nat → Nat) (B r : Nat) := total (diagTerm φ B r) (B+1)

def scoreLimit (n r : Nat) := 1 + r * (2*n-r-2) / 4

/--
Short intervals with a large number of coprime residues. Take x = m/125 ≥ 3872.
The hypothesis requests q in (x,x+x/128] with φ(q) ≥ 0.98 q.
-/
def ShortIntervals (φ : Nat → Nat) : Prop :=
  ∀ m : Nat, 125 * 3872 ≤ m →
  ∃ q : Nat, m < 125*q ∧ 128*(125*q-m) ≤ m ∧ 49*q ≤ 50*φ q

theorem interval {φ : Nat → Nat} (short : ShortIntervals φ)
    {m B : Nat} (lo : 125*3872 ≤ m) (hi : m ≤ 125*B) :
    ∃ q : Nat, m < 125*q ∧ 125*q ≤ m+B ∧ 49*q ≤ 50*φ q := by
  obtain ⟨q, hq, hgap, heq⟩ := short m lo
  exact ⟨q, hq, by omega, heq⟩

/-- If (1) applies, a half-turn is ruled out on all boards of size at least 4001. -/
theorem half_large {φ : Nat → Nat} (short : ShortIntervals φ)
    {n : Nat} (hn : 4001 ≤ n) : 3*(n-1) < half φ n := by
  let B := n-1
  obtain ⟨a, ha, ha', ea⟩ := interval short (m := 124*B) (B := B) (by omega) (by omega)
  obtain ⟨b, hb, hb', eb⟩ := interval short (m := 123*B) (B := B) (by omega) (by omega)
  obtain ⟨c, hc, hc', ec⟩ := interval short (m := 122*B) (B := B) (by omega) (by omega)
  obtain ⟨d, hd, hd', ed⟩ := interval short (m := 121*B) (B := B) (by omega) (by omega)
  have h := total_four (halfTerm φ n) (x:=d) (y:=c) (z:=b) (w:=a) (b:=n)
      (by omega) (by omega) (by omega) (by omega)
  have step (q : Nat) (h1 : 121*B < 125*q) (h2 : 125*q ≤ 125*B)
      (e : 49*q ≤ 50*φ q) : 3*B < 4*halfTerm φ n q := by
    unfold halfTerm
    rw [if_pos (show n ≤ 2*q by omega)]
    omega
  have a1 := step a (by omega) (by omega) ea
  have b1 := step b (by omega) (by omega) eb
  have c1 := step c (by omega) (by omega) ec
  have d1 := step d (by omega) (by omega) ed
  unfold half
  omega

/-- Two cheap terms of (2) suffice for all B at least 4000. -/
theorem diag_large {φ : Nat → Nat} (short : ShortIntervals φ)
    {B r : Nat} (hB : 4000 ≤ B) (hr : 2 ≤ r)
    (hswap : diag φ B r ≤ r-2) : 6*r < B+1 := by
  obtain ⟨a, ha, ha', ea⟩ := interval short (m := 124*B) (B := B) (by omega) (by omega)
  obtain ⟨b, hb, hb', eb⟩ := interval short (m := 123*B) (B := B) (by omega) (by omega)
  have h := total_two (diagTerm φ B r) (x:=b) (y:=a) (b:=B+1) (by omega) (by omega)
  have a1 : 1000*r < 1000*diagTerm φ B r a + 62*B := by
    unfold diagTerm
    rw [if_pos (show B < 2*a by omega)]
    unfold cost
    omega
  have b1 : 1000*r < 1000*diagTerm φ B r b + 103*B := by
    unfold diagTerm
    rw [if_pos (show B < 2*b by omega)]
    unfold cost
    omega
  unfold diag at hswap
  omega

/-- A violation of (2) persists at larger r. The trace makes the slope argument
    precise even when one or both truncated terms are zero. -/
theorem diag_growth (φ : Nat → Nat) {B t r : Nat} (ht : t ≤ r) (m : Nat) :
    let a := total (diagTerm φ B t) m
    let b := total (diagTerm φ B r) m
    a = 0 ∨ a + r ≤ b + t := by
  induction m with
  | zero => exact Or.inl rfl
  | succ m ih =>
    dsimp only at ih ⊢
    rw [total_succ (diagTerm φ B t) m, total_succ (diagTerm φ B r) m]
    unfold diagTerm
    unfold diagTerm at ih
    by_cases h : B < 2*m
    · rw [if_pos h, if_pos h]
      omega
    · rw [if_neg h, if_neg h]
      omega

theorem diag_threshold {φ : Nat → Nat} {B r t : Nat}
    (hcap : r ≤ B+1) (hswap : diag φ B r ≤ r-2)
    (ht : 2 ≤ t) (hcheck : B+1 < t ∨ t-2 < diag φ B t) : r < t := by
  by_cases h : t ≤ r
  · have step := diag_growth φ (B:=B) h (B+1)
    unfold diag at hswap hcheck
    dsimp only at step
    omega
  · omega

/-- A piecewise upper bound for the number of nonfixed indices, used for
    board sizes 150..799. The finite checker tests the cuts directly. -/
def cut (n : Nat) :=
  if n ≤ 178 then 72 else if n ≤ 208 then 76 else if n ≤ 219 then 80
  else if n ≤ 220 then 84 else if n ≤ 304 then 90 else if n ≤ 306 then 98
  else if n ≤ 336 then 100 else if n ≤ 417 then 102 else if n ≤ 418 then 106
  else if n ≤ 520 then 112 else if n ≤ 540 then 114 else if n ≤ 546 then 122
  else if n ≤ 640 then 128 else 132

theorem scoreLimit_mono {n r R : Nat} (hr : r ≤ R) (hR : R < n) :
    scoreLimit n r ≤ scoreLimit n R := by
  let b := 2*n-R-2
  have h : r ≤ b := by omega
  have e : 2*n-r-2 = b+(R-r) := by omega
  have step : r*(2*n-r-2) ≤ R*b := by
    have k := Nat.mul_le_mul_right (R-r) h
    have t : R*b = r*b + b*(R-r) := by
      rw [Nat.mul_comm b (R-r), ← Nat.add_mul, Nat.add_sub_of_le hr]
    rw [e, Nat.mul_add, t]
    omega
  change r*(2*n-r-2) ≤ R*(2*n-R-2) at step
  unfold scoreLimit
  omega

/-- Arithmetic consequence of (3) and a sufficient lower bound for the optimum. -/
theorem many_moved {n r S : Nat} (hs : S ≤ scoreLimit n r)
    (hl : n*n+12 < 12*S) : n < 6*r := by
  by_cases h : 6*r ≤ n
  · have h1 := Nat.mul_le_mul_right n h
    rw [Nat.mul_assoc 6 r n] at h1
    have h2 := Nat.mul_le_mul_left r (show 2*n-r-2 ≤ 2*n by omega)
    rw [Nat.mul_left_comm r 2 n] at h2
    unfold scoreLimit at hs
    omega
  · omega

theorem total_pointwise {f g : Nat → Nat} (h : ∀ q, f q ≤ g q) (n : Nat) :
    total f n ≤ total g n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [total_succ f n, total_succ g n]
    exact Nat.add_le_add ih (h n)

theorem diagCap_le_halfCap (φ : Nat → Nat) (n : Nat) :
    diagCap φ n ≤ halfCap φ n := by
  unfold diagCap halfCap
  apply total_pointwise
  intro q
  omega

private def marked (p a : Nat) : Nat := if a % p = 0 then 1 else 0

private theorem marked_exact {p : Nat} (hp : 0 < p) (n : Nat) :
    p * total (marked p) (n+1) + n % p = n+p := by
  induction n with
  | zero => simp [total, marked]
  | succ n ih =>
    change p * (total (marked p) (n+1) + marked p (n+1)) + (n+1)%p = n+1+p
    have nextMod : (n+1)%p = (n%p+1)%p := by rw [Nat.mod_add_mod]
    have h := Nat.mod_lt n hp
    rw [Nat.mul_add]
    by_cases e : n%p + 1 = p
    · rw [e, Nat.mod_self] at nextMod
      rw [show marked p (n+1) = 1 by simp [marked, nextMod], Nat.mul_one]
      omega
    · rw [Nat.mod_eq_of_lt (show n%p+1 < p by omega)] at nextMod
      have hpos : (n+1)%p ≠ 0 := by omega
      rw [show marked p (n+1) = 0 by simp [marked, hpos], Nat.mul_zero]
      omega

private theorem marked_bound {a p : Nat} (hp : 0 < p) (le : a ≤ p) (n : Nat) :
    a * total (marked p) n ≤ n+a := by
  cases n with
  | zero => simp [total]
  | succ n =>
    have h := marked_exact hp n
    have k := Nat.mul_le_mul_right (total (marked p) (n+1)-1) le
    rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_one, Nat.mul_one] at k
    omega

private theorem coprime_residue {x p : Nat} (hp : 0 < p)
    (prim : ∀ a : Nat, 0 < a → a < p → Nat.gcd a p = 1)
    (hx : x%p ≠ 0) : Nat.gcd x p = 1 := by
  rw [Nat.gcd_comm, Nat.gcd_rec]
  exact prim _ (by omega) (Nat.mod_lt x hp)

private theorem prime53 : ∀ a : Nat, 0 < a → a < 53 → Nat.gcd a 53 = 1 := by
  have h : (List.range 53).all (fun a => decide (0 < a → Nat.gcd a 53 = 1)) = true := by
    decide +kernel
  intro a ha hl
  exact (of_decide_eq_true (List.all_eq_true.mp h a (List.mem_range.mpr hl))) ha

private theorem scaled_good {x p : Nat} (hp : 3872 ≤ p)
    (prim : ∀ a : Nat, 0 < a → a < p → Nat.gcd a p = 1)
    (hx : x%p ≠ 0) (ht : x%53 ≠ 0) (k : Nat) :
    Nat.gcd x (p*53^k) = 1 := by
  have h1 := coprime_residue (by omega) prim hx
  have h2 := coprime_residue (by decide) prime53 ht
  rw [Nat.gcd_mul_right_right_of_gcd_eq_one h1]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ, Nat.gcd_mul_left_right_of_gcd_eq_one h2, ih]

private theorem scaled_cover {p : Nat} (hp : 3872 ≤ p)
    (prim : ∀ a : Nat, 0 < a → a < p → Nat.gcd a p = 1) (k n : Nat) :
    n ≤ total (fun x => if Nat.gcd x (p*53^k) = 1 then 1 else 0) n +
        total (marked p) n + total (marked 53) n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [total_succ _ n, total_succ (marked p) n, total_succ (marked 53) n]
    by_cases hx : n%p = 0
    · rw [show marked p n = 1 by simp [marked, hx]]
      omega
    · by_cases ht : n%53 = 0
      · rw [show marked 53 n = 1 by simp [marked, ht]]
        omega
      · rw [if_pos (scaled_good hp prim hx ht k)]
        omega

/-- Scaling by powers of 53 preserves a 98% density of coprime residues. -/
theorem scaled_phi {p : Nat} (hp : 3872 ≤ p)
    (hprime : ∀ a : Nat, 0 < a → a < p → Nat.gcd a p = 1)
    (k : Nat) : 49 * (p * 53^k) ≤ 50 * phi (p * 53^k) := by
  let q := p * 53^k
  have hq : 3872 ≤ q := by
    have hk : 0 < (53:Nat)^k := Nat.pow_pos (by decide)
    have hh := Nat.mul_le_mul_left p (show 1 ≤ (53:Nat)^k by omega)
    rw [Nat.mul_one] at hh
    exact Nat.le_trans hp hh
  have h : q ≤ phi q + total (marked p) q + total (marked 53) q :=
    scaled_cover hp hprime k q
  have h1 := marked_bound (p:=p) (by omega) hp q
  have h2 := marked_bound (a:=53) (p:=53) (by decide) (by decide) q
  change 49*q ≤ 50*phi q
  omega

end RookBounds
