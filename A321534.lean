import Std

/-!
# Eight images of optimal rook placements

Formalization of Peter Kagey's conjecture on OEIS A321534.
Lean 4.24.0 with Std. Run `lean A321534.lean` to check the proof.

See the RookSmall section for the board, score, eight symmetries and counts.
See the RookTheorem section at the end for the unconditional results
at each natural number n ≥ 4, including all ties for the optimum.

The counts are defined independently. The orbit count is obtained by
selecting the lexicographically least member, without dividing by eight.
Finite certificates use native_decide, which trusts the Lean compiler.
The final commands print the statements and audit their axiom dependencies.
-/

/- RookBounds.lean -/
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
  induction b with
  | zero =>
    have hz : a = 0 := by omega
    rw [hz]
    exact Nat.le_refl _
  | succ b ih =>
    by_cases hh : a = b + 1
    · rw [hh]
      exact Nat.le_refl _
    · have := ih (by omega)
      rw [total_succ f b]
      omega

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

/- RookDefs.lean -/
/-!
  A board is represented by its row at each column.  All columns and rows
  are zero based.  The symmetry convention of A321531 identifies signs,
  coordinate order and common positive integer scaling.
-/
namespace RookSwap

variable {n : Nat}

def isPerm (π : Fin n → Fin n) : Prop :=
  ∀ i j, π i = π j → i = j

def gap (x y : Nat) : Nat := (x - y) + (y - x)

def normalize (a b : Nat) : Nat × Nat :=
  (min a b / Nat.gcd a b, max a b / Nat.gcd a b)

def dir (π : Fin n → Fin n) (i j : Fin n) : Nat × Nat :=
  normalize (gap i.val j.val) (gap (π i).val (π j).val)

def present (π : Fin n → Fin n) (d : Nat × Nat) : Prop :=
  ∃ i j, i ≠ j ∧ dir π i j = d

def swap (π : Fin n → Fin n) (u v i : Fin n) : Fin n :=
  if i = u then π v else if i = v then π u else π i

end RookSwap

namespace List
variable {α : Type} {l r : List α}

theorem mem_finRange {n : Nat} (i : Fin n) : i ∈ List.finRange n := by
  refine mem_iff_getElem.mpr ⟨i.val, by simp, ?_⟩
  rw [getElem_finRange]
  rfl

theorem nodup_iff_eq_of_getElem_eq :
    l.Nodup ↔ ∀ i j (hi : i < l.length) (hj : j < l.length), l[i] = l[j] → i = j := by
  rw [nodup_iff_pairwise_ne, pairwise_iff_getElem]
  constructor
  · intro h i j hi hj e
    by_cases h1 : i < j
    · exact False.elim (h i j hi hj h1 e)
    by_cases h2 : j < i
    · exact False.elim (h j i hj hi h2 e.symm)
    omega
  · intro h i j hi hj ij e
    have := h i j hi hj e
    omega

theorem perm_ext_iff_of_nodup (hl : l.Nodup) (hr : r.Nodup) :
    l.Perm r ↔ ∀ a, a ∈ l ↔ a ∈ r := by
  classical
  constructor
  · exact fun hp _ => hp.mem_iff
  · intro h
    apply perm_iff_count.mpr
    intro a
    simp only [hl.count, hr.count, h a]

theorem Nodup.length_le_of_subset (hl : l.Nodup) (sub : l ⊆ r) : l.length ≤ r.length := by
  classical
  induction l generalizing r with
  | nil => simp
  | cons a t ih =>
    obtain ⟨ha, ht⟩ := nodup_cons.mp hl
    obtain ⟨hm, hs⟩ := cons_subset.mp sub
    have ss : t ⊆ r.erase a := by
      intro b hb
      exact (mem_erase_of_ne (by rintro rfl; exact ha hb)).mpr (hs hb)
    have len := ih ht ss
    rw [length_erase_of_mem hm] at len
    obtain ⟨_,h,_⟩ := mem_iff_getElem.mp hm
    rw [length_cons]
    omega
end List

/- RookSwap.lean -/
/-!
The local swap argument for A321534.  Each theorem is uniform in board size.
In particular, "lost" means absent on the *whole* new board, even when a
direction is realized by multiple old pairs.  These lemmas do not themselves
show that a profitable swap exists.
-/

namespace RookSwap

variable {n : Nat}

theorem gap_comm (x y : Nat) : gap x y = gap y x := Nat.add_comm _ _

theorem gap_pos {i j : Fin n} (h : i ≠ j) : 0 < gap i.val j.val := by
  have hne : i.val ≠ j.val := fun e => h (Fin.ext e)
  unfold gap
  omega

theorem normalize_comm (a b : Nat) : normalize a b = normalize b a := by
  unfold normalize
  rw [Nat.min_comm a b, Nat.max_comm a b, Nat.gcd_comm a b]

theorem normalize_diag {a : Nat} (h : 0 < a) : normalize a a = (1,1) := by
  simp [normalize, Nat.gcd_self, Nat.div_self h]

theorem dir_comm (π : Fin n → Fin n) (i j : Fin n) :
    dir π i j = dir π j i := by
  unfold dir
  rw [gap_comm i.val j.val, gap_comm (π i).val (π j).val]

private theorem swap_index_twice (u v i : Fin n) :
    swap id u v (swap id u v i) = i := by
  by_cases a : i = u
  · subst i
    by_cases h : v = u
    · subst v
      simp [swap]
    · simp [swap, h]
  · by_cases b : i = v
    · subst i
      simp [swap, a]
    · simp [swap, a, b]

private theorem swap_index (π : Fin n → Fin n) (u v i : Fin n) :
    swap π u v i = π (swap id u v i) := by
  by_cases a : i = u
  · simp only [swap, if_pos a, id_eq]
  · simp only [swap, if_neg a]
    by_cases b : i = v
    · simp only [if_pos b, id_eq]
    · simp only [if_neg b, id_eq]

theorem swap_isPerm {π : Fin n → Fin n} (hπ : isPerm π) (u v : Fin n) :
    isPerm (swap π u v) := by
  intro i j h
  rw [swap_index π u v i, swap_index π u v j] at h
  have he := congrArg (swap id u v) (hπ _ _ h)
  rw [swap_index_twice, swap_index_twice] at he
  exact he

theorem dir_off (π : Fin n → Fin n) (u v i j : Fin n)
    (ai : i ≠ u) (bi : i ≠ v) (aj : j ≠ u) (bj : j ≠ v) :
    dir (swap π u v) i j = dir π i j := by
  simp [dir, swap, ai, bi, aj, bj]

theorem dir_swapped (π : Fin n → Fin n) (u v : Fin n) :
    dir (swap π u v) u v = dir π u v := by
  by_cases h : v = u
  · subst v
    simp [dir, swap]
  · simp only [dir, swap, if_true, if_neg h]
    rw [gap_comm (π v).val (π u).val]

/-- A direction lost on swapping indices u and v in distinct two-element
orbits must come from a partner pair, or from the one cross-direction. -/
theorem lost_in_three (π g : Fin n → Fin n) (u v : Fin n)
    (hinv : ∀ i, g (g i) = i)
    (hsym : ∀ i j, dir π (g i) (g j) = dir π i j)
    (hu : g u ≠ u) (hv : g v ≠ v) (huv : g u ≠ v)
    (d : Nat × Nat) (old : present π d) (lost : ¬ present (swap π u v) d) :
    d = dir π u (g u) ∨ d = dir π v (g v) ∨ d = dir π u (g v) := by
  have hvu : g v ≠ u := fun e => huv ((congrArg g e).symm.trans (hinv v))
  have cross : dir π v (g u) = dir π u (g v) := by
    calc
      dir π v (g u) = dir π (g v) (g (g u)) := (hsym v (g u)).symm
      _ = dir π (g v) u := by rw [hinv u]
      _ = dir π u (g v) := dir_comm π _ _
  -- Every witness for a lost direction must meet a moved column.
  have meets : ∀ i j, i ≠ j → dir π i j = d →
      i = u ∨ i = v ∨ j = u ∨ j = v := by
    intro i j ne hd
    by_cases a : i = u
    · exact Or.inl a
    by_cases b : i = v
    · exact Or.inr (Or.inl b)
    by_cases c : j = u
    · exact Or.inr (Or.inr (Or.inl c))
    by_cases e : j = v
    · exact Or.inr (Or.inr (Or.inr e))
    exact False.elim (lost ⟨i, j, ne, (dir_off π u v i j a b c e).trans hd⟩)
  -- If i is a moved column then its image is not. Thus the image of j
  -- must be moved, so j is one of the two partners.
  have first : ∀ i j, i ≠ j → dir π i j = d → (i = u ∨ i = v) →
      d = dir π u (g u) ∨ d = dir π v (g v) ∨ d = dir π u (g v) := by
    intro i j ne hd hi
    have notMoved : g i ≠ u ∧ g i ≠ v := by
      rcases hi with e | e
      · rw [e]
        exact ⟨hu, huv⟩
      · rw [e]
        exact ⟨hvu, hv⟩
    have gne : g i ≠ g j := by
      intro h
      have h' := congrArg g h
      rw [hinv i, hinv j] at h'
      exact ne h'
    have hj : j = g u ∨ j = g v := by
      rcases meets (g i) (g j) gne ((hsym i j).trans hd) with h | h | h | h
      · exact False.elim (notMoved.1 h)
      · exact False.elim (notMoved.2 h)
      · exact Or.inl ((hinv j).symm.trans (congrArg g h))
      · exact Or.inr ((hinv j).symm.trans (congrArg g h))
    rcases hi with a | a <;> rcases hj with b | b
    · rw [a, b] at hd
      exact Or.inl hd.symm
    · rw [a, b] at hd
      exact Or.inr (Or.inr hd.symm)
    · rw [a, b] at hd
      exact Or.inr (Or.inr (hd.symm.trans cross))
    · rw [a, b] at hd
      exact Or.inr (Or.inl hd.symm)
  obtain ⟨i, j, ne, hd⟩ := old
  rcases meets i j ne hd with a | a | a | a
  · exact first i j ne hd (Or.inl a)
  · exact first i j ne hd (Or.inr a)
  · exact first j i (Ne.symm ne) ((dir_comm π j i).trans hd) (Or.inl a)
  · exact first j i (Ne.symm ne) ((dir_comm π j i).trans hd) (Or.inr a)

/- The half-turn acts on column indices by reversal. -/

def turn (i : Fin n) : Fin n :=
  ⟨n - 1 - i.val, by have := i.isLt; omega⟩

theorem turn_twice (i : Fin n) : turn (turn i) = i := by
  apply Fin.ext
  have := i.isLt
  simp only [turn]
  omega

theorem gap_turn (i j : Fin n) :
    gap (turn i).val (turn j).val = gap i.val j.val := by
  have hi := i.isLt
  have hj := j.isLt
  simp only [gap, turn]
  omega

theorem lost_halfTurn (π : Fin n → Fin n) (u v : Fin n)
    (symm : ∀ i, π (turn i) = turn (π i))
    (hu : turn u ≠ u) (hv : turn v ≠ v) (huv : turn u ≠ v)
    (d : Nat × Nat) (old : present π d) (lost : ¬ present (swap π u v) d) :
    d = dir π u (turn u) ∨ d = dir π v (turn v) ∨ d = dir π u (turn v) := by
  have hdir : ∀ i j, dir π (turn i) (turn j) = dir π i j := by
    intro i j
    unfold dir
    rw [symm i, symm j, gap_turn, gap_turn]
  exact lost_in_three π turn u v turn_twice hdir hu hv huv d old lost

/- To find two untouched columns, first find one outside any five. -/

private def openSlot (a x : Nat) := if x < a then x else x+1
private def closeSlot (a y : Nat) := if y < a then y else y-1

private theorem close_open (a x : Nat) : closeSlot a (openSlot a x) = x := by
  by_cases h : x < a
  · simp [openSlot, closeSlot, h]
  · have h' : ¬ x+1 < a := by omega
    simp [openSlot, closeSlot, h, h']

private theorem fresh_nat (k : Nat) :
    ∀ l : List Nat, l.length = k → ∃ x, x ≤ k ∧ ∀ y ∈ l, x ≠ y := by
  induction k with
  | zero =>
    intro l h
    cases l with
    | nil => exact ⟨0, Nat.le_refl 0, by simp⟩
    | cons => simp at h
  | succ k ih =>
    intro l h
    cases l with
    | nil => simp at h
    | cons a l =>
      obtain ⟨x, hx, ha⟩ := ih (l.map (closeSlot a)) (by simpa using h)
      refine ⟨openSlot a x, ?_, ?_⟩
      · unfold openSlot
        split <;> omega
      · intro y hy
        rcases List.mem_cons.mp hy with e | e
        · unfold openSlot
          split <;> omega
        · intro eq
          have mem : closeSlot a y ∈ l.map (closeSlot a) :=
            List.mem_map.mpr ⟨y, e, rfl⟩
          apply ha _ mem
          rw [← eq, close_open]

private theorem fresh5 (hn : 6 ≤ n) (a b c d e : Fin n) :
    ∃ t : Fin n, t ≠ a ∧ t ≠ b ∧ t ≠ c ∧ t ≠ d ∧ t ≠ e := by
  obtain ⟨m, hm, hf⟩ := fresh_nat 5 [a.val,b.val,c.val,d.val,e.val] rfl
  let t : Fin n := ⟨m, by omega⟩
  refine ⟨t, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun h => hf a.val (by simp) (congrArg Fin.val h)
  · exact fun h => hf b.val (by simp) (congrArg Fin.val h)
  · exact fun h => hf c.val (by simp) (congrArg Fin.val h)
  · exact fun h => hf d.val (by simp) (congrArg Fin.val h)
  · exact fun h => hf e.val (by simp) (congrArg Fin.val h)

theorem dir_partner (π : Fin n → Fin n) (hinv : ∀ i, π (π i) = i)
    (i : Fin n) (hi : π i ≠ i) : dir π i (π i) = (1,1) := by
  unfold dir
  rw [hinv i, gap_comm (π i).val i.val]
  exact normalize_diag (gap_pos (Ne.symm hi))

theorem diagonal_survives (hn : 6 ≤ n) (π : Fin n → Fin n)
    (hinv : ∀ i, π (π i) = i) (u v : Fin n) :
    present (swap π u v) (1,1) := by
  have partner : ∀ t, t ≠ u → t ≠ v → t ≠ π u → t ≠ π v → π t ≠ t →
      present (swap π u v) (1,1) := by
    intro t htu htv htpu htpv ht
    have hpu : π t ≠ u := fun e => htpu ((hinv t).symm.trans (congrArg π e))
    have hpv : π t ≠ v := fun e => htpv ((hinv t).symm.trans (congrArg π e))
    exact ⟨t, π t, Ne.symm ht, (dir_off π u v t (π t) htu htv hpu hpv).trans
      (dir_partner π hinv t ht)⟩
  obtain ⟨a, au, av, apu, apv, _⟩ := fresh5 hn u v (π u) (π v) u
  obtain ⟨b, bu, bv, bpu, bpv, ba⟩ := fresh5 hn u v (π u) (π v) a
  by_cases af : π a = a
  · by_cases bf : π b = b
    · refine ⟨b, a, ba, ?_⟩
      rw [dir_off π u v b a bu bv au av]
      unfold dir
      rw [bf, af]
      exact normalize_diag (gap_pos ba)
    · exact partner b bu bv bpu bpv bf
  · exact partner a au av apu apv af

/-- For diagonal symmetry there is only one possible lost direction. -/
theorem lost_diagonal (hn : 6 ≤ n) (π : Fin n → Fin n) (u v : Fin n)
    (hinv : ∀ i, π (π i) = i)
    (hu : π u ≠ u) (hv : π v ≠ v) (huv : π u ≠ v)
    (d : Nat × Nat) (old : present π d) (lost : ¬ present (swap π u v) d) :
    d = dir π u (π v) := by
  have hdir : ∀ i j, dir π (π i) (π j) = dir π i j := by
    intro i j
    unfold dir
    rw [hinv i, hinv j, normalize_comm]
  have nd : d ≠ (1,1) := by
    intro e
    apply lost
    rw [e]
    exact diagonal_survives hn π hinv u v
  rcases lost_in_three π π u v hinv hdir hu hv huv d old lost with h | h | h
  · exact False.elim (nd (h.trans (dir_partner π hinv u hu)))
  · exact False.elim (nd (h.trans (dir_partner π hinv v hv)))
  · exact h

end RookSwap

/- RookGain.lean -/
/-!
Counting the possible gains for a single swap. A direction set is a
duplicate-free list. We prove that the list used by the score contains
exactly the directions given by "present".
-/

namespace RookSwap.Gain

open RookSwap

variable {n : Nat}

abbrev Direction := Nat × Nat

def raw (π : Fin n → Fin n) : List Direction :=
  (List.finRange n).flatMap fun i =>
    (List.finRange n).flatMap fun j =>
      if i = j then [] else [dir π i j]

theorem mem_raw (π : Fin n → Fin n) (d : Direction) :
    d ∈ raw π ↔ present π d := by
  unfold raw
  constructor
  · intro h
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp h
    obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hi
    by_cases he : i = j
    · simp [he] at hj
    · refine ⟨i, j, he, ?_⟩
      have heq : d = dir π i j := by simpa [he] using hj
      exact heq.symm
  · rintro ⟨i, j, he, hd⟩
    apply List.mem_flatMap.mpr
    refine ⟨i, List.mem_finRange i, ?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨j, List.mem_finRange j, ?_⟩
    simp [he, hd]

def distinct : List Direction → List Direction
  | [] => []
  | x :: xs => if x ∈ xs then distinct xs else x :: distinct xs

theorem mem_distinct (xs : List Direction) (d : Direction) :
    d ∈ distinct xs ↔ d ∈ xs := by
  induction xs with
  | nil => simp [distinct]
  | cons x xs ih =>
    by_cases h : x ∈ xs
    · rw [distinct, if_pos h, ih, List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (e | e)
        · rw [e]
          exact h
        · exact e
    · rw [distinct, if_neg h, List.mem_cons, List.mem_cons, ih]

theorem nodup_distinct (xs : List Direction) : (distinct xs).Nodup := by
  induction xs with
  | nil => simp [distinct]
  | cons x xs ih =>
    by_cases h : x ∈ xs
    · rw [distinct, if_pos h]
      exact ih
    · rw [distinct, if_neg h, List.nodup_cons]
      exact ⟨fun m => h ((mem_distinct xs x).mp m), ih⟩

def directions (π : Fin n → Fin n) := distinct (raw π)
def score (π : Fin n → Fin n) := (directions π).length
def optimum (π : Fin n → Fin n) : Prop :=
  isPerm π ∧ ∀ σ : Fin n → Fin n, isPerm σ → score σ ≤ score π

theorem mem_directions (π : Fin n → Fin n) (d : Direction) :
    d ∈ directions π ↔ present π d :=
  (mem_distinct (raw π) d).trans (mem_raw π d)

/-- A supplied list of genuinely new directions must be repetition free. -/
def gains (π σ : Fin n → Fin n) (ds : List Direction) : Prop :=
  ds.Nodup ∧ ∀ d ∈ ds, present σ d ∧ ¬ present π d

/-- Every optimizer pays for new directions by losing at least as many old
ones. The possible losses list need not itself be free of repetition. -/
theorem gain_bound {π σ : Fin n → Fin n} (opt : optimum π)
    (legal : isPerm σ) {ds : List Direction} (newDirs : gains π σ ds)
    (exceptions : List Direction)
    (loss : ∀ d, present π d → ¬ present σ d → d ∈ exceptions) :
    ds.length ≤ exceptions.length := by
  have nd : (ds ++ directions π).Nodup := by
    refine List.nodup_append.mpr ⟨newDirs.1, nodup_distinct (raw π), ?_⟩
    intro d hd e hm he
    subst e
    exact (newDirs.2 d hd).2 ((mem_directions π d).mp hm)
  have h : (ds ++ directions π).length ≤ (directions σ ++ exceptions).length := by
    apply nd.length_le_of_subset
    intro d hd
    apply List.mem_append.mpr
    rcases List.mem_append.mp hd with h | h
    · exact Or.inl ((mem_directions σ d).mpr (newDirs.2 d h).1)
    · by_cases he : d ∈ directions σ
      · exact Or.inl he
      · exact Or.inr (loss d ((mem_directions π d).mp h)
          (fun m => he ((mem_directions σ d).mpr m)))
  have comp := opt.2 σ legal
  unfold score at comp
  rw [List.length_append, List.length_append] at h
  omega

theorem halfTurn_bound {π : Fin n → Fin n} (opt : optimum π)
    (u v : Fin n) (symm : ∀ i, π (turn i) = turn (π i))
    (hu : turn u ≠ u) (hv : turn v ≠ v) (huv : turn u ≠ v)
    {ds : List Direction} (newDirs : gains π (swap π u v) ds) : ds.length ≤ 3 := by
  apply gain_bound opt (swap_isPerm opt.1 u v) newDirs
    [dir π u (turn u), dir π v (turn v), dir π u (turn v)]
  intro d old lost
  simpa using lost_halfTurn π u v symm hu hv huv d old lost

theorem diagonal_bound (hn : 6 ≤ n) {π : Fin n → Fin n} (opt : optimum π)
    (u v : Fin n) (hinv : ∀ i, π (π i) = i)
    (hu : π u ≠ u) (hv : π v ≠ v) (huv : π u ≠ v)
    {ds : List Direction} (newDirs : gains π (swap π u v) ds) : ds.length ≤ 1 := by
  apply gain_bound opt (swap_isPerm opt.1 u v) newDirs [dir π u (π v)]
  intro d old lost
  simpa using lost_diagonal hn π u v hinv hu hv huv d old lost

end RookSwap.Gain

/- RookSmall.lean -/
/-!
# The finite base cases of the rook asymmetry problem

The order is the actual side length. Rows and columns start at 0.
All seven nonidentity symmetries are tested by requiring eight pairwise distinct images.
The closed computations below use Lean's native_decide and therefore rely
on the Lean compiler and runtime. The permutation completeness proof is
independent of these computations.
-/

namespace RookSmall

/-- Column i contains the rook in row p[i]. -/
def Board (n : Nat) (p : List Nat) : Prop := p.Perm (List.range n)

/-- Place the remaining rows in the next k columns, exhausting the rows. -/
def arrange : Nat → List Nat → List (List Nat)
  | 0, [] => [[]]
  | 0, _ :: _ => []
  | k+1, rows =>
      rows.flatMap fun a => (arrange k (rows.erase a)).map (fun t => a :: t)

theorem mem_arrange (k : Nat) (rows p : List Nat) :
    p ∈ arrange k rows ↔ p.length = k ∧ p.Perm rows := by
  induction k generalizing rows p with
  | zero =>
    cases rows <;> cases p <;> simp [arrange]
  | succ k ih =>
    cases p with
    | nil => simp [arrange, List.mem_flatMap]
    | cons a t =>
      rw [arrange, List.mem_flatMap, List.cons_perm_iff_perm_erase]
      constructor
      · rintro ⟨x, hx, h⟩
        obtain ⟨u, hu, e⟩ := List.mem_map.mp h
        obtain ⟨ex, eu⟩ := List.cons.inj e
        subst x u
        obtain ⟨hl, hp⟩ := (ih _ _).mp hu
        exact ⟨by rw [List.length_cons, hl], hx, hp⟩
      · rintro ⟨hl, ha, hp⟩
        rw [List.length_cons] at hl
        exact ⟨a, ha, List.mem_map.mpr ⟨t, (ih _ _).mpr ⟨by omega, hp⟩, rfl⟩⟩

def boards (n : Nat) := arrange n (List.range n)

/-- No invalid placement is admitted, and no valid placement is skipped. -/
theorem mem_boards (n : Nat) (p : List Nat) :
    p ∈ boards n ↔ Board n p := by
  unfold boards Board
  rw [mem_arrange]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨h.length_eq.trans (List.length_range), h⟩

def direction (dx dy : Nat) : Nat × Nat :=
  let g := Nat.gcd dx dy
  (min dx dy / g, max dx dy / g)

/-- The loops visit all column pairs j < i exactly once. -/
def directionList (p : List Nat) : List (Nat × Nat) :=
  (List.range p.length).flatMap fun i =>
    (List.range i).map fun j =>
      direction (i-j) ((p[i]! - p[j]!) + (p[j]! - p[i]!))

/-- Distinct directions, ignoring sign, coordinate order and common scaling. -/
def score (p : List Nat) : Nat := (Std.HashSet.ofList (directionList p)).size

def Optimal (n : Nat) (p : List Nat) : Prop :=
  Board n p ∧ ∀ z, Board n z → score z ≤ score p

def flipRows (p : List Nat) : List Nat := p.map fun y => p.length - 1 - y

/-- The four choices of axis reversals, with and without transposition. -/
def images (p : List Nat) : List (List Nat) :=
  let t := (List.range p.length).map fun y => p.idxOf y
  [p, p.reverse, flipRows p, (flipRows p).reverse,
   t, t.reverse, flipRows t, (flipRows t).reverse]

/-- The conjectured pointwise property, without any size restriction. -/
def AsymmetricOptima (n : Nat) : Prop :=
  ∀ p, Optimal n p → (images p).Nodup

def audit (n hi : Nat) : Bool :=
  let bs := boards n
  (bs.any fun p => decide (score p = hi)) &&
  (bs.all fun p => decide (score p ≤ hi ∧
    (score p = hi → (images p).Nodup)))

theorem audit_sound {n hi : Nat} (h : audit n hi = true) :
    AsymmetricOptima n := by
  unfold audit at h
  obtain ⟨hex, hall⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨w, hw, he⟩ := List.any_eq_true.mp hex
  have eq : score w = hi := of_decide_eq_true he
  intro p hp
  have hb := hp.2 w ((mem_boards n w).mp hw)
  have hs : score p ≤ hi ∧ (score p = hi → (images p).Nodup) :=
    of_decide_eq_true ((List.all_eq_true.mp hall) p ((mem_boards n p).mpr hp.1))
  exact hs.2 (Nat.le_antisymm hs.1 (eq ▸ hb))

theorem order4 : audit 4 4 = true := by native_decide
theorem order5 : audit 5 6 = true := by native_decide
theorem order6 : audit 6 8 = true := by native_decide
theorem order7 : audit 7 11 = true := by native_decide
theorem order8 : audit 8 14 = true := by native_decide

theorem small_asymmetry (n : Nat) (lo : 4 ≤ n) (hi : n ≤ 8) :
    AsymmetricOptima n := by
  have hn : n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 := by omega
  rcases hn with h | h | h | h | h
  · subst n
    exact audit_sound order4
  · subst n
    exact audit_sound order5
  · subst n
    exact audit_sound order6
  · subst n
    exact audit_sound order7
  · subst n
    exact audit_sound order8

def uniqueBoards : List (List Nat) → List (List Nat)
  | [] => []
  | x :: xs => if x ∈ xs then uniqueBoards xs else x :: uniqueBoards xs

def scoredBoards (n : Nat) := (boards n).map fun p => (p, score p)

def maximum (n : Nat) : Nat :=
  (scoredBoards n).foldl (fun m x => max m x.2) 0

def winners (n : Nat) : List (List Nat) :=
  let hi := maximum n
  uniqueBoards (((scoredBoards n).filter fun x => x.2 == hi).map Prod.fst)

/-- Compute the three OEIS entries directly. For orbit counting, retain
    exactly the lexicographically least placement of each orbit. -/
def counts (n : Nat) : Nat × Nat × Nat :=
  let ws := winners n
  let reps := ws.filter fun p => (images p).all fun z => decide (p ≤ z)
  (maximum n, ws.length, reps.length)

theorem small_counts :
    (List.range 5).map (fun i => counts (i+4)) =
      [(4,8,1), (6,16,2), (8,168,21), (11,88,11), (14,592,74)] := by
  native_decide

#print axioms mem_boards
#print axioms audit_sound
#print axioms small_asymmetry
#print axioms small_counts

end RookSmall

/- RookBridge.lean -/
/-!
Alignment of the list representation used in the finite checks and the
Fin n → Fin n representation used to reason about swaps. The two loops
enumerate different witnesses, but their sets of directions coincide.
-/
namespace RookSwap.Bridge

open RookSwap

variable {n : Nat}

def rows (π : Fin n → Fin n) : List Nat :=
  (List.finRange n).map (fun i => (π i).val)

theorem rows_length (π : Fin n → Fin n) : (rows π).length = n := by
  simp [rows]

theorem row_at (π : Fin n → Fin n) (i : Fin n) :
    (rows π)[i.val]! = (π i).val := by
  have hi : i.val < (rows π).length := by rw [rows_length]; exact i.isLt
  rw [getElem!_pos (rows π) i.val hi]
  simp [rows] <;> rfl

theorem valid_rows {π : Fin n → Fin n} (hp : isPerm π) :
    RookSmall.Board n (rows π) := by
  have nd : (rows π).Nodup := by
    apply List.nodup_iff_eq_of_getElem_eq.mpr
    intro i j hi hj eq
    have ai : i < n := by simpa only [rows_length] using hi
    have aj : j < n := by simpa only [rows_length] using hj
    have eq' : (rows π)[i]! = (rows π)[j]! := by
      rw [getElem!_pos (rows π) i hi, getElem!_pos (rows π) j hj]
      exact eq
    have ep : (π ⟨i, ai⟩).val = (π ⟨j, aj⟩).val :=
      (row_at π ⟨i, ai⟩).symm.trans (eq'.trans (row_at π ⟨j, aj⟩))
    exact congrArg Fin.val (hp _ _ (Fin.ext ep))
  have subset : rows π ⊆ List.range n := by
    intro y h
    unfold rows at h
    obtain ⟨i, _, hi⟩ := List.mem_map.mp h
    rw [← hi]
    exact List.mem_range.mpr (π i).isLt
  unfold RookSmall.Board
  apply (List.perm_ext_iff_of_nodup nd (List.nodup_range)).mpr
  intro a
  refine ⟨fun h => subset h, ?_⟩
  intro ha
  by_cases h : a ∈ rows π
  · exact h
  · have nd' := List.nodup_cons.mpr ⟨h, nd⟩
    have sub : a :: rows π ⊆ List.range n := by
      intro y hy
      rcases List.mem_cons.mp hy with e | e
      · rw [e]
        exact ha
      · exact subset e
    have hlen := nd'.length_le_of_subset sub
    rw [List.length_cons, rows_length, List.length_range] at hlen
    omega

theorem of_board {p : List Nat} (hp : RookSmall.Board n p) :
    ∃ π : Fin n → Fin n, isPerm π ∧ rows π = p := by
  unfold RookSmall.Board at hp
  have hl := hp.length_eq.trans List.length_range
  have nd : p.Nodup := hp.symm.nodup List.nodup_range
  have index : ∀ i : Fin n, i.val < p.length := by
    intro i
    rw [hl]
    exact i.isLt
  have bounded : ∀ i : Fin n, p[i.val]'(index i) < n := by
    intro i
    apply List.mem_range.mp
    apply hp.mem_iff.mp
    exact List.mem_iff_getElem.mpr ⟨i.val, index i, rfl⟩
  let π : Fin n → Fin n := fun i => ⟨p[i.val]'(index i), bounded i⟩
  refine ⟨π, ?_, ?_⟩
  · intro i j eq
    apply Fin.ext
    apply (List.nodup_iff_eq_of_getElem_eq.mp nd) _ _ (index i) (index j)
    exact congrArg Fin.val eq
  · apply List.ext_getElem ((rows_length π).trans hl.symm)
    intro i hi hj
    have hin : i < n := by simpa only [rows_length] using hi
    have hz : (rows π)[i]! = p[i] := row_at π ⟨i, hin⟩
    rw [getElem!_pos (rows π) i hi] at hz
    exact hz

private theorem aligned (π : Fin n → Fin n) (i j : Fin n) (lt : j.val < i.val) :
    RookSmall.direction (i.val-j.val)
      (((rows π)[i.val]! - (rows π)[j.val]!) + ((rows π)[j.val]! - (rows π)[i.val]!)) =
    dir π i j := by
  rw [row_at π i, row_at π j]
  unfold dir
  rw [show gap i.val j.val = i.val - j.val by unfold gap; omega] <;> rfl

theorem list_iff_present (π : Fin n → Fin n) (d : Nat × Nat) :
    d ∈ RookSmall.directionList (rows π) ↔ present π d := by
  unfold RookSmall.directionList
  rw [rows_length]
  constructor
  · intro h
    obtain ⟨a, ha, mem⟩ := List.mem_flatMap.mp h
    obtain ⟨b, hb, eq⟩ := List.mem_map.mp mem
    have hi := List.mem_range.mp ha
    have lt := List.mem_range.mp hb
    have hj := Nat.lt_trans lt hi
    let i : Fin n := ⟨a, hi⟩
    let j : Fin n := ⟨b, hj⟩
    have ne : i ≠ j := fun e => (Nat.ne_of_lt lt) (congrArg Fin.val e.symm)
    exact ⟨i, j, ne, (aligned π i j lt).symm.trans eq⟩
  · rintro ⟨i, j, ne, eq⟩
    have ordered : ∃ a b : Fin n, b.val < a.val ∧ dir π a b = d := by
      have neq : i.val ≠ j.val := fun e => ne (Fin.ext e)
      by_cases h : j.val < i.val
      · exact ⟨i,j,h,eq⟩
      · exact ⟨j,i,by omega,(dir_comm π j i).trans eq⟩
    obtain ⟨a,b,lt,he⟩ := ordered
    apply List.mem_flatMap.mpr
    refine ⟨a.val, List.mem_range.mpr a.isLt, ?_⟩
    exact List.mem_map.mpr ⟨b.val, List.mem_range.mpr lt, (aligned π a b lt).trans he⟩

theorem score_eq (π : Fin n → Fin n) :
    RookSmall.score (rows π) = Gain.score π := by
  let s := Std.HashSet.ofList (RookSmall.directionList (rows π))
  have nd : s.toList.Nodup := by
    have pw : List.Pairwise (fun a b => (a == b) = false) s.toList :=
      Std.HashSet.distinct_toList
    apply List.nodup_iff_pairwise_ne.mpr
    refine List.Pairwise.imp ?_ pw
    intro a b he e
    rw [e] at he
    simp at he
  have pm : s.toList.Perm (Gain.directions π) := by
    apply (List.perm_ext_iff_of_nodup nd (Gain.nodup_distinct (Gain.raw π))).mpr
    intro d
    dsimp only [s]
    rw [Std.HashSet.mem_toList, Std.HashSet.mem_ofList, List.contains_iff_mem,
      list_iff_present]
    exact (Gain.mem_directions π d).symm
  exact (Std.HashSet.length_toList (m := s)).symm.trans pm.length_eq

theorem list_optimal_iff (π : Fin n → Fin n) (legal : isPerm π) :
    RookSmall.Optimal n (rows π) ↔ Gain.optimum π := by
  constructor
  · intro h
    refine ⟨legal, ?_⟩
    intro σ valid
    rw [← score_eq σ, ← score_eq π]
    exact h.2 _ (valid_rows valid)
  · intro h
    refine ⟨valid_rows legal, ?_⟩
    intro p valid
    obtain ⟨σ, ok, e⟩ := of_board valid
    rw [← e, score_eq σ, score_eq π]
    exact h.2 σ ok

theorem of_optimal {p : List Nat} (hp : RookSmall.Optimal n p) :
    ∃ π : Fin n → Fin n, Gain.optimum π ∧ rows π = p := by
  obtain ⟨π, ok, e⟩ := of_board hp.1
  refine ⟨π, (list_optimal_iff π ok).mp ?_, e⟩
  rw [e]
  exact hp

end RookSwap.Bridge

/- RookCaps.lean -/
/-!
An explicit list of possible first components for a fixed large second
component q of a normalized direction. There is no claim that the list
is duplicate free. An upper bound on its length is sufficient.
-/

namespace RookSwap.Caps

open RookSwap

variable {n q : Nat}

theorem gap_lt (i j : Fin n) : gap i.val j.val < n := by
  have a := i.isLt
  have b := j.isLt
  unfold gap
  omega

/-- A multiple of q cannot fit. -/
private theorem exact_gap {x y a : Nat} (pos : 0 < x)
    (hx : x < 2*q) (hy : y < 2*q) (hd : normalize x y = (a,q)) :
    x = q ∨ y = q := by
  have he : max x y / Nat.gcd x y = q := congrArg Prod.snd hd
  have hg : Nat.gcd x y = 1 := by
    have hpos := Nat.gcd_pos_of_pos_left y pos
    by_cases h : Nat.gcd x y = 1
    · exact h
    have ge := Nat.mul_le_mul_left q (show 2 ≤ Nat.gcd x y by omega)
    have low := Nat.div_mul_le_self (max x y) (Nat.gcd x y)
    rw [he] at low
    omega
  rw [hg, Nat.div_one] at he
  omega

private def label (π : Fin n → Fin n) (q x : Nat) : Nat :=
  if h : x+q < n then
    (dir π ⟨x, by omega⟩ ⟨x+q,h⟩).1
  else 0

private theorem label_at (π : Fin n → Fin n) (i j : Fin n)
    (h : j.val = i.val+q) : label π q i.val = (dir π i j).1 := by
  have lt : i.val+q < n := by rw [← h]; exact j.isLt
  unfold label
  rw [dif_pos lt]
  have ej : (⟨i.val+q,lt⟩ : Fin n) = j := Fin.ext h.symm
  rw [ej]

/-- Any pair with horizontal gap q can be taken in left-to-right order. -/
private theorem ordered {π : Fin n → Fin n} {a : Nat} (i j : Fin n)
    (hd : dir π i j = (a,q)) (hg : gap i.val j.val = q) :
    ∃ x y : Fin n, y.val = x.val+q ∧ dir π x y = (a,q) := by
  unfold gap at hg
  by_cases h : i.val ≤ j.val
  · exact ⟨i, j, by omega, hd⟩
  · exact ⟨j, i, by omega, (dir_comm π j i).trans hd⟩

/-- In a half-turn board we may further restrict the left endpoint. -/
private theorem half_column {π : Fin n → Fin n} {a : Nat}
    (symm : ∀ i, π (turn i) = turn (π i))
    (i j : Fin n) (hd : dir π i j = (a,q)) (hg : gap i.val j.val = q) :
    a ∈ (List.range ((n-q+1)/2)).map (label π q) := by
  obtain ⟨x,y,xy,eq⟩ := ordered i j hd hg
  apply List.mem_map.mpr
  by_cases le : x.val < (n-q+1)/2
  · exact ⟨x.val, List.mem_range.mpr le,
      (label_at π x y xy).trans (congrArg Prod.fst eq)⟩
  · have h := y.isLt
    have lt : (turn y).val < (n-q+1)/2 := by simp only [turn]; omega
    have e : (turn x).val = (turn y).val+q := by simp only [turn]; omega
    have hs : dir π (turn y) (turn x) = dir π y x := by
      unfold dir
      rw [symm y, symm x, gap_turn, gap_turn]
    have image := hs.trans ((dir_comm π y x).trans eq)
    exact ⟨(turn y).val, List.mem_range.mpr lt,
      (label_at π (turn y) (turn x) e).trans (congrArg Prod.fst image)⟩

theorem inverse_of_legal {π : Fin n → Fin n} (legal : isPerm π) :
    ∃ σ : Fin n → Fin n, (∀ i, σ (π i) = i) ∧ (∀ i, π (σ i) = i) := by
  have surj (y : Fin n) : ∃ x, π x = y := by
    have hp := Bridge.valid_rows legal
    unfold RookSmall.Board at hp
    have h := hp.mem_iff.mpr (List.mem_range.mpr y.isLt)
    unfold Bridge.rows at h
    obtain ⟨x, _, e⟩ := List.mem_map.mp h
    exact ⟨x, Fin.ext e⟩
  let σ (y : Fin n) := Classical.choose (surj y)
  have hσ : ∀ i, π (σ i) = i := fun i => Classical.choose_spec (surj i)
  exact ⟨σ, fun i => legal _ _ (hσ (π i)), hσ⟩

theorem half_labels {π : Fin n → Fin n} (legal : isPerm π)
    (symm : ∀ i, π (turn i) = turn (π i)) (hq : n ≤ 2*q) :
    ∃ ds : List Nat, ds.length ≤ n-q+(n-q)%2 ∧ ∀ a, present π (a,q) → a ∈ ds := by
  obtain ⟨σ, left, right⟩ := inverse_of_legal legal
  have symm' : ∀ i, σ (turn i) = turn (σ i) := by
    intro i
    apply legal
    rw [right, symm, right]
  let xs := List.range ((n-q+1)/2)
  refine ⟨xs.map (label π q) ++ xs.map (label σ q), ?_, ?_⟩
  · simp only [xs, List.length_append, List.length_map, List.length_range]
    omega
  · rintro a ⟨i,j,ne,hd⟩
    have xlt := Nat.lt_of_lt_of_le (gap_lt i j) hq
    have ylt := Nat.lt_of_lt_of_le (gap_lt (π i) (π j)) hq
    apply List.mem_append.mpr
    rcases exact_gap (gap_pos ne) xlt ylt hd with gx | gy
    · exact Or.inl (half_column symm i j hd gx)
    · have ht : dir σ (π i) (π j) = dir π i j := by
        unfold dir
        rw [left i, left j, normalize_comm]
      exact Or.inr (half_column symm' (π i) (π j) (ht.trans hd) gy)

private theorem diag_ordered {π : Fin n → Fin n} {a : Nat}
    (hinv : ∀ i, π (π i) = i) (i j : Fin n) (ne : i ≠ j)
    (hd : dir π i j = (a,q)) (xlt : gap i.val j.val < 2*q)
    (ylt : gap (π i).val (π j).val < 2*q) :
    ∃ x y : Fin n, y.val = x.val+q ∧ dir π x y = (a,q) := by
  rcases exact_gap (gap_pos ne) xlt ylt hd with gx | gy
  · exact ordered i j hd gx
  · have ht : dir π (π i) (π j) = dir π i j := by
      unfold dir
      rw [hinv i, hinv j, normalize_comm]
    exact ordered (π i) (π j) (ht.trans hd) gy

theorem diag_labels {π : Fin n → Fin n} (hinv : ∀ i, π (π i) = i)
    (hq : n ≤ 2*q) :
    ∃ ds : List Nat, ds.length ≤ n-q ∧ ∀ a, present π (a,q) → a ∈ ds := by
  refine ⟨(List.range (n-q)).map (label π q), by simp, ?_⟩
  rintro a ⟨i,j,ne,hd⟩
  obtain ⟨x,y,xy,eq⟩ := diag_ordered hinv i j ne hd
    (Nat.lt_of_lt_of_le (gap_lt i j) hq)
    (Nat.lt_of_lt_of_le (gap_lt (π i) (π j)) hq)
  have h := y.isLt
  exact List.mem_map.mpr ⟨x.val, List.mem_range.mpr (by omega),
    (label_at π x y xy).trans (congrArg Prod.fst eq)⟩

private theorem off_axis {π : Fin n → Fin n} {a : Nat}
    {i j : Fin n} (ne : i ≠ j) (hq : 1 < q) (hd : dir π i j = (a,q)) :
    π i ≠ i ∨ π j ≠ j := by
  by_cases h : π i = i
  · by_cases h' : π j = j
    · unfold dir at hd
      rw [h, h', normalize_diag (gap_pos ne)] at hd
      have eq : 1 = q := congrArg Prod.snd hd
      omega
    · exact Or.inr h'
  · exact Or.inl h

/-- Diagonal symmetry when every off-axis index lies in [lo,n-1-lo].
The possible first endpoints lie in two short intervals. -/
theorem support_labels {π : Fin n → Fin n} (hinv : ∀ i, π (π i) = i)
    {lo B : Nat} (he : B = n-1-lo)
    (support : ∀ i, π i ≠ i → lo ≤ i.val ∧ i.val ≤ B)
    (hq : 1 < q) (hB : B < 2*q) :
    ∃ ds : List Nat, ds.length ≤ 2*(B-q+1) ∧ ∀ a, present π (a,q) → a ∈ ds := by
  let xs := List.range (B-q+1)
  refine ⟨xs.map (label π q) ++ xs.map (fun x => label π q (lo+x)), ?_, ?_⟩
  · simp only [xs, List.length_append, List.length_map, List.length_range]
    omega
  · rintro a ⟨i,j,ne,hd⟩
    have bound (x y : Fin n) (off : π x ≠ x ∨ π y ≠ y) : gap x.val y.val < 2*q := by
      have hx := x.isLt
      have hy := y.isLt
      unfold gap
      rcases off with h | h
      · have := support x h
        omega
      · have := support y h
        omega
    have moved (x : Fin n) (h : π x ≠ x) : π (π x) ≠ π x := by
      rw [hinv x]
      exact Ne.symm h
    have off := off_axis ne hq hd
    have off' : π (π i) ≠ π i ∨ π (π j) ≠ π j := by
      rcases off with h | h
      · exact Or.inl (moved i h)
      · exact Or.inr (moved j h)
    obtain ⟨x,y,xy,eq⟩ := diag_ordered hinv i j ne hd (bound i j off)
      (bound (π i) (π j) off')
    have key := (label_at π x y xy).trans (congrArg Prod.fst eq)
    have ne' : x ≠ y := by intro e; rw [e] at xy; omega
    apply List.mem_append.mpr
    have hy := y.isLt
    rcases off_axis ne' hq eq with h | h
    · have := support x h
      refine Or.inr (List.mem_map.mpr ⟨x.val-lo, List.mem_range.mpr (by omega), ?_⟩)
      change label π q (lo+(x.val-lo)) = a
      rw [show lo+(x.val-lo) = x.val by omega]
      exact key
    · have := support y h
      exact Or.inl (List.mem_map.mpr ⟨x.val, List.mem_range.mpr (by omega), key⟩)

end RookSwap.Caps

/- RookWinners.lean -/
/-!
The finite list underlying the two counts contains each optimal
placement exactly once. No assumption on its order is made.
-/
namespace RookSmall

private theorem unique_spec (xs : List (List Nat)) :
    (uniqueBoards xs).Nodup ∧ ∀ p, p ∈ uniqueBoards xs ↔ p ∈ xs := by
  induction xs with
  | nil => simp [uniqueBoards]
  | cons x xs ih =>
    obtain ⟨nd, ok⟩ := ih
    by_cases h : x ∈ xs
    · rw [uniqueBoards, if_pos h]
      refine ⟨nd, ?_⟩
      intro p
      rw [ok, List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (e | e)
        · rw [e]
          exact h
        · exact e
    · rw [uniqueBoards, if_neg h, List.nodup_cons]
      refine ⟨⟨fun m => h ((ok x).mp m), nd⟩, ?_⟩
      intro p
      rw [List.mem_cons, List.mem_cons, ok]

private theorem fold_le (xs : List (List Nat × Nat)) (start bound : Nat) :
    xs.foldl (fun m x => max m x.2) start ≤ bound ↔
    start ≤ bound ∧ ∀ x ∈ xs, x.2 ≤ bound := by
  induction xs generalizing start with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    constructor
    · rintro ⟨le, ok⟩
      refine ⟨by omega, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with e | e
      · rw [e]
        omega
      · exact ok y e
    · rintro ⟨le, ok⟩
      have hx : x.2 ≤ bound := ok x (by simp)
      exact ⟨by omega, fun y hy => ok y (List.mem_cons.mpr (Or.inr hy))⟩

theorem maximum_le_iff (n bound : Nat) :
    maximum n ≤ bound ↔ ∀ p, Board n p → score p ≤ bound := by
  unfold maximum
  rw [fold_le]
  constructor
  · rintro ⟨_, ok⟩ p hp
    exact ok (p, score p) (List.mem_map.mpr ⟨p, (mem_boards n p).mpr hp, rfl⟩)
  · intro h
    refine ⟨Nat.zero_le _, ?_⟩
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact h p ((mem_boards n p).mp hp)

theorem winner_iff (n : Nat) (p : List Nat) : p ∈ winners n ↔ Optimal n p := by
  change p ∈ uniqueBoards (((scoredBoards n).filter fun x => x.2 == maximum n).map Prod.fst) ↔ _
  rw [(unique_spec _).2, List.mem_map]
  have upper := (maximum_le_iff n (maximum n)).mp (Nat.le_refl _)
  constructor
  · rintro ⟨x, hx, e⟩
    obtain ⟨hx', hs⟩ := List.mem_filter.mp hx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx'
    change w = p at e
    subst w
    have eq : score p = maximum n := eq_of_beq hs
    refine ⟨(mem_boards n p).mp hw, ?_⟩
    intro z hz
    rw [eq]
    exact upper z hz
  · rintro ⟨hp, opt⟩
    have eq : score p = maximum n :=
      Nat.le_antisymm (upper p hp) ((maximum_le_iff n (score p)).mpr opt)
    refine ⟨(p, score p), List.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
    · exact List.mem_map.mpr ⟨p, (mem_boards n p).mpr hp, rfl⟩
    · simp [eq]

theorem winners_eq (n : Nat) :
    ∃ xs : List (List Nat), xs.Nodup ∧ (∀ p, p ∈ xs ↔ Optimal n p) ∧
      (counts n).2.1 = xs.length ∧
      (counts n).2.2 = (xs.filter fun p => (images p).all fun z => decide (p ≤ z)).length := by
  exact ⟨winners n, (unique_spec _).1, winner_iff n, rfl, rfl⟩

#print axioms winners_eq

end RookSmall

/- RookImages.lean -/
/-!
The two axis reversals generate a four-element orbit. The orbit of the
inverse permutation is disjoint from it, since any overlap would yield
either a half turn or a diagonal symmetry of an optimum.
-/
namespace RookSwap.Images

open RookSwap RookSwap.Bridge RookSwap.Gain

variable {n : Nat}

abbrev BoardFn (n : Nat) := Fin n → Fin n

def X (π : BoardFn n) (i : Fin n) := π (turn i)
def Y (π : BoardFn n) (i : Fin n) := turn (π i)

theorem xx (π : BoardFn n) : X (X π) = π := by
  funext i
  simp only [X, turn_twice]

theorem yy (π : BoardFn n) : Y (Y π) = π := by
  funext i
  simp only [Y, turn_twice]

theorem yx (π : BoardFn n) : Y (X π) = X (Y π) := rfl

theorem rowsX (π : BoardFn n) : rows (X π) = (rows π).reverse := by
  apply List.ext_getElem (by simp only [List.length_reverse, rows_length])
  intro i hi hj
  rw [List.getElem_reverse hj]
  simp [rows, X, turn] <;> rfl

theorem rowsY (π : BoardFn n) :
    rows (Y π) = RookSmall.flipRows (rows π) := by
  unfold RookSmall.flipRows
  rw [rows_length]
  simp only [rows, Y, turn, List.map_map, Function.comp_def]

theorem rows_inj (π σ : BoardFn n) (h : rows π = rows σ) : π = σ := by
  funext i
  apply Fin.ext
  rw [← row_at π i, ← row_at σ i, h]

theorem index_at (xs : List Nat) (nd : xs.Nodup) {i : Nat}
    (h : i < xs.length) : xs.idxOf xs[i] = i := by
  induction xs generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    obtain ⟨fresh, ns⟩ := List.nodup_cons.mp nd
    cases i with
    | zero => simp
    | succ j =>
      have hj : j < xs.length := Nat.lt_of_succ_lt_succ h
      have ne : x ≠ xs[j] := by
        intro he
        apply fresh
        rw [he]
        exact List.mem_iff_getElem.mpr ⟨j, hj, rfl⟩
      simp [List.idxOf_cons, beq_eq_false_iff_ne.mpr ne, ih ns hj]

theorem rowsInv (π σ : BoardFn n) (legal : isPerm π) (right : ∀ i, π (σ i) = i) :
    rows σ = (List.range (rows π).length).map (fun y => (rows π).idxOf y) := by
  have pr : (rows π).Perm (List.range n) := valid_rows legal
  have nd := pr.symm.nodup List.nodup_range
  rw [rows_length]
  apply List.ext_getElem (by simp only [rows_length, List.length_map, List.length_range])
  intro i hi hj
  have hin : i < n := by simpa only [rows_length] using hi
  let j : Fin n := ⟨i, hin⟩
  have hs : (σ j).val < (rows π).length := by rw [rows_length]; exact (σ j).isLt
  have he : (rows π)[(σ j).val]'hs = i := by
    have e := row_at π (σ j)
    rw [getElem!_pos (rows π) (σ j).val hs, right] at e
    exact e
  have e := index_at (rows π) nd hs
  rw [he] at e
  have k : (rows σ)[i]! = (σ j).val := row_at σ j
  rw [getElem!_pos (rows σ) i hi] at k
  rw [List.getElem_map, List.getElem_range]
  exact k.trans e.symm

theorem optimalY (π : BoardFn n) (opt : optimum π) : optimum (Y π) := by
  have eq : score (Y π) = score π := by
    simp only [score, directions, raw, dir, Y, gap_turn]
  refine ⟨?_, ?_⟩
  · intro i j h
    have e := congrArg turn h
    simp only [Y, turn_twice] at e
    exact opt.1 i j e
  · intro σ h
    rw [eq]
    exact opt.2 σ h

def orbit (π : BoardFn n) := [π, X π, Y π, X (Y π)]

theorem orbit_nd (hn : 9 ≤ n) (π σ : BoardFn n)
    (left : ∀ i, σ (π i) = i) (right : ∀ i, π (σ i) = i)
    (anti : X π ≠ Y π) : (orbit π).Nodup := by
  let z : Fin n := ⟨0, by omega⟩
  have changed : z ≠ turn z := by
    intro h
    have hv := congrArg Fin.val h
    simp only [turn, z] at hv
    omega
  have ax : π ≠ X π := by
    intro he
    have h := congrArg σ (congrFun he z)
    simp only [X, left] at h
    exact changed h
  have ay : π ≠ Y π := by
    intro he
    have h := congrFun he (σ z)
    simp only [Y, right] at h
    exact changed h
  have axy : π ≠ X (Y π) := by
    intro he
    exact anti ((congrArg X he).trans (xx (Y π)))
  have xxy : X π ≠ X (Y π) := by
    intro he
    exact ay ((xx π).symm.trans ((congrArg X he).trans (xx (Y π))))
  have yxy : Y π ≠ X (Y π) := by
    intro he
    have e := congrArg Y he
    simp only [yx, yy] at e
    exact ax e
  simp [orbit, List.nodup_cons, ax, ay, axy, anti, xxy, yxy]

theorem closedX {π σ : BoardFn n} (h : σ ∈ orbit π) : X σ ∈ orbit π := by
  simp only [orbit, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with e|e|e|e <;> rw [e] <;> simp [orbit, xx]

theorem closedY {π σ : BoardFn n} (h : σ ∈ orbit π) : Y σ ∈ orbit π := by
  simp only [orbit, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with e|e|e|e <;> rw [e] <;> simp [orbit, yx, yy]

theorem disjoint {π σ ρ : BoardFn n} (apart : σ ∉ orbit π)
    (h : ρ ∈ orbit π) (t : ρ ∈ orbit σ) : False := by
  apply apart
  simp only [orbit, List.mem_cons, List.not_mem_nil, or_false] at t
  rcases t with e|e|e|e <;> rw [e] at h
  · exact h
  · simpa only [xx] using closedX h
  · simpa only [yy] using closedY h
  · simpa only [xx, yy] using closedY (closedX h)

theorem together {xs ys : List (BoardFn n)}
    (ndx : xs.Nodup) (ndy : ys.Nodup) (sep : ∀ z, z ∈ xs → z ∈ ys → False) :
    (xs ++ ys).Nodup := by
  refine List.nodup_append.mpr ⟨ndx, ndy, ?_⟩
  rintro z hx _ hy rfl
  exact sep z hx hy

theorem map_rows {xs : List (BoardFn n)} (nd : xs.Nodup) :
    (xs.map rows).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨ne, ns⟩ := List.nodup_cons.mp nd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih ns⟩
    intro h
    obtain ⟨y, m, he⟩ := List.mem_map.mp h
    exact ne ((rows_inj y x he) ▸ m)

def four (p : List Nat) :=
  [p, p.reverse, RookSmall.flipRows p, (RookSmall.flipRows p).reverse]

theorem four_eq (π : BoardFn n) : four (rows π) = (orbit π).map rows := by
  simp only [four, orbit, List.map_cons, List.map_nil, rowsX, rowsY]

theorem large_asymmetry (n : Nat) (hn : 9 ≤ n)
    (noHalf : ∀ π : Fin n → Fin n, optimum π → (∀ i, π (turn i) = turn (π i)) → False)
    (noDiag : ∀ π : Fin n → Fin n, optimum π → (∀ i, π (π i) = i) → False) :
    RookSmall.AsymmetricOptima n := by
  intro p hp
  obtain ⟨π, opt, hπ⟩ := of_optimal hp
  obtain ⟨σ, left, right⟩ := Caps.inverse_of_legal opt.1
  have anti : X π ≠ Y π := fun e => noHalf π opt (congrFun e)
  have anti' : X σ ≠ Y σ := by
    intro e
    apply noHalf π opt
    intro i
    have h := congrArg π (congrFun e (π i))
    unfold X Y at h
    rw [left i, right (turn (π i))] at h
    exact h.symm
  have square : (∀ i, π (π i) = turn i) → False := by
    intro sq
    apply noHalf π opt
    intro i
    exact (congrArg π (sq i).symm).trans (sq (π i))
  have apart : σ ∉ orbit π := by
    intro h
    simp only [orbit, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with e|e|e|e
    · rw [e] at left
      exact noDiag π opt left
    · apply square
      intro i
      have he := right (turn i)
      rw [e] at he
      simpa only [X, turn_twice] using he
    · apply square
      intro i
      have he := congrArg turn (left i)
      rw [e] at he
      simpa only [Y, turn_twice] using he
    · apply noDiag (Y π) (optimalY π opt)
      intro i
      have he := left i
      rw [e] at he
      exact he
  rw [← hπ]
  change (four (rows π) ++ four ((List.range (rows π).length).map
    (fun y => (rows π).idxOf y))).Nodup
  rw [← rowsInv π σ opt.1 right, four_eq π, four_eq σ, ← List.map_append]
  exact map_rows (together (orbit_nd hn π σ left right anti)
    (orbit_nd hn σ π right left anti') (fun _ => disjoint apart))

end RookSwap.Images

/- RookImageClosure.lean -/
/-!
Every dihedral image has the same score, and has precisely the
same set of dihedral images. This is useful for counting classes.
-/
namespace RookSwap.Images

open RookSwap RookSwap.Bridge RookSwap.Gain

variable {n : Nat}

theorem optimalX (π : BoardFn n) (opt : optimum π) : optimum (X π) := by
  have legal : isPerm (X π) := by
    intro i j h
    have e := congrArg turn (opt.1 (turn i) (turn j) h)
    simpa only [turn_twice] using e
  have sub : directions π ⊆ directions (X π) := by
    intro d hd
    obtain ⟨i,j,ne,eq⟩ := (mem_directions π d).mp hd
    have ne' : turn i ≠ turn j := by
      intro e
      have k := congrArg turn e
      rw [turn_twice, turn_twice] at k
      exact ne k
    apply (mem_directions _ d).mpr
    refine ⟨turn i, turn j, ne', ?_⟩
    simp only [dir, X, turn_twice, gap_turn]
    exact eq
  have le : score π ≤ score (X π) := (nodup_distinct (raw π)).length_le_of_subset sub
  exact ⟨legal, fun σ h => Nat.le_trans (opt.2 σ h) le⟩

theorem optimalInv (π σ : BoardFn n) (opt : optimum π)
    (left : ∀ i, σ (π i) = i) (right : ∀ i, π (σ i) = i) : optimum σ := by
  have legal : isPerm σ := by
    intro i j h
    have e := congrArg π h
    rw [right, right] at e
    exact e
  have sub : directions π ⊆ directions σ := by
    intro d hd
    obtain ⟨i,j,ne,eq⟩ := (mem_directions π d).mp hd
    apply (mem_directions _ d).mpr
    refine ⟨π i, π j, fun e => ne (opt.1 i j e), ?_⟩
    unfold dir
    rw [left, left, normalize_comm]
    exact eq
  have le : score π ≤ score σ := (nodup_distinct (raw π)).length_le_of_subset sub
  exact ⟨legal, fun ρ h => Nat.le_trans (opt.2 ρ h) le⟩

theorem orbit_eq {π τ : BoardFn n} (h : τ ∈ orbit π) (ρ : BoardFn n) :
    ρ ∈ orbit τ ↔ ρ ∈ orbit π := by
  have sub {a b c : BoardFn n} (ha : b ∈ orbit a) (hb : c ∈ orbit b) : c ∈ orbit a := by
    simp only [orbit, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with e|e|e|e <;> rw [e]
    · exact ha
    · exact closedX ha
    · exact closedY ha
    · exact closedX (closedY ha)
  have rev : π ∈ orbit τ := by
    simp only [orbit, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with e|e|e|e <;> rw [e] <;> simp [orbit, xx, yy, yx]
  exact ⟨sub h, sub rev⟩

theorem inverse_orbit {π σ τ : BoardFn n} (opt : optimum π)
    (_left : ∀ i, σ (π i) = i) (right : ∀ i, π (σ i) = i)
    (h : τ ∈ orbit π) :
    optimum τ ∧ ∃ μ ∈ orbit σ, ∀ i, τ (μ i) = i := by
  simp only [orbit, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with e|e|e|e <;> rw [e]
  · exact ⟨opt, σ, by simp [orbit], right⟩
  · exact ⟨optimalX π opt, Y σ, by simp [orbit], by
      intro i
      simp only [X, Y, turn_twice, right]⟩
  · exact ⟨optimalY π opt, X σ, by simp [orbit], by
      intro i
      simp only [X, Y, right, turn_twice]⟩
  · exact ⟨optimalX (Y π) (optimalY π opt), X (Y σ), by simp [orbit], by
      intro i
      simp only [X, Y, turn_twice, right]⟩

theorem images_iff {π σ : BoardFn n} (legal : isPerm π)
    (right : ∀ i, π (σ i) = i) (t : List Nat) :
    t ∈ RookSmall.images (rows π) ↔
      ∃ τ : BoardFn n, (τ ∈ orbit π ∨ τ ∈ orbit σ) ∧ rows τ = t := by
  change t ∈ four (rows π) ++ four ((List.range (rows π).length).map
    (fun y => (rows π).idxOf y)) ↔ _
  rw [← rowsInv π σ legal right, four_eq π, four_eq σ, ← List.map_append, List.mem_map]
  simp only [List.mem_append]

theorem images_orbit {π σ τ : BoardFn n} (opt : optimum π)
    (left : ∀ i, σ (π i) = i) (right : ∀ i, π (σ i) = i)
    (h : τ ∈ orbit π) : RookSmall.Optimal n (rows τ) ∧
      ∀ t, t ∈ RookSmall.images (rows τ) ↔ t ∈ RookSmall.images (rows π) := by
  obtain ⟨opt', μ, hm, inv⟩ := inverse_orbit opt left right h
  refine ⟨(list_optimal_iff τ opt'.1).mpr opt', ?_⟩
  intro t
  rw [images_iff opt'.1 inv, images_iff opt.1 right]
  simp only [orbit_eq h, orbit_eq hm]

theorem images_closed {p z : List Nat} (hp : RookSmall.Optimal n p)
    (hz : z ∈ RookSmall.images p) :
    RookSmall.Optimal n z ∧ ∀ t, t ∈ RookSmall.images z ↔ t ∈ RookSmall.images p := by
  obtain ⟨π, opt, hπ⟩ := of_optimal hp
  obtain ⟨σ, left, right⟩ := Caps.inverse_of_legal opt.1
  rw [← hπ] at hz ⊢
  obtain ⟨τ, h, he⟩ := (images_iff opt.1 right z).mp hz
  rw [← he]
  rcases h with h | h
  · exact images_orbit opt left right h
  · have opt' := optimalInv π σ opt left right
    obtain ⟨legal, same⟩ := images_orbit opt' right left h
    refine ⟨legal, ?_⟩
    intro t
    rw [same t, images_iff opt'.1 left, images_iff opt.1 right]
    simp only [or_comm]

end RookSwap.Images

/- RookCount.lean -/
/-!
The exact counting identity. The second count in the triple enumerates
all optima and the third count selects the lexicographically least
optimum in each orbit. Concatenating the orbits of those representatives
recovers the full list of optima up to permutation.
-/
namespace RookSwap.Count

open RookSmall RookSwap.Images

private def selected (p : List Nat) : Bool :=
  (images p).all (fun z => decide (p ≤ z))

private theorem is_selected (p : List Nat) :
    selected p = true ↔ ∀ z ∈ images p, p ≤ z := by
  simp only [selected, List.all_eq_true, decide_eq_true_eq]

private theorem self_image (p : List Nat) : p ∈ images p := by
  exact List.mem_cons.mpr (Or.inl rfl)

private theorem smallest (p : List Nat) (xs : List (List Nat)) :
    ∃ q ∈ p :: xs, ∀ z ∈ p :: xs, q ≤ z := by
  induction xs generalizing p with
  | nil => exact ⟨p, by simp, by simp [List.le_refl]⟩
  | cons x xs ih =>
    obtain ⟨q, hq, least⟩ := ih x
    rcases List.le_total p q with h | h
    · refine ⟨p, List.mem_cons.mpr (Or.inl rfl), ?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with e | e
      · subst z
        exact List.le_refl _
      · exact List.le_trans h (least z e)
    · refine ⟨q, List.mem_cons.mpr (Or.inr hq), ?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with e | e
      · rw [e]
        exact h
      · exact least z e

variable {n : Nat}

private theorem select_image {p : List Nat} (hp : Optimal n p) :
    ∃ q, Optimal n q ∧ selected q = true ∧ p ∈ images q := by
  have first : ∃ q ∈ images p, ∀ z ∈ images p, q ≤ z := by
    unfold images
    exact smallest p _
  obtain ⟨q, hq, best⟩ := first
  obtain ⟨opt, eq⟩ := images_closed hp hq
  exact ⟨q, opt, (is_selected q).mpr (fun z h => best z ((eq z).mp h)),
    (eq p).mpr (self_image p)⟩

private theorem same_rep {p q z : List Nat}
    (hp : Optimal n p) (hq : Optimal n q) (sp : selected p = true)
    (sq : selected q = true) (zp : z ∈ images p) (zq : z ∈ images q) : p = q := by
  have ep := (images_closed hp zp).2
  have eq := (images_closed hq zq).2
  have pq := (is_selected p).mp sp q ((ep q).mp ((eq q).mpr (self_image q)))
  have qp := (is_selected q).mp sq p ((eq p).mp ((ep p).mpr (self_image p)))
  exact List.le_antisymm pq qp

private theorem unique_images (asymm : AsymmetricOptima n) (rs : List (List Nat))
    (nd : rs.Nodup) (rep : ∀ p ∈ rs, Optimal n p ∧ selected p = true) :
    (rs.flatMap images).Nodup := by
  induction rs with
  | nil => simp
  | cons p rs ih =>
    obtain ⟨out, nt⟩ := List.nodup_cons.mp nd
    obtain ⟨opt, sp⟩ := rep p (List.mem_cons.mpr (Or.inl rfl))
    have tailRep : ∀ q ∈ rs, Optimal n q ∧ selected q = true :=
      fun q h => rep q (List.mem_cons.mpr (Or.inr h))
    rw [List.flatMap_cons]
    refine List.nodup_append.mpr ⟨asymm p opt, ih nt tailRep, ?_⟩
    intro z hz y hy e
    subst y
    obtain ⟨q, hq, h⟩ := List.mem_flatMap.mp hy
    have eq := same_rep opt (tailRep q hq).1 sp (tailRep q hq).2 hz h
    exact out (eq.symm ▸ hq)

private theorem eight (rs : List (List Nat)) :
    (rs.flatMap images).length = 8 * rs.length := by
  induction rs with
  | nil => rfl
  | cons p rs ih =>
    have k : (images p).length = 8 := rfl
    rw [List.flatMap_cons, List.length_append, k, ih, List.length_cons]
    omega

/-- For every order satisfying pointwise asymmetry, A321532 = 8·A321534. -/
theorem counts_eq (n : Nat) (asymm : AsymmetricOptima n) :
    (counts n).2.1 = 8 * (counts n).2.2 := by
  obtain ⟨xs, nd, ok, allEq, repEq⟩ := winners_eq n
  let rs := xs.filter selected
  have nd' : rs.Nodup := List.Nodup.sublist List.filter_sublist nd
  have rep : ∀ p ∈ rs, Optimal n p ∧ selected p = true := by
    intro p h
    obtain ⟨mem, s⟩ := List.mem_filter.mp h
    exact ⟨(ok p).mp mem, s⟩
  have pm : xs.Perm (rs.flatMap images) := by
    apply (List.perm_ext_iff_of_nodup nd (unique_images asymm rs nd' rep)).mpr
    intro p
    rw [ok p, List.mem_flatMap]
    constructor
    · intro hp
      obtain ⟨q, opt, s, mem⟩ := select_image hp
      exact ⟨q, List.mem_filter.mpr ⟨(ok q).mpr opt, s⟩, mem⟩
    · rintro ⟨q, hq, mem⟩
      exact (images_closed (rep q hq).1 mem).1
  rw [allEq, repEq]
  exact pm.length_eq.trans (eight rs)

end RookSwap.Count

/- RookExchange.lean -/
/-!
For a fixed anchor rook and a list of potential partners, count new
directions by their larger component. This gives the upper side of the
two swap inequalities. The coordinate incidence lower bounds are
explicit premises of the last two theorems.
-/

namespace RookSwap.Exchange

open RookSwap RookSwap.Gain RookBounds

variable {n : Nat}

def hit (π : Fin n → Fin n) (u v : Fin n) (q : Nat) : Prop :=
  ∃ a, present (swap π u v) (a,q) ∧ ¬ present π (a,q)

/-- A primitive new displacement to an unmoved third rook witnesses a hit. -/
theorem coordinate_hit (π : Fin n → Fin n) (u v w : Fin n)
    {a q : Nat} (hx : w.val = u.val + q) (hq : 0 < q)
    (hy : gap (π v).val (π w).val = a) (ha : 0 < a) (hlt : a < q)
    (hgcd : Nat.gcd q a = 1) (absent : ¬ present π (a,q)) :
    hit π u v q := by
  have hwu : w ≠ u := by
    intro e
    rw [e] at hx
    omega
  have hwv : w ≠ v := by
    intro e
    rw [e] at hy
    unfold gap at hy
    omega
  have hg : gap u.val w.val = q := by
    unfold gap
    omega
  have eu : swap π u v u = π v := by simp [swap]
  have ew : swap π u v w = π w := by simp [swap, hwu, hwv]
  refine ⟨a, ⟨u, w, Ne.symm hwu, ?_⟩, absent⟩
  unfold dir
  rw [eu, ew, hg, hy]
  have m : min q a = a := by omega
  have M : max q a = q := by omega
  simp [normalize, m, M, hgcd]

private theorem extract (π : Fin n → Fin n) (u v : Fin n)
    (qs : List Nat) (nd : qs.Nodup) (hall : ∀ q ∈ qs, hit π u v q) :
    ∃ ds : List Direction, gains π (swap π u v) ds ∧ ds.length = qs.length ∧
      ∀ d ∈ ds, d.2 ∈ qs := by
  induction qs with
  | nil => exact ⟨[], ⟨by simp, by simp⟩, rfl, by simp⟩
  | cons q qs ih =>
    obtain ⟨fresh, nt⟩ := List.nodup_cons.mp nd
    obtain ⟨a, ha⟩ := hall q (by simp)
    obtain ⟨ds, ⟨nds, good⟩, len, proj⟩ :=
      ih nt (fun r hr => hall r (List.mem_cons.mpr (Or.inr hr)))
    refine ⟨(a,q) :: ds, ⟨?_, ?_⟩, ?_, ?_⟩
    · exact List.nodup_cons.mpr ⟨fun m => fresh (proj (a,q) m), nds⟩
    · intro d hd
      rcases List.mem_cons.mp hd with e | e
      · rw [e]
        exact ha
      · exact good d e
    · simp [len]
    · intro d hd
      rcases List.mem_cons.mp hd with e | e
      · rw [e]
        exact List.mem_cons.mpr (Or.inl rfl)
      · exact List.mem_cons.mpr (Or.inr (proj d e))

open Classical in
noncomputable def bonus (π : Fin n → Fin n) (u v : Fin n) (q : Nat) : Nat :=
  if hit π u v q then 1 else 0

private theorem collect (π : Fin n → Fin n) (u v : Fin n) (b : Nat) :
    ∃ qs : List Nat, qs.Nodup ∧ qs.length = total (bonus π u v) b ∧
      ∀ q ∈ qs, q < b ∧ hit π u v q := by
  induction b with
  | zero => exact ⟨[], by simp, rfl, by simp⟩
  | succ b ih =>
    obtain ⟨qs, nd, len, hall⟩ := ih
    by_cases h : hit π u v b
    · refine ⟨b :: qs, ?_, ?_, ?_⟩
      · exact List.nodup_cons.mpr ⟨fun m => Nat.lt_irrefl b (hall b m).1, nd⟩
      · rw [List.length_cons, len, total_succ (bonus π u v) b]
        have hb : bonus π u v b = 1 := by unfold bonus; rw [if_pos h]
        rw [hb]
      · intro q hq
        rcases List.mem_cons.mp hq with e | e
        · rw [e]
          exact ⟨Nat.lt_succ_self b, h⟩
        · exact ⟨Nat.lt_succ_of_lt (hall q e).1, (hall q e).2⟩
    · refine ⟨qs, nd, ?_, ?_⟩
      · rw [len, total_succ (bonus π u v) b]
        have hb : bonus π u v b = 0 := by unfold bonus; rw [if_neg h]
        rw [hb, Nat.add_zero]
      · intro q hq
        exact ⟨Nat.lt_succ_of_lt (hall q hq).1, (hall q hq).2⟩

theorem bonus_bound (π : Fin n → Fin n) (u v : Fin n) (b k : Nat)
    (upper : ∀ ds, gains π (swap π u v) ds → ds.length ≤ k) :
    total (bonus π u v) b ≤ k := by
  obtain ⟨qs, nd, len, hall⟩ := collect π u v b
  obtain ⟨ds, good, hd, _⟩ := extract π u v qs nd (fun q h => (hall q h).2)
  rw [← len, ← hd]
  exact upper ds good

def across {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => f x + across f xs

private theorem sum_two (f g : Nat → Nat) (b : Nat) :
    total (fun x => f x + g x) b = total f b + total g b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [total_succ _ b, total_succ f b, total_succ g b, ih]
    omega

theorem double_count {α : Type} (vs : List α) (b k : Nat)
    (f : α → Nat → Nat) (g : Nat → Nat)
    (cols : ∀ v ∈ vs, total (f v) b ≤ k)
    (rows : ∀ q, q < b → g q ≤ across (fun v => f v q) vs) :
    total g b ≤ k * vs.length := by
  have step : ∀ t, t ≤ b → total g t ≤ total (fun q => across (fun v => f v q) vs) t := by
    intro t
    induction t with
    | zero => intro _; exact Nat.le_refl _
    | succ t ih =>
      intro ht
      rw [total_succ g t, total_succ _ t]
      exact Nat.add_le_add (ih (by omega)) (rows t ht)
  apply Nat.le_trans (step b (Nat.le_refl b))
  clear rows step
  induction vs with
  | nil =>
    have zero : total (fun _ => 0) b = 0 := by
      clear cols
      induction b with
      | zero => rfl
      | succ b ih => rw [total_succ _ b, ih, Nat.add_zero]
    change total (fun _ => 0) b ≤ k * 0
    rw [zero, Nat.mul_zero] <;> exact Nat.le_refl _
  | cons v vs ih =>
    have one := cols v (by simp)
    have rest := ih (fun w hw => cols w (List.mem_cons.mpr (Or.inr hw)))
    change total (fun q => f v q + across (fun w => f w q) vs) b ≤ _
    rw [sum_two (f v) (fun q => across (fun w => f w q) vs) b,
        List.length_cons, Nat.mul_succ]
    omega

theorem half_necessary {π : Fin n → Fin n} (opt : optimum π)
    (u : Fin n) (symm : ∀ i, π (turn i) = turn (π i)) (hu : turn u ≠ u)
    (vs : List (Fin n)) (hv : ∀ v ∈ vs, turn v ≠ v ∧ turn u ≠ v)
    (len : vs.length ≤ n-1)
    (rows : ∀ q, q < n → halfTerm phi n q ≤ across (fun v => bonus π u v q) vs) :
    half phi n ≤ 3*(n-1) := by
  refine Nat.le_trans ?_ (Nat.mul_le_mul_left 3 len)
  refine double_count vs n 3 (bonus π u) (halfTerm phi n) ?_ rows
  intro v mem
  exact bonus_bound π u v n 3 (fun _ h =>
    halfTurn_bound opt u v symm hu (hv v mem).1 (hv v mem).2 h)

theorem diagonal_necessary (hn : 6 ≤ n) {π : Fin n → Fin n} (opt : optimum π)
    (u : Fin n) (hinv : ∀ i, π (π i) = i) (hu : π u ≠ u)
    (B r : Nat) (vs : List (Fin n))
    (hv : ∀ v ∈ vs, π v ≠ v ∧ π u ≠ v) (len : vs.length ≤ r-2)
    (rows : ∀ q, q < B+1 →
      diagTerm phi B r q ≤ across (fun v => bonus π u v q) vs) :
    diag phi B r ≤ r-2 := by
  have h : diag phi B r ≤ 1 * vs.length := by
    refine double_count vs (B+1) 1 (bonus π u) (diagTerm phi B r) ?_ rows
    intro v mem
    exact bonus_bound π u v (B+1) 1 (fun _ g =>
      diagonal_bound hn opt u v hinv hu (hv v mem).1 (hv v mem).2 g)
  rw [Nat.one_mul] at h
  exact Nat.le_trans h len

end RookSwap.Exchange

/- RookRows.lean -/
/-!
Local lower bound on the number of profitable partner rows for a given q.
The proof chooses one row per reduced residue, excludes previously seen
directions at a cost of at most two rows each, and counts what is left.
-/
namespace RookSwap.Rows

open RookSwap RookSwap.Exchange RookBounds

variable {n : Nat}

private def chooseRow (n q s t : Nat) :=
  if s+t < n then s+t else s+t-q

private theorem row_injective {q s t b : Nat} (hn : q ≤ n) (ht : t < q) (hb : b < q)
    (eq : chooseRow n q s t = chooseRow n q s b) : t = b := by
  unfold chooseRow at eq
  by_cases i : s+t < n <;> by_cases j : s+b < n <;> simp [i, j] at eq <;> omega

private theorem valid_row {q s t lo : Nat} (ht : t < q) (hq : 2 ≤ q)
    (hlo : lo + q ≤ n) (hs : lo ≤ s) (hsn : s < n)
    (hcop : Nat.gcd t q = 1) :
    lo ≤ chooseRow n q s t ∧ chooseRow n q s t < n ∧
    0 < gap (chooseRow n q s t) s ∧ gap (chooseRow n q s t) s < q ∧
    Nat.gcd q (gap (chooseRow n q s t) s) = 1 := by
  have pos : 0 < t := by
    by_cases h : t = 0
    · rw [h, Nat.gcd_zero_left] at hcop
      omega
    · omega
  unfold chooseRow
  by_cases a : s+t < n
  · rw [if_pos a, show gap (s+t) s = t by unfold gap; omega]
    exact ⟨by omega, a, pos, ht, (Nat.gcd_comm q t).trans hcop⟩
  · have gd : Nat.gcd q (q-t) = 1 := by
      have h₁ := Nat.gcd_dvd_left q (q-t)
      have h₂ := Nat.gcd_dvd_right q (q-t)
      have h₃ := Nat.dvd_sub h₁ h₂
      rw [show q-(q-t) = t by omega] at h₃
      have h₄ := Nat.dvd_gcd h₃ h₁
      rw [hcop] at h₄
      exact Nat.eq_one_of_dvd_one h₄
    rw [if_neg a, show gap (s+t-q) s = q-t by unfold gap; omega]
    exact ⟨by omega, by omega, by omega, by omega, gd⟩

private theorem primitive_rows (n q s m : Nat) (hn : q ≤ n) (hm : m ≤ q) :
    ∃ ys : List Nat, ys.Nodup ∧
      ys.length = total (fun t => if Nat.gcd t q = 1 then 1 else 0) m ∧
      ∀ y ∈ ys, ∃ t, t < m ∧ Nat.gcd t q = 1 ∧ y = chooseRow n q s t := by
  induction m with
  | zero => exact ⟨[], by simp, rfl, by simp⟩
  | succ m ih =>
    obtain ⟨ys, nd, len, all⟩ := ih (by omega)
    by_cases h : Nat.gcd m q = 1
    · refine ⟨chooseRow n q s m :: ys, ?_, ?_, ?_⟩
      · refine List.nodup_cons.mpr ⟨?_, nd⟩
        intro mem
        obtain ⟨t, ht, _, e⟩ := all _ mem
        have eq := row_injective (n:=n) (q:=q) (s:=s) (t:=m) (b:=t) hn hm (by omega) e
        omega
      · rw [List.length_cons, len, total_succ _ m, if_pos h]
      · intro y hy
        rcases List.mem_cons.mp hy with e | e
        · exact ⟨m, Nat.lt_succ_self m, h, e⟩
        · obtain ⟨t, ht, hg, eq⟩ := all y e
          exact ⟨t, Nat.lt_succ_of_lt ht, hg, eq⟩
    · refine ⟨ys, nd, ?_, ?_⟩
      · rw [len, total_succ _ m, if_neg h, Nat.add_zero]
      · intro y hy
        obtain ⟨t, ht, hg, eq⟩ := all y hy
        exact ⟨t, Nat.lt_succ_of_lt ht, hg, eq⟩

private def blocked (s : Nat) : List Nat → List Nat
  | [] => []
  | a :: ds => (s+a) :: (s-a) :: blocked s ds

private theorem blocked_size (s : Nat) (ds : List Nat) :
    (blocked s ds).length = 2*ds.length := by
  induction ds with
  | nil => rfl
  | cons x xs ih =>
    rw [blocked, List.length_cons, List.length_cons, ih, List.length_cons]
    omega

private theorem mem_blocked (s y : Nat) (ds : List Nat) (h : gap y s ∈ ds) :
    y ∈ blocked s ds := by
  induction ds with
  | nil => simp at h
  | cons x xs ih =>
    rw [blocked, List.mem_cons, List.mem_cons]
    rcases List.mem_cons.mp h with e | e
    · unfold gap at e
      by_cases hys : s ≤ y
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (ih e))

open Classical in
private noncomputable def targets (π : Fin n → Fin n) (u : Fin n) (q : Nat) :
    List (Fin n) → List Nat
  | [] => []
  | v :: vs => if hit π u v q then (π v).val :: targets π u q vs else targets π u q vs

private theorem targets_size (π : Fin n → Fin n) (u : Fin n) (q : Nat)
    (vs : List (Fin n)) :
    (targets π u q vs).length = across (fun v => bonus π u v q) vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [targets, across]
    by_cases h : hit π u v q
    · have one : bonus π u v q = 1 := by unfold bonus; rw [if_pos h]
      rw [if_pos h, List.length_cons, ih, one, Nat.add_comm]
    · have zero : bonus π u v q = 0 := by unfold bonus; rw [if_neg h]
      rw [if_neg h, ih, zero, Nat.zero_add]

private theorem mem_targets {π : Fin n → Fin n} {u v : Fin n} {q : Nat}
    (vs : List (Fin n)) (hv : v ∈ vs) (h : hit π u v q) :
    (π v).val ∈ targets π u q vs := by
  induction vs with
  | nil => simp at hv
  | cons t ts ih =>
    rw [targets]
    rcases List.mem_cons.mp hv with e | e
    · subst t
      rw [if_pos h]
      exact List.mem_cons.mpr (Or.inl rfl)
    · split
      · exact List.mem_cons.mpr (Or.inr (ih e))
      · exact ih e

/-- The total number of primitive opportunities for this q is at most the
number of excluded rows plus twice the number of existing q-directions
plus the number of genuine gains. The partners are indexed by column. -/
theorem row_count (π : Fin n → Fin n) (u w : Fin n)
    (lo q : Nat) (hq : 2 ≤ q) (hx : w.val = u.val + q)
    (hlo : lo+q ≤ n) (hs : lo ≤ (π w).val)
    (vs : List (Fin n)) (excluded old : List Nat)
    (cover : ∀ y, lo ≤ y → y < n →
      y ∈ excluded ∨ y = (π u).val ∨ ∃ v ∈ vs, y = (π v).val)
    (seen : ∀ a, present π (a,q) → a ∈ old) :
    phi q ≤ excluded.length + 2*old.length + across (fun v => bonus π u v q) vs := by
  obtain ⟨ys, nd, len, all⟩ := primitive_rows n q (π w).val q (by omega) (Nat.le_refl q)
  have sub : ys ⊆ (excluded ++ blocked (π w).val old) ++ targets π u q vs := by
    intro y hy
    obtain ⟨t, ht, hg, eq⟩ := all y hy
    have good := valid_row ht hq hlo hs (π w).isLt hg
    rw [← eq] at good
    obtain ⟨yl, yu, pos, lt, cop⟩ := good
    rw [List.mem_append, List.mem_append]
    by_cases existed : present π (gap y (π w).val, q)
    · exact Or.inl (Or.inr (mem_blocked _ _ _ (seen _ existed)))
    rcases cover y yl yu with h | h | h
    · exact Or.inl (Or.inl h)
    · have uw : u ≠ w := by intro e; rw [e] at hx; omega
      exfalso
      apply existed
      refine ⟨u, w, uw, ?_⟩
      have gx : gap u.val w.val = q := by unfold gap; omega
      have m : min q (gap y (π w).val) = gap y (π w).val := by omega
      have M : max q (gap y (π w).val) = q := by omega
      unfold dir
      rw [gx, ← h]
      simp [normalize, cop, m, M]
    · obtain ⟨v, hv, ey⟩ := h
      have actual : hit π u v q :=
        coordinate_hit π u v w hx (by omega) (congrArg (fun z => gap z (π w).val) ey.symm)
          pos lt cop existed
      exact Or.inr (ey.symm ▸ mem_targets vs hv actual)
  have count := nd.length_le_of_subset sub
  rw [len, List.length_append, List.length_append, blocked_size, targets_size] at count
  exact count

end RookSwap.Rows

/- RookLocal.lean -/
/-!
Swap inequalities (1) and (2) for optimal symmetric boards. In (2), the
leftmost off-axis column is taken on the side with the shorter fixed
margin. The proof retains the support condition as an explicit hypothesis.
-/
namespace RookSwap.Local

open RookSwap RookSwap.Exchange RookSwap.Caps RookBounds

variable {n : Nat}

def moved (g : Fin n → Fin n) :=
  (List.finRange n).filter (fun v => decide (g v ≠ v))

private def partners (g : Fin n → Fin n) (u : Fin n) :=
  (List.finRange n).filter (fun v => decide (g v ≠ v ∧ g u ≠ v ∧ u ≠ v))

private theorem fin_nodup (n : Nat) : (List.finRange n).Nodup := by
  apply List.nodup_iff_eq_of_getElem_eq.mpr
  intro i j hi hj e
  simpa using congrArg Fin.val e

private theorem filter_nodup (f : Fin n → Bool) (xs : List (Fin n)) (h : xs.Nodup) :
    (xs.filter f).Nodup := List.Nodup.sublist List.filter_sublist h

private theorem mem_moved (g : Fin n → Fin n) (v : Fin n) :
    v ∈ moved g ↔ g v ≠ v := by
  simp [moved, List.mem_finRange]

private theorem mem_partners (g : Fin n → Fin n) (u v : Fin n) :
    v ∈ partners g u ↔ g v ≠ v ∧ g u ≠ v ∧ u ≠ v := by
  simp [partners, List.mem_finRange]

private theorem partner_bound (g : Fin n → Fin n) (u : Fin n)
    (inv : ∀ i, g (g i) = i) (hu : g u ≠ u) :
    (partners g u).length + 2 ≤ (moved g).length := by
  have nd : (u :: g u :: partners g u).Nodup := by
    rw [List.nodup_cons, List.nodup_cons]
    have h1 : u ∉ partners g u := fun h => ((mem_partners g u u).mp h).2.2 rfl
    have h2 : g u ∉ partners g u := fun h => ((mem_partners g u _).mp h).2.1 rfl
    exact ⟨by simp [Ne.symm hu, h1], h2,
      filter_nodup (fun v => decide (g v ≠ v ∧ g u ≠ v ∧ u ≠ v)) _ (fin_nodup n)⟩
  have sub : u :: g u :: partners g u ⊆ moved g := by
    intro v hv
    apply (mem_moved g v).mpr
    rw [List.mem_cons, List.mem_cons] at hv
    rcases hv with h | h | h
    · rw [h]
      exact hu
    · rw [h, inv u]
      exact Ne.symm hu
    · exact ((mem_partners g u v).mp h).1
  exact nd.length_le_of_subset sub

theorem half_swap {π : Fin n → Fin n} (opt : Gain.optimum π)
    (hn : 54 ≤ n) (symm : ∀ i, π (turn i) = turn (π i)) :
    half phi n ≤ 3*(n-1) := by
  let u : Fin n := ⟨0, by omega⟩
  have hu : turn u ≠ u := by
    intro e
    have h := congrArg Fin.val e
    simp only [turn, u] at h
    omega
  let vs := partners turn u
  have hv : ∀ v ∈ vs, turn v ≠ v ∧ turn u ≠ v := by
    intro v h
    have e := (mem_partners turn u v).mp h
    exact ⟨e.1,e.2.1⟩
  have len : vs.length ≤ n-1 := by
    have a : vs.length + 2 ≤ (moved (n:=n) turn).length :=
      partner_bound turn u turn_twice hu
    have b : (moved (n:=n) turn).length ≤ n := by
      unfold moved
      simpa only [List.length_finRange] using
        (List.length_filter_le (fun v : Fin n => decide (turn v ≠ v)) (List.finRange n))
    omega
  refine half_necessary opt u symm hu vs hv len ?_
  intro q hq
  unfold halfTerm
  by_cases big : n ≤ 2*q
  · rw [if_pos big]
    obtain ⟨old, size, seen⟩ := half_labels opt.1 symm big
    let excluded := [(π (turn u)).val, n/2]
    have cover : ∀ y, 0 ≤ y → y < n →
        y ∈ excluded ∨ y = (π u).val ∨ ∃ v ∈ vs, y = (π v).val := by
      intro y _ hy
      obtain ⟨σ, _, right⟩ := inverse_of_legal opt.1
      let v := σ ⟨y,hy⟩
      have eq : y = (π v).val := (congrArg Fin.val (right ⟨y,hy⟩)).symm
      by_cases f : turn v = v
      · have fixed : turn (π v) = π v := (symm v).symm.trans (congrArg π f)
        have h := congrArg Fin.val fixed
        have l := (π v).isLt
        simp only [turn] at h
        have ey : y = n/2 := by omega
        exact Or.inl (by simp [excluded, ey])
      by_cases m : turn u = v
      · exact Or.inl (by simp [excluded, m, eq])
      by_cases j : u = v
      · exact Or.inr (Or.inl (by rw [j]; exact eq))
      exact Or.inr (Or.inr ⟨v, (mem_partners turn u v).mpr ⟨f,m,j⟩, eq⟩)
    let w : Fin n := ⟨q,hq⟩
    have hx : w.val = u.val + q := (Nat.zero_add q).symm
    have h := Rows.row_count π u w 0 q (by omega) hx (by omega)
      (Nat.zero_le _) vs excluded old cover seen
    have ex : excluded.length = 2 := rfl
    omega
  · rw [if_neg big]
    exact Nat.zero_le _

private theorem values_nodup (xs : List (Fin n)) (h : xs.Nodup) :
    (xs.map Fin.val).Nodup := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih ht⟩
    intro h
    obtain ⟨j,hj,he⟩ := List.mem_map.mp h
    have e : j = i := Fin.ext he
    exact hn (e ▸ hj)

private def fixedFrom (π : Fin n → Fin n) (lo : Nat) :=
  (List.finRange n).filter (fun i => decide (lo ≤ i.val ∧ π i = i))

private theorem mem_fixed (π : Fin n → Fin n) (lo : Nat) (i : Fin n) :
    i ∈ fixedFrom π lo ↔ lo ≤ i.val ∧ π i = i := by
  simp [fixedFrom, List.mem_finRange]

/-- All the moved indices lie in [lo,n), disjoint from the fixed ones. -/
private theorem support_length (π : Fin n → Fin n) (lo : Nat)
    (support : ∀ i, π i ≠ i → lo ≤ i.val) :
    (moved π).length + (fixedFrom π lo).length ≤ n-lo := by
  let xs := moved π ++ fixedFrom π lo
  have nd : xs.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨filter_nodup (fun i => decide (π i ≠ i)) _ (fin_nodup n),
      filter_nodup (fun i => decide (lo ≤ i.val ∧ π i = i)) _ (fin_nodup n), ?_⟩
    intro a ha b hb eq
    subst b
    exact ((mem_moved π a).mp ha) ((mem_fixed π lo a).mp hb).2
  have sub : xs.map Fin.val ⊆ (List.range (n-lo)).map (fun z => lo+z) := by
    intro y hy
    obtain ⟨i, hi, eq⟩ := List.mem_map.mp hy
    have ge : lo ≤ i.val := by
      rcases List.mem_append.mp hi with h | h
      · exact support i ((mem_moved π i).mp h)
      · exact ((mem_fixed π lo i).mp h).1
    have lt := i.isLt
    exact List.mem_map.mpr ⟨i.val-lo, List.mem_range.mpr (by omega), by omega⟩
  have bound := (values_nodup xs nd).length_le_of_subset sub
  simpa only [xs, List.length_map, List.length_append, List.length_range] using bound

theorem support_count (π : Fin n → Fin n) (lo : Nat)
    (support : ∀ i, π i ≠ i → lo ≤ i.val) : (moved π).length ≤ n-lo := by
  have := support_length π lo support
  omega

theorem diagonal_swap {π : Fin n → Fin n} (opt : Gain.optimum π)
    (hn : 6 ≤ n) (hinv : ∀ i, π (π i) = i) (u : Fin n) (hu : π u ≠ u)
    (support : ∀ i, π i ≠ i → u.val ≤ i.val ∧ i.val ≤ n-1-u.val) :
    diag phi (n-1-u.val) (moved π).length ≤ (moved π).length-2 := by
  let B := n-1-u.val
  let vs := partners π u
  have hv : ∀ v ∈ vs, π v ≠ v ∧ π u ≠ v := by
    intro v h
    have e := (mem_partners π u v).mp h
    exact ⟨e.1,e.2.1⟩
  have len : vs.length ≤ (moved π).length-2 := by
    have a : vs.length + 2 ≤ (moved π).length := partner_bound π u hinv hu
    omega
  have us := support u hu
  have ul := u.isLt
  refine diagonal_necessary hn opt u hinv hu B (moved π).length vs hv len ?_
  intro q hq
  unfold diagTerm
  by_cases big : B < 2*q
  · rw [if_pos big]
    have qbig : 1 < q := by unfold B at big; omega
    obtain ⟨old, size, seen⟩ := support_labels hinv (lo:=u.val) (B:=B) rfl support qbig big
    let excluded := u.val :: (fixedFrom π u.val).map Fin.val
    have cover : ∀ y, u.val ≤ y → y < n →
        y ∈ excluded ∨ y = (π u).val ∨ ∃ v ∈ vs, y = (π v).val := by
      intro y hy lt
      let t : Fin n := ⟨y,lt⟩
      by_cases f : π t = t
      · have mem : t ∈ fixedFrom π u.val := (mem_fixed π _ t).mpr ⟨hy,f⟩
        exact Or.inl (List.mem_cons.mpr (Or.inr (List.mem_map.mpr ⟨t,mem,rfl⟩)))
      by_cases e : u = t
      · have ey : y = u.val := congrArg Fin.val e.symm
        exact Or.inl (List.mem_cons.mpr (Or.inl ey))
      by_cases m : u = π t
      · have h := (congrArg π m).trans (hinv t)
        exact Or.inr (Or.inl (congrArg Fin.val h.symm))
      have diff : π (π t) ≠ π t := by rw [hinv t]; exact Ne.symm f
      have sep : π u ≠ π t := fun h => e (opt.1 u t h)
      exact Or.inr (Or.inr ⟨π t, (mem_partners π _ _).mpr ⟨diff,sep,m⟩,
        congrArg Fin.val (hinv t).symm⟩)
    have lt : u.val + q < n := by unfold B at hq; omega
    let w : Fin n := ⟨u.val+q,lt⟩
    have hs : u.val ≤ (π w).val := by
      by_cases h : π w = w
      · rw [h]
        exact Nat.le_add_right _ _
      · exact (support (π w) (by rw [hinv w]; exact Ne.symm h)).1
    have h := Rows.row_count π u w u.val q qbig rfl (Nat.le_of_lt lt)
      hs vs excluded old cover seen
    have sums := support_length π u.val (fun i hi => (support i hi).1)
    have ex : excluded.length = (fixedFrom π u.val).length + 1 := by
      simp [excluded]
    unfold cost
    have small : phi q ≤ q := by
      unfold phi
      have haux (b : Nat) : total (fun a => if Nat.gcd a q = 1 then 1 else 0) b ≤ b := by
        induction b with
        | zero => exact Nat.le_refl _
        | succ b ih =>
          rw [total_succ _ b]
          split <;> omega
      exact haux q
    have be : B = n-1-u.val := rfl
    omega
  · rw [if_neg big]
    exact Nat.zero_le _

end RookSwap.Local

/- RookFinite.lean -/
/-!
The numerical checks for inequalities (1) and (2). The four closed Bool
computations are discharged by native_decide and rely on the Lean compiler
and runtime. The functions reduce the finite inequalities to arithmetic
over positive-integer counts. They do not prove the geometric premises.
-/

namespace RookBounds

/-- A cache used only for the finite computations. -/
def table : Array Nat := ((List.range 4001).map phi).toArray

def lookup (t : Array Nat) (q : Nat) :=
  if h : q < t.size then t[q] else phi q

theorem lookup_table : lookup table = phi := by
  funext q
  unfold lookup
  split
  · simp [table]
  · rfl

def halfTests (φ : Nat → Nat) : Bool :=
  (List.range 4001).all fun n =>
    decide (54 ≤ n → 3*(n-1) < half φ n)

/-- The tested threshold for hypothetical even r is cut (B+1) + 2. -/
def middleTests (φ : Nat → Nat) : Bool :=
  (List.range 799).all fun B =>
    let t := cut (B+1) + 2
    decide (B+1 < t ∨ t-2 < diag φ B t)

/-- The strict lower bound on r for n ≥ 800 allows a universal threshold. -/
def highThreshold (B : Nat) := max 134 ((B+1)/6 + 1)

def highTests (φ : Nat → Nat) : Bool :=
  (List.range 4000).all fun B =>
    let t := highThreshold B
    decide (B+1 < t ∨ t-2 < diag φ B t)

def cutTests : Bool :=
  (List.range 800).all fun n =>
    decide (150 ≤ n → cut n < n ∧ cut n % 2 = 0) &&
    (List.range n).all (fun B => decide (cut (B+1) ≤ cut n))

theorem checkedHalf : halfTests phi = true := by
  rw [← lookup_table]
  native_decide

theorem checkedMiddle : middleTests phi = true := by
  rw [← lookup_table]
  native_decide

theorem checkedHigh : highTests phi = true := by
  rw [← lookup_table]
  native_decide

theorem checkedCuts : cutTests = true := by native_decide

theorem half_finite {n : Nat} (hn : 54 ≤ n) (hi : n ≤ 4000) :
    3*(n-1) < half phi n := by
  have h := checkedHalf
  unfold halfTests at h
  have t := List.all_eq_true.mp h n (List.mem_range.mpr (by omega))
  exact (of_decide_eq_true t) hn

theorem halfImpossible {n : Nat} (short : ShortIntervals phi)
    (hn : 54 ≤ n) (hswap : half phi n ≤ 3*(n-1)) : False := by
  by_cases h : n ≤ 4000
  · exact (Nat.not_lt.mpr hswap) (half_finite hn h)
  · exact (Nat.not_lt.mpr hswap) (half_large short (by omega))

theorem middle_bound {n B r : Nat} (hn : 150 ≤ n) (hu : n < 800) (hB : B < n)
    (he : r % 2 = 0) (hc : r ≤ B+1) (hswap : diag phi B r ≤ r-2) :
    r ≤ cut n ∧ cut n < n := by
  have h := checkedMiddle
  unfold middleTests at h
  have step := List.all_eq_true.mp h B (List.mem_range.mpr (by omega))
  have hsmall := diag_threshold (t:=cut (B+1)+2) hc hswap (by omega)
      (of_decide_eq_true step)
  have c := checkedCuts
  unfold cutTests at c
  have htest := List.all_eq_true.mp c n (List.mem_range.mpr hu)
  obtain ⟨hl, hm⟩ := Bool.and_eq_true_iff.mp htest
  have hle : cut n < n ∧ cut n % 2 = 0 := (of_decide_eq_true hl) hn
  have hmono : cut (B+1) ≤ cut n :=
    of_decide_eq_true (List.all_eq_true.mp hm B (List.mem_range.mpr hB))
  omega

theorem diag_high_finite {B r : Nat} (hB : B < 4000)
    (hc : r ≤ B+1) (hswap : diag phi B r ≤ r-2) :
    r < 134 ∨ 6*r ≤ B+1 := by
  have h := checkedHigh
  unfold highTests at h
  have step := List.all_eq_true.mp h B (List.mem_range.mpr hB)
  have ht : 2 ≤ highThreshold B := by unfold highThreshold; omega
  have hsmall := diag_threshold hc hswap ht (of_decide_eq_true step)
  unfold highThreshold at hsmall
  omega

theorem diagImpossible' {n B r S : Nat} (short : ShortIntervals phi)
    (hn : 150 ≤ n) (hB : B < n) (hr : 2 ≤ r)
    (he : r % 2 = 0) (hc : r ≤ B+1)
    (hswap : diag phi B r ≤ r-2)
    (hscore : S ≤ scoreLimit n r)
    (hmed : n < 800 → scoreLimit n (cut n) < S)
    (hlow : 800 ≤ n → n*n+12 < 12*S) : False := by
  by_cases hu : n < 800
  · obtain ⟨hrc, hcn⟩ := middle_bound hn hu hB he hc hswap
    exact (Nat.not_lt.mpr (Nat.le_trans hscore (scoreLimit_mono hrc hcn))) (hmed hu)
  · have hlo : 800 ≤ n := by omega
    have hmany := many_moved hscore (hlow hlo)
    by_cases hb : B < 4000
    · have := diag_high_finite hb hc hswap
      omega
    · have := diag_large short (by omega) hr hswap
      omega

end RookBounds

/- RookIntervals.lean -/
/-!
# Elementary substitute for a prime interval theorem

For m ≥ 125⋅3872, divide by 125⋅53^k to get x in [3872,205216).
A certified table gives a prime p between x and (129/128)x, open on the
left. The integer q = p⋅53^k satisfies the interval condition and has
totient at least 49q/50. There is no need to assume a prime gap theorem.
-/

namespace RookIntervals
open RookBounds

/-- No divisor in [2,500]. -/
def trial (p : Nat) : Bool :=
  (List.range 501).all fun d => decide (2 ≤ d → ¬ d ∣ p)

theorem trial_sound {p : Nat} (small : p ≤ 250000) (passed : trial p = true)
    (a : Nat) (ha : 0 < a) (hap : a < p) : Nat.gcd a p = 1 := by
  have noFactor (d : Nat) (hd : 2 ≤ d) (hm : d ≤ 500) : ¬ d ∣ p := by
    have hit := List.all_eq_true.mp passed d (List.mem_range.mpr (by omega))
    exact (of_decide_eq_true hit) hd
  let g := Nat.gcd a p
  have gp : 0 < g := Nat.gcd_pos_of_pos_left p ha
  have ga : g ≤ a := Nat.gcd_le_left p ha
  have gd : g ∣ p := Nat.gcd_dvd_right a p
  change g = 1
  by_cases h : g = 1
  · exact h
  have hg : 500 < g := by
    by_cases hsmall : g ≤ 500
    · exact False.elim (noFactor g (by omega) hsmall gd)
    · omega
  obtain ⟨k, he⟩ := gd
  have hk : 2 ≤ k := by
    by_cases hk0 : k = 0
    · rw [hk0, Nat.mul_zero] at he
      omega
    by_cases hk1 : k = 1
    · rw [hk1, Nat.mul_one] at he
      omega
    omega
  have hk' : k ≤ 500 := by
    have hprod := Nat.mul_le_mul_right k (show 501 ≤ g by omega)
    omega
  exact False.elim (noFactor k hk hk' ⟨g, he.trans (Nat.mul_comm _ _)⟩)

/-- Each p certifies the complete half-open block [x,p) in one step. -/
def chain : Nat → List Nat → Bool
  | x, [] => decide (205216 ≤ x)
  | x, p :: ps =>
      decide (x < p ∧ 128*p ≤ 129*x ∧ p ≤ 250000) &&
      (trial p && chain p ps)

theorem chain_sound (ps : List Nat) (x y : Nat) (hy : x ≤ y)
    (hy' : y < 205216) (ok : chain x ps = true) :
    ∃ p, y < p ∧ 128*p ≤ 129*y ∧
      ∀ a : Nat, 0 < a → a < p → Nat.gcd a p = 1 := by
  induction ps generalizing x with
  | nil =>
    have hx : 205216 ≤ x := of_decide_eq_true ok
    omega
  | cons p ps ih =>
    rw [chain] at ok
    obtain ⟨hb, hr⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨htrial, hnext⟩ := Bool.and_eq_true_iff.mp hr
    have bounds : x < p ∧ 128*p ≤ 129*x ∧ p ≤ 250000 := of_decide_eq_true hb
    by_cases h : p ≤ y
    · exact ih p h hnext
    · exact ⟨p, by omega, by omega, trial_sound bounds.2.2 htrial⟩

def primes : List Nat :=
  ("3889,3919,3947,3967,3989,4019,4049,4079,4099,4129,4159,4177,4201,4231,4261,4289,4297,4327,4357,4391,4423,4457,4483,4517,4549,4583,4603,4637,4673,4703,4733,4759,4793,4817,4831,4861,4889,4919,4957,4993,5023,5059,5087,5119,5153,5189,5227,5261,5297,5333,5351,5387,5419,5449,5483,5521,5563,5591,5623,5659,5701,5743,5783,5827,5869,5903,5939,5981,6011,6053,6091,6133,6173,6221,6269,6317,6361,6397,6427,6473,6521,6571,6619,6661,6709,6761,6803,6841,6883,6917,6971,7019,7069,7121,7159,7213,7253,7309,7351,7393,7433,7489,7547,7603,7649,7703,7759,7817,7877,7937,7993,8053,8111,8171,8233,8297,8353,8389,8447,8501,8563,8629,8693,8753,8821,8887,8951,9013,9067,9137,9203,9257,9323,9391,9463,9533,9601,9661,9733,9803,9871,9941,10009,10079,10151,10223,10301,10369,10433,10513,10589,10667,10739,10799,10883,10957,11027,11113,11197,11279,11353,11437,11519,11597,11681,11743,11833,11923,12011,12101,12163,12253,12347,12437,12527,12619,12713,12809,12907,13007,13103,13187,13267,13367,13469,13567,13669,13763,13859,13967,14071,14177,14281,14389,14489,14593,14699,14813,14923,15031,15139,15241,15359,15473,15583,15683,15803,15923,16033,16141,16267,16381,16493,16619,16747,16871,16993,17123,17239,17359,17491,17627,17761,17891,18013,18149,18289,18427,18553,18691,18803,18947,19087,19231,19381,19531,19681,19819,19973,20129,20269,20411,20563,20719,20879,21031,21193,21347,21503,21661,21821,21991,22159,22307,22481,22651,22817,22993,23167,23339,23509,23689,23873,24049,24229,24413,24593,24781,24971,25163,25357,25541,25733,25933,26119,26321,26513,26717,26921,27127,27337,27541,27751,27967,28183,28403,28621,28843,29063,29287,29501,29723,29947,30169,30403,30637,30871,31091,31333,31573,31817,32063,32309,32561,32803,33053,33311,33569,33829,34061,34327,34591,34849,35117,35381,35617,35879,36151,36433,36713,36997,37277,37567,37853,38119,38393,38677,38977,39251,39551,39857,40163,40471,40787,41081,41399,41719,42043,42359,42689,43019,43331,43669,43997,44293,44633,44971,45319,45673,46027,46381,46727,47087,47441,47809,48179,48541,48907,49279,49663,50047,50423,50789,51169,51563,51949,52321,52727,53129,53527,53939,54347,54767,55171,55589,56009,56443,56873,57301,57737,58171,58613,59069,59513,59971,60427,60899,61363,61837,62311,62791,63281,63773,64271,64763,65267,65761,66271,66763,67273,67789,68311,68821,69341,69877,70393,70937,71483,72031,72577,73141,73709,74279,74857,75437,76003,76579,77171,77773,78367,78979,79589,80209,80833,81463,82073,82699,83341,83987,84631,85259,85909,86579,87253,87931,88609,89293,89989,90679,91387,92083,92801,93523,94253,94961,95701,96443,97187,97943,98689,99439,100213,100987,101771,102563,103357,104161,104971,105769,106591,107377,108211,109049,109897,110753,111611,112481,113359,114229,115117,116009,116911,117811,118717,119633,120563,121501,122449,123401,124363,125329,126307,127291,128273,129263,130267,131267,132287,133319,134359,135403,136453,137519,138587,139663,140741,141833,142939,144037,145139,146249,147391,148537,149689,150847,152017,153191,154387,155593,156799,158017,159233,160453,161683,162937,164209,165479,166741,168043,169343,170647,171947,173273,174617,175979,177347,178697,180077,181459,182867,184291,185723,187171,188633,190097,191579,193073,194581,196087,197609,199151,200699,202243,203821,205399".splitOn ",").filterMap String.toNat?

theorem covered : chain 3872 primes = true := by native_decide

/-- Remove a power of 53 without rounding away either endpoint. -/
theorem reduce_scale (m : Nat) (hm : 125*3872 ≤ m) :
    ∃ k : Nat, (125*3872) * 53^k ≤ m ∧ m < (125*205216) * 53^k := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases h : m < 125*205216
    · exact ⟨0, by simpa using hm, by simpa using h⟩
    obtain ⟨k, hl, hu⟩ := ih (m/53) (by omega) (by omega)
    refine ⟨k+1, ?_, ?_⟩
    · rw [Nat.pow_succ, ← Nat.mul_assoc]
      omega
    · rw [Nat.pow_succ, ← Nat.mul_assoc]
      omega

theorem short_intervals : ShortIntervals phi := by
  intro m hm
  obtain ⟨k, hl, hu⟩ := reduce_scale m hm
  let d := 125 * 53^k
  have hd : 0 < d := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  have lower : 3872 ≤ m/d := by
    apply (Nat.le_div_iff_mul_le hd).mpr
    unfold d
    rw [Nat.mul_left_comm 3872 125, ← Nat.mul_assoc]
    exact hl
  have upper : m/d < 205216 := by
    apply (Nat.div_lt_iff_lt_mul hd).mpr
    unfold d
    rw [Nat.mul_left_comm 205216 125, ← Nat.mul_assoc]
    exact hu
  obtain ⟨p, hlt, hgap, hprime⟩ := chain_sound primes 3872 (m/d) lower upper covered
  have hq := (Nat.div_lt_iff_lt_mul hd).mp hlt
  have hprod := Nat.mul_le_mul_right d hgap
  have eq : p*d = 125 * (p * 53^k) := Nat.mul_left_comm p 125 _
  rw [Nat.mul_assoc 128 p d, Nat.mul_assoc 129 (m/d) d, eq] at hprod
  rw [eq] at hq
  have quotient := Nat.div_mul_le_self m d
  exact ⟨p * 53^k, hq, by omega, scaled_phi (by omega) hprime k⟩

#print axioms short_intervals

end RookIntervals

/- RookEven.lean -/
/-! The moved points of an involution occur in pairs. -/
namespace RookEven

variable {n : Nat}

private def above (π : Fin n → Fin n) (i : Fin n) := decide (i.val < (π i).val)
private def below (π : Fin n → Fin n) (i : Fin n) := decide ((π i).val < i.val)

private theorem split_moved (π : Fin n → Fin n) (xs : List (Fin n)) :
    (xs.filter (fun i => decide (π i ≠ i))).length =
    (xs.filter (above π)).length + (xs.filter (below π)).length := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    by_cases h : π i = i
    · simp [above, below, h] at ih ⊢
      exact ih
    · have ne : (π i).val ≠ i.val := fun e => h (Fin.ext e)
      by_cases lt : i.val < (π i).val
      · have gt : ¬ (π i).val < i.val := by omega
        simp [above, below, h, lt, gt] at ih ⊢
        omega
      · have gt : (π i).val < i.val := by omega
        simp [above, below, h, lt, gt] at ih ⊢
        omega

private theorem filter_nodup (f : Fin n → Bool) (xs : List (Fin n)) (h : xs.Nodup) :
    (xs.filter f).Nodup := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    obtain ⟨out, nd⟩ := List.nodup_cons.mp h
    by_cases e : f i = true
    · rw [List.filter_cons, if_pos e, List.nodup_cons]
      exact ⟨fun hi => out (List.mem_filter.mp hi).1, ih nd⟩
    · rw [List.filter_cons, if_neg e]
      exact ih nd

theorem moved_even {π : Fin n → Fin n} (h : ∀ i, π (π i) = i) :
    ((List.finRange n).filter (fun i => decide (π i ≠ i))).length % 2 = 0 := by
  have nd : (List.finRange n).Nodup := by
    apply List.nodup_iff_eq_of_getElem_eq.mpr
    intro i j hi hj e
    simpa using congrArg Fin.val e
  let A := (List.finRange n).filter (above π)
  let B := (List.finRange n).filter (below π)
  have le : A.length ≤ B.length := by
    have sub : A ⊆ B.map π := by
      intro i hi
      have lt : i.val < (π i).val := of_decide_eq_true (List.mem_filter.mp hi).2
      refine List.mem_map.mpr ⟨π i, List.mem_filter.mpr ⟨List.mem_finRange _, ?_⟩, h i⟩
      simp [below, h i, lt]
    simpa using (filter_nodup (above π) _ nd).length_le_of_subset sub
  have ge : B.length ≤ A.length := by
    have sub : B ⊆ A.map π := by
      intro i hi
      have gt : (π i).val < i.val := of_decide_eq_true (List.mem_filter.mp hi).2
      refine List.mem_map.mpr ⟨π i, List.mem_filter.mpr ⟨List.mem_finRange _, ?_⟩, h i⟩
      simp [above, h i, gt]
    simpa using (filter_nodup (below π) _ nd).length_le_of_subset sub
  rw [split_moved]
  change (A.length + B.length) % 2 = 0
  omega

#print axioms moved_even

end RookEven

/- RookScore.lean -/
/-!
Upper bound (3). Every nondiagonal direction consumes four distinct
ordered pairs of columns. The list of possible pairs has at most
r(2n-r-2) entries when r indices are moved by the involution.
-/
namespace RookScore
open RookSwap RookSwap.Gain RookBounds

variable {n : Nat}

private theorem splitAt {α : Type} (a : α) (xs : List α) (h : a ∈ xs) :
    ∃ l r, xs = l ++ a :: r := by
  induction xs with
  | nil => simp at h
  | cons b bs ih =>
    rcases List.mem_cons.mp h with e | h
    · exact ⟨[], bs, by rw [e] <;> rfl⟩
    · obtain ⟨l,r,eq⟩ := ih h
      exact ⟨b :: l,r,by rw [eq] <;> rfl⟩

private theorem cover {α : Type} {xs ys : List α} (nd : xs.Nodup)
    (mem : ∀ p ∈ xs, p ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨fresh, ns⟩ := List.nodup_cons.mp nd
    obtain ⟨l,r,eq⟩ := splitAt x ys (mem x (by simp))
    have sub : ∀ p ∈ xs, p ∈ l ++ r := by
      intro p hp
      have m := mem p (List.mem_cons.mpr (Or.inr hp))
      rw [eq, List.mem_append, List.mem_cons] at m
      apply List.mem_append.mpr
      rcases m with h | h | h
      · exact Or.inl h
      · exact False.elim (fresh (h ▸ hp))
      · exact Or.inr h
    have s := ih ns sub
    rw [eq]
    simp only [List.length_append, List.length_cons] at s ⊢
    omega

private theorem concat {α : Type} {xs ys : List α} (nx : xs.Nodup)
    (ny : ys.Nodup) (sep : ∀ p ∈ xs, p ∉ ys) : (xs ++ ys).Nodup := by
  induction xs with
  | nil => exact ny
  | cons x xs ih =>
    obtain ⟨fresh, nd⟩ := List.nodup_cons.mp nx
    apply List.nodup_cons.mpr
    exact ⟨fun h => (List.mem_append.mp h).elim fresh (sep x (by simp)),
      ih nd (fun p hp => sep p (List.mem_cons.mpr (Or.inr hp)))⟩

private theorem partition {α : Type} (xs : List α) (f : α → Bool) :
    (xs.filter f).length + (xs.filter (fun i => !(f i))).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons i ys ih =>
    cases h : f i <;> simp [h] <;> omega

private def moved (π : Fin n → Fin n) :=
  (List.finRange n).filter fun x => decide (π x ≠ x)

private def slots (π : Fin n → Fin n) (i : Fin n) :=
  if π i = i then moved π
  else (List.finRange n).filter fun j => decide (i ≠ j ∧ π i ≠ j)

private def pool (π : Fin n → Fin n) (xs : List (Fin n)) :=
  xs.flatMap fun i => (slots π i).map fun j => (i,j)

private theorem slots_length (π : Fin n → Fin n) (i : Fin n) (h : π i ≠ i) :
    (slots π i).length ≤ n-2 := by
  let f := fun j => decide (i ≠ j ∧ π i ≠ j)
  have hit : ∀ x ∈ [i,π i], x ∈ (List.finRange n).filter (fun j => !(f j)) := by
    intro x hx
    simp at hx
    rcases hx with rfl | rfl <;> simp [f, List.mem_finRange]
  have s := cover (xs:=[i,π i]) (by simp [Ne.symm h]) hit
  have t := partition (List.finRange n) f
  rw [List.length_finRange] at t
  unfold slots
  rw [if_neg h]
  change ((List.finRange n).filter f).length ≤ n-2
  change 2 ≤ _ at s
  omega

private theorem pool_size (π : Fin n → Fin n) (xs : List (Fin n)) :
    let a := (xs.filter (fun i => decide (π i ≠ i))).length
    (pool π xs).length + a * (moved π).length ≤
      a*(n-2) + xs.length*(moved π).length := by
  induction xs with
  | nil => simp [pool]
  | cons i xs ih =>
    dsimp only at ih ⊢
    have eq : (pool π (i :: xs)).length = (slots π i).length + (pool π xs).length := by
      simp [pool]
    rw [eq, List.length_cons, Nat.add_mul xs.length 1, Nat.one_mul]
    by_cases h : π i = i
    · have e : (slots π i).length = (moved π).length := by simp [slots,h]
      have eqf : ((i :: xs).filter fun x => decide (π x ≠ x)).length =
          (xs.filter fun x => decide (π x ≠ x)).length := by simp [h]
      rw [eqf, e]
      omega
    · have hl := slots_length π i h
      have e : ((i :: xs).filter fun x => decide (π x ≠ x)).length =
          (xs.filter fun x => decide (π x ≠ x)).length + 1 := by simp [h]
      rw [e, Nat.add_mul _ 1 (moved π).length, Nat.add_mul _ 1 (n-2), Nat.one_mul, Nat.one_mul]
      omega

private theorem pool_mem {π : Fin n → Fin n} (hinv : ∀ i, π (π i) = i)
    (i j : Fin n) (ne : i ≠ j) (nd : dir π i j ≠ (1,1)) :
    (i,j) ∈ pool π (List.finRange n) := by
  unfold pool
  apply List.mem_flatMap.mpr
  refine ⟨i,List.mem_finRange i,List.mem_map.mpr ⟨j,?_,rfl⟩⟩
  unfold slots
  by_cases hx : π i = i
  · have hy : π j ≠ j := by
      intro e
      apply nd
      unfold dir
      rw [hx,e]
      exact normalize_diag (gap_pos ne)
    rw [if_pos hx]
    unfold moved
    exact List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true hy⟩
  · have hxy : π i ≠ j := by
      intro e
      apply nd
      rw [← e]
      exact dir_partner π hinv i hx
    rw [if_neg hx]
    exact List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true (And.intro ne hxy)⟩

private theorem orbit {π : Fin n → Fin n} (hinv : ∀ i, π (π i) = i)
    {d : Direction} (hd : present π d) (nd : d ≠ (1,1)) :
    ∃ ps : List (Fin n × Fin n), ps.Nodup ∧ ps.length = 4 ∧
      ∀ p ∈ ps, p ∈ pool π (List.finRange n) ∧ dir π p.1 p.2 = d := by
  obtain ⟨i,j,ne,e⟩ := hd
  have n1 : π i ≠ π j := by
    intro h
    have h' := congrArg π h
    rw [hinv,hinv] at h'
    exact ne h'
  have n2 : π i ≠ j := by
    intro h
    apply nd
    have hi : π i ≠ i := fun eq => ne (eq.symm.trans h)
    rw [← e, ← h]
    exact dir_partner π hinv i hi
  have n3 : π j ≠ i := by
    intro h
    apply n2
    rw [← h,hinv]
  have n4 : ¬(i = π i ∧ j = π j) := by
    rintro ⟨h,g⟩
    apply nd
    rw [← e]
    unfold dir
    rw [← h, ← g]
    exact normalize_diag (gap_pos ne)
  have n5 : ¬(j = π j ∧ i = π i) := fun h => n4 ⟨h.2,h.1⟩
  have f : dir π (π i) (π j) = d := by
    rw [← e]
    unfold dir
    rw [hinv,hinv]
    exact normalize_comm _ _
  have mem (x y : Fin n) (h : x ≠ y) (q : dir π x y = d) :
      (x,y) ∈ pool π (List.finRange n) ∧ dir π x y = d :=
    ⟨pool_mem hinv x y h (fun he => nd (q.symm.trans he)),q⟩
  refine ⟨[(i,j),(j,i),(π i,π j),(π j,π i)],?_,rfl,?_⟩
  · simp only [List.nodup_cons, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
        List.nodup_nil]
    simp [ne,n1,n2.symm,n3.symm,n4,n5]
  · intro p hp
    simp at hp
    rcases hp with eq | eq | eq | eq <;> rw [eq]
    · exact mem i j ne e
    · exact mem j i ne.symm ((dir_comm π j i).trans e)
    · exact mem (π i) (π j) n1 f
    · exact mem (π j) (π i) n1.symm ((dir_comm π (π j) (π i)).trans f)

private theorem extract {π : Fin n → Fin n} (hinv : ∀ i, π (π i) = i)
    (ds : List Direction) (nd : ds.Nodup) (hs : ∀ d ∈ ds, present π d) :
    ∃ ps : List (Fin n × Fin n), ps.Nodup ∧
      4*ds.length ≤ ps.length + (if (1,1) ∈ ds then 4 else 0) ∧
      ∀ p ∈ ps, p ∈ pool π (List.finRange n) ∧ dir π p.1 p.2 ∈ ds := by
  induction ds with
  | nil => exact ⟨[], by simp, by simp, by simp⟩
  | cons d ds ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    obtain ⟨ps,np,sz,mem⟩ := ih rest (fun x hx => hs x (List.mem_cons.mpr (Or.inr hx)))
    by_cases hd : d = (1,1)
    · subst d
      refine ⟨ps,np,?_,fun p hp => ⟨(mem p hp).1,List.mem_cons.mpr (Or.inr (mem p hp).2)⟩⟩
      rw [if_neg fresh] at sz
      rw [if_pos (by simp), List.length_cons]
      omega
    · obtain ⟨qs,nq,ql,qm⟩ := orbit hinv (hs d (by simp)) hd
      have sep : ∀ p ∈ qs, p ∉ ps := by
        intro p hp h
        have hh := (mem p h).2
        rw [(qm p hp).2] at hh
        exact fresh hh
      refine ⟨qs ++ ps,concat nq np sep,?_,?_⟩
      · rw [List.length_cons, List.length_append, ql]
        simp only [List.mem_cons, Ne.symm hd, false_or]
        omega
      · intro p hp
        rcases List.mem_append.mp hp with h | h
        · exact ⟨(qm p h).1,List.mem_cons.mpr (Or.inl (qm p h).2)⟩
        · exact ⟨(mem p h).1,List.mem_cons.mpr (Or.inr (mem p h).2)⟩

theorem score_bound {π : Fin n → Fin n} (hn : 2 ≤ n) (hinv : ∀ i, π (π i) = i) :
    score π ≤ scoreLimit n ((List.finRange n).filter (fun i => decide (π i ≠ i))).length := by
  obtain ⟨ps,nd,sz,mem⟩ := extract hinv (directions π) (nodup_distinct (raw π))
    (fun d hd => (mem_directions π d).mp hd)
  have h := cover nd (fun p hp => (mem p hp).1)
  let r := (moved π).length
  have b := pool_size π (List.finRange n)
  change (pool π (List.finRange n)).length + r*r ≤ r*(n-2) + (List.finRange n).length*r at b
  rw [List.length_finRange, Nat.mul_comm n r, Nat.mul_sub, Nat.mul_comm r 2] at b
  have eq : r*(2*n-r-2) = 2*(r*n) - r*r - 2*r := by
    rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_left_comm r 2, Nat.mul_comm r 2]
  change (directions π).length ≤ 1+r*(2*n-r-2)/4
  rw [eq]
  have low : 2*r ≤ r*n := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left r hn
  split at sz <;> omega

end RookScore

/- RookScoreCaps.lean -/
/-!
For each denominator q the primitive directions have first coordinates
coprime to q. Take the smaller of this totient bound and the explicit
symmetry bound, then concatenate the lists and apply a counting argument.
-/

namespace RookSwap.ScoreCaps
open RookBounds

variable {n : Nat} {π : Fin n → Fin n}

private theorem sorted_valid {x y : Nat} (hx : 0 < x) (le : x ≤ y) (hy : y < n) :
    0 < (normalize x y).1 ∧ (normalize x y).1 ≤ (normalize x y).2 ∧
    (normalize x y).2 < n ∧ Nat.gcd (normalize x y).1 (normalize x y).2 = 1 := by
  unfold normalize
  rw [Nat.min_eq_left le, Nat.max_eq_right le]
  exact ⟨Nat.div_gcd_pos_of_pos_left _ hx,
         Nat.div_le_div_right le,
         Nat.lt_of_le_of_lt (Nat.div_le_self y _) hy,
         (Nat.gcd_div (Nat.gcd_dvd_left x y) (Nat.gcd_dvd_right x y)).trans
           (Nat.div_self (Nat.gcd_pos_of_pos_left y hx))⟩

theorem valid {a q : Nat} (legal : isPerm π) (hd : present π (a,q)) :
    0 < a ∧ a ≤ q ∧ q < n ∧ Nat.gcd a q = 1 := by
  obtain ⟨i,j,ne,e⟩ := hd
  have dx := gap_pos ne
  have dy := gap_pos (show π i ≠ π j from fun he => ne (legal i j he))
  have xlt : gap i.val j.val < n := by unfold gap; omega
  have ylt : gap (π i).val (π j).val < n := by unfold gap; omega
  change 0 < (a,q).1 ∧ (a,q).1 ≤ (a,q).2 ∧ (a,q).2 < n ∧
    Nat.gcd (a,q).1 (a,q).2 = 1
  rw [← e]
  unfold dir
  by_cases h : gap i.val j.val ≤ gap (π i).val (π j).val
  · exact sorted_valid dx h ylt
  · rw [normalize_comm]
    exact sorted_valid dy (by omega) xlt

private theorem residues (q m : Nat) :
    ∃ xs : List Nat, xs.length ≤ total (fun a => if Nat.gcd a q = 1 then 1 else 0) m ∧
      xs.length ≤ m ∧ ∀ a, a < m → Nat.gcd a q = 1 → a ∈ xs := by
  induction m with
  | zero => exact ⟨[], Nat.le_refl _, Nat.le_refl _, fun _ h => False.elim (by omega)⟩
  | succ m ih =>
    obtain ⟨xs, len, le, ok⟩ := ih
    rw [total_succ _ m]
    by_cases h : Nat.gcd m q = 1
    · rw [if_pos h]
      refine ⟨m :: xs, by rw [List.length_cons]; omega, by rw [List.length_cons]; omega, ?_⟩
      intro a ha hg
      by_cases e : a = m
      · exact List.mem_cons.mpr (Or.inl e)
      · exact List.mem_cons.mpr (Or.inr (ok a (by omega) hg))
    · rw [if_neg h]
      refine ⟨xs, by omega, by omega, ?_⟩
      intro a ha hg
      have ne : a ≠ m := fun e => h (e ▸ hg)
      exact ok a (by omega) hg

theorem phi_labels (legal : isPerm π) (q : Nat) :
    ∃ ds : List Nat, ds.length ≤ phi q ∧ ds.length ≤ q ∧
      ∀ a, present π (a,q) → a ∈ ds := by
  by_cases h : q = 1
  · subst q
    refine ⟨[1], by decide, by decide, ?_⟩
    intro a ha
    obtain ⟨pos, le, _⟩ := valid legal ha
    exact List.mem_singleton.mpr (by omega)
  obtain ⟨xs, len, le, ok⟩ := residues q q
  refine ⟨xs, len, le, ?_⟩
  intro a ha
  obtain ⟨_, bound, _, hg⟩ := valid legal ha
  have ne : a ≠ q := by
    intro e
    rw [e, Nat.gcd_self] at hg
    exact h hg
  exact ok a (by omega) hg

private theorem combined_labels (legal : isPerm π) (bound : Nat → Nat)
    (small : ∀ q, 2*q < n → q ≤ bound q)
    (large : ∀ q, n ≤ 2*q → ∃ ds : List Nat, ds.length ≤ bound q ∧
        ∀ a, present π (a,q) → a ∈ ds) (q : Nat) :
    ∃ ds : List Nat, ds.length ≤ min (phi q) (bound q) ∧
      ∀ a, present π (a,q) → a ∈ ds := by
  obtain ⟨xs, hp, hq, ok⟩ := phi_labels legal q
  by_cases hg : n ≤ 2*q
  · obtain ⟨ys, hb, ok'⟩ := large q hg
    by_cases h : phi q ≤ bound q
    · exact ⟨xs, by omega, ok⟩
    · exact ⟨ys, by omega, ok'⟩
  · have := small q (by omega)
    exact ⟨xs, by omega, ok⟩

private theorem concat (cap : Nat → Nat)
    (row : ∀ q, ∃ ds : List Nat, ds.length ≤ cap q ∧ ∀ a, present π (a,q) → a ∈ ds)
    (m : Nat) :
    ∃ zs : List (Nat × Nat), zs.length ≤ total cap m ∧
      ∀ a q, q < m → present π (a,q) → (a,q) ∈ zs := by
  induction m with
  | zero => exact ⟨[], Nat.le_refl _, fun _ _ h => False.elim (by omega)⟩
  | succ m ih =>
    obtain ⟨zs, hz, cover⟩ := ih
    obtain ⟨xs, hx, ok⟩ := row m
    refine ⟨zs ++ xs.map (fun a => (a,m)), ?_, ?_⟩
    · rw [List.length_append, List.length_map, total_succ cap m]
      omega
    · intro a q hq present'
      apply List.mem_append.mpr
      by_cases h : q = m
      · subst q
        exact Or.inr (List.mem_map.mpr ⟨a, ok a present', rfl⟩)
      · exact Or.inl (cover a q (by omega) present')

private theorem score_bound (legal : isPerm π) (bound : Nat → Nat)
    (small : ∀ q, 2*q < n → q ≤ bound q)
    (large : ∀ q, n ≤ 2*q → ∃ ds : List Nat, ds.length ≤ bound q ∧
        ∀ a, present π (a,q) → a ∈ ds) :
    Gain.score π ≤ total (fun q => min (phi q) (bound q)) n := by
  obtain ⟨zs, hz, cover⟩ := concat (π := π) (fun q => min (phi q) (bound q))
    (combined_labels legal bound small large) n
  have sub : Gain.directions π ⊆ zs := by
    rintro ⟨a,q⟩ hd
    have hm := (Gain.mem_directions π (a,q)).mp hd
    exact cover a q (valid legal hm).2.2.1 hm
  exact Nat.le_trans ((Gain.nodup_distinct (Gain.raw π)).length_le_of_subset sub) hz

theorem half_bound (legal : isPerm π) (symm : ∀ i, π (turn i) = turn (π i)) :
    Gain.score π ≤ halfCap phi n := by
  apply score_bound legal (fun q => n-q+(n-q)%2)
  · intro q h
    omega
  · intro q h
    exact Caps.half_labels legal symm h

theorem diag_bound (hinv : ∀ i, π (π i) = i) :
    Gain.score π ≤ diagCap phi n := by
  have legal : isPerm π := by
    intro i j he
    have hh := congrArg π he
    rw [hinv i, hinv j] at hh
    exact hh
  apply score_bound legal (fun q => n-q)
  · intro q h
    omega
  · intro q h
    exact Caps.diag_labels hinv h

#print axioms half_bound
#print axioms diag_bound

end RookSwap.ScoreCaps

/- RookWitnesses.lean -/
/-!
# Witness lower bounds for orders 9 through 799

The records contain only placements. Lean checks permutation validity and
computes all direction sets with RookSmall.score. The resulting lower bound
for any optimum follows from a proof that extending a board by new diagonal
rooks never destroys a direction. The certificate uses native_decide.
-/

namespace RookWitnesses

open RookSmall RookBounds

private theorem get_left (p z : List Nat) (i : Nat) (hi : i < p.length) :
    (p ++ z)[i]! = p[i]! := by
  have hi' : i < (p ++ z).length := by rw [List.length_append]; omega
  rw [getElem!_pos (p ++ z) i hi', getElem!_pos p i hi, List.getElem_append_left hi]

theorem score_append (p z : List Nat) : score p ≤ score (p ++ z) := by
  let rows := fun (a : List Nat) (i : Nat) =>
    (List.range i).map fun j =>
      direction (i-j) ((a[i]! - a[j]!) + (a[j]! - a[i]!))
  have keep : (List.range p.length).flatMap (rows (p ++ z)) =
      (List.range p.length).flatMap (rows p) := by
    rw [List.flatMap_def, List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro i hi
    have hi' := List.mem_range.mp hi
    unfold rows
    apply List.map_congr_left
    intro j hj
    have hj' := Nat.lt_trans (List.mem_range.mp hj) hi'
    rw [get_left p z i hi', get_left p z j hj']
  change (Std.HashSet.ofList ((List.range p.length).flatMap (rows p))).size ≤
    (Std.HashSet.ofList ((List.range (p ++ z).length).flatMap (rows (p ++ z)))).size
  rw [List.length_append, List.range_add, List.flatMap_append, keep,
      Std.HashSet.ofList_eq_insertMany_empty, Std.HashSet.ofList_eq_insertMany_empty,
      Std.HashSet.insertMany_append]
  exact Std.HashSet.size_le_size_insertMany_list

/-- A witness on a smaller square is enough. -/
theorem witness_le_optimum {n : Nat} {p w : List Nat} (hp : Optimal n p)
    (hw : Board w.length w) (hle : w.length ≤ n) : score w ≤ score p := by
  let z := (List.range (n - w.length)).map (fun x => w.length + x)
  have valid : Board n (w ++ z) := by
    unfold Board
    rw [← Nat.add_sub_of_le hle, List.range_add]
    exact List.Perm.append_right z hw
  exact Nat.le_trans (score_append w z) (hp.2 _ valid)

/-- Zero-based rows, one entry for each successive column. -/
def samples : List (List Nat) :=
  let data : List String := [
    "0,1,4,7,2,8,5,6,3",
    "0,2,6,1,9,8,3,4,7,5",
    "0,9,2,10,7,5,6,8,3,4,1",
    "0,3,2,11,4,10,5,8,9,7,1,6",
    "0,5,2,11,4,12,8,10,9,7,3,6,1",
    "0,1,4,10,6,8,13,12,11,7,9,3,5,2",
    "0,1,4,5,11,14,13,9,7,8,6,10,2,12,3",
    "2,5,0,12,15,14,4,13,3,10,11,8,9,1,7,6",
    "0,5,6,9,2,3,8,15,10,16,1,13,4,12,11,14,7",
    "0,3,2,9,4,7,17,6,13,8,1,16,11,15,12,14,5,10",
    "16,15,18,0,14,5,12,4,6,3,8,2,13,9,7,17,1,10,11",
    "6,4,16,8,18,19,15,12,14,0,5,13,3,10,9,2,1,17,7,11",
    "1,15,3,20,5,18,11,7,2,16,17,13,0,10,6,14,8,19,12,9,4",
    "13,4,11,5,21,8,0,14,19,9,18,1,12,16,15,20,17,7,6,2,10,3",
    "4,13,20,1,12,6,18,5,14,15,16,10,21,19,22,8,7,0,9,11,3,2,17",
    "12,23,18,4,14,0,22,11,6,21,3,5,8,16,9,10,1,2,19,7,13,17,15,20",
    "10,6,16,2,12,8,13,9,24,4,1,11,14,19,22,17,3,7,18,5,20,0,23,21,15",
    "24,21,9,25,18,13,20,17,3,19,11,12,0,10,1,2,4,23,7,22,15,14,5,8,6,16",
    "14,0,26,4,20,23,16,2,24,17,22,21,6,10,1,18,3,8,12,25,13,9,19,15,5,11,7",
    "22,23,10,19,20,25,8,14,21,18,11,4,6,13,0,17,1,15,7,27,9,12,3,2,26,16,5,24",
    "18,12,26,22,3,6,21,8,1,25,16,4,24,0,10,19,13,27,28,2,20,5,14,9,11,23,15,17,7",
    "8,15,28,6,2,29,1,21,4,13,12,9,11,27,3,14,7,24,0,25,10,16,5,26,19,22,23,18,17,20",
    "5,14,3,29,11,9,15,25,6,12,26,19,13,10,22,23,18,8,1,4,21,20,24,2,7,27,28,0,30,17,16",
    "8,11,10,14,24,23,0,17,2,22,20,7,9,30,13,21,4,15,6,5,31,26,27,18,25,29,3,28,1,12,19,16",
    "7,4,3,24,2,22,17,30,1,21,9,32,12,27,29,5,16,13,10,28,0,25,11,18,14,19,26,31,20,23,8,15,6",
    "21,15,13,31,29,28,27,23,19,30,11,6,33,0,8,5,12,9,17,3,18,24,4,1,22,25,32,7,20,10,2,16,26,14",
    "7,15,9,22,27,11,1,33,21,18,30,6,23,10,13,8,19,14,3,29,28,5,20,0,25,4,34,2,26,31,24,17,16,12,32",
    "26,18,28,4,30,33,10,27,17,11,24,14,32,25,34,16,22,20,7,2,3,0,13,35,6,12,19,9,23,8,5,31,29,21,1,15",
    "1,12,11,20,21,17,5,15,7,30,2,16,13,14,23,36,19,35,10,34,25,28,8,9,26,32,0,29,4,31,24,33,6,27,22,3,18",
    "22,34,14,24,12,20,4,26,2,28,0,1,10,5,6,15,21,18,16,13,29,32,37,11,9,30,31,36,8,3,33,17,7,23,27,19,35,25",
    "17,26,37,27,25,24,5,8,11,20,32,6,3,15,13,4,19,9,29,2,31,21,14,0,18,28,34,1,33,23,36,12,22,10,16,35,30,7,38",
    "17,33,9,20,11,21,10,27,19,14,30,35,7,39,1,23,29,15,5,25,34,31,38,18,4,13,3,16,22,2,12,37,26,6,8,0,36,28,32,24",
    "32,6,18,2,38,24,4,0,40,29,12,30,22,21,36,10,1,17,28,16,23,37,9,39,31,8,33,25,34,19,3,35,11,26,13,20,15,14,7,27,5",
    "30,9,31,33,19,3,39,13,27,7,22,28,21,36,29,11,23,38,41,15,25,1,4,32,17,14,37,34,24,40,16,5,35,20,18,12,8,2,0,10,6,26",
    "21,8,27,4,35,16,11,0,15,18,6,19,13,24,39,5,31,12,41,9,42,28,14,2,22,25,30,10,34,32,36,23,33,17,37,7,20,29,38,3,40,1,26",
    "26,6,20,14,42,13,34,0,30,22,18,32,1,28,7,8,38,16,17,41,2,4,3,12,36,29,24,39,31,10,5,37,21,27,40,25,33,43,19,23,11,15,9,35",
    "6,27,32,25,24,29,18,42,8,30,36,41,21,4,2,33,26,35,0,12,16,10,23,37,9,43,15,22,31,39,5,14,3,34,13,38,19,44,1,20,17,40,11,28,7",
    "8,32,12,28,41,34,16,42,10,30,38,3,14,44,22,26,4,17,2,7,31,40,35,20,24,13,43,18,6,5,45,36,9,37,27,21,0,29,39,25,19,23,33,1,11,15",
    "44,18,20,22,24,14,46,3,36,43,31,41,32,12,5,11,45,26,34,29,42,0,40,2,30,8,17,6,9,27,23,4,1,25,38,10,35,28,13,21,37,7,15,16,39,33,19",
    "30,25,38,37,13,41,8,3,23,39,44,35,11,43,10,45,1,31,2,0,34,16,12,21,33,47,26,29,20,42,19,40,27,46,15,36,14,24,4,22,9,32,5,6,7,28,17,18",
    "27,28,33,34,19,20,16,38,3,12,15,22,1,32,5,42,25,23,13,14,9,48,8,35,43,47,30,17,11,44,39,37,24,45,0,46,36,7,6,21,4,29,2,40,10,41,18,31,26",
    "39,21,24,8,43,12,35,38,36,4,46,0,13,17,9,26,29,6,47,32,40,18,23,14,42,16,28,10,44,41,22,27,30,2,49,5,48,45,37,3,34,31,7,11,20,33,19,1,25,15",
    "32,14,38,18,44,4,42,49,47,20,5,24,17,22,50,30,11,41,46,12,9,2,36,16,15,8,29,6,48,13,7,31,26,0,19,3,40,25,35,21,28,10,43,39,1,23,33,45,34,37,27",
    "9,25,23,33,38,17,1,45,35,30,37,31,3,43,15,47,48,36,28,39,27,19,5,41,26,51,21,12,20,29,50,2,46,22,40,24,32,49,13,0,42,18,11,16,7,10,14,6,44,8,34,4",
    "29,39,27,31,33,48,15,21,45,32,9,42,47,3,51,50,11,5,23,35,37,44,49,7,41,36,8,17,18,30,24,52,22,19,38,40,6,26,2,46,4,13,0,25,16,43,10,1,12,34,20,28,14",
    "1,35,29,8,50,53,26,47,11,51,19,37,40,41,23,39,3,49,5,25,17,6,44,31,52,2,43,33,7,36,13,20,27,45,4,0,9,18,15,32,48,28,38,16,34,10,22,21,14,24,30,42,46,12",
    "35,45,13,27,7,47,19,15,17,23,11,12,30,39,26,29,21,31,38,51,52,40,5,41,54,37,33,43,9,0,3,10,48,18,25,22,1,4,50,16,34,53,46,2,44,49,8,32,36,20,42,6,14,24,28",
    "26,11,22,32,52,13,8,14,34,0,50,1,19,31,54,3,46,16,55,33,20,9,4,15,40,21,23,25,42,6,51,28,41,10,39,36,7,48,29,43,44,30,37,18,53,2,35,24,49,12,47,5,27,38,45,17",
    "36,1,48,15,25,11,44,13,14,5,7,21,52,12,29,17,56,3,28,0,33,8,34,47,46,41,50,30,27,51,49,53,39,16,38,22,45,18,9,6,23,4,54,26,32,2,37,55,43,24,19,42,40,10,31,20,35",
    "12,49,31,27,8,37,38,57,42,45,1,7,47,30,40,53,16,51,0,25,17,43,10,9,19,11,6,22,20,50,28,46,21,56,39,55,4,54,23,34,44,52,3,48,5,41,2,14,13,36,15,32,33,18,29,26,35,24",
    "39,38,27,12,33,32,21,29,47,43,45,48,23,25,53,34,4,49,42,28,41,19,57,51,17,7,11,26,15,30,1,58,40,9,22,52,6,5,18,46,24,44,20,56,16,14,0,55,8,31,35,37,36,50,2,3,54,13,10",
    "44,30,40,4,20,34,13,0,28,12,3,53,54,8,19,59,22,42,36,18,37,32,15,14,38,6,25,51,41,49,7,26,57,2,58,55,43,11,48,45,52,10,27,9,50,39,29,47,56,5,17,35,16,24,33,1,31,21,46,23",
    "31,30,19,46,15,50,13,9,18,58,21,54,4,26,51,52,11,45,24,34,55,17,1,56,39,41,57,60,14,48,3,27,16,43,40,7,5,53,22,32,2,35,0,25,36,33,28,47,8,37,20,49,12,59,42,29,6,38,10,44,23",
    "42,19,50,11,16,13,28,29,20,14,40,8,36,17,34,55,30,7,32,31,59,15,38,47,23,18,37,6,5,10,41,35,60,22,61,1,58,3,44,39,43,56,53,2,54,21,9,4,27,24,33,12,25,48,52,26,51,46,49,57,45,0",
    "57,32,7,6,59,34,27,60,55,44,56,0,49,10,17,1,39,52,46,30,37,20,62,12,51,4,53,23,58,48,2,18,22,15,36,14,47,42,8,21,28,3,61,9,50,19,26,13,40,31,33,5,43,29,38,45,24,35,41,11,16,25,54",
    "6,58,23,56,20,32,16,22,36,50,10,48,30,37,2,3,35,5,18,24,8,17,25,46,1,54,0,11,63,26,41,62,49,40,28,15,7,60,4,29,33,21,14,53,43,9,45,44,12,52,39,47,51,55,13,42,34,38,59,27,31,57,61,19",
    "36,16,10,30,45,42,21,24,7,6,4,48,41,13,60,20,27,38,53,22,29,39,63,15,18,32,25,28,34,8,40,11,55,0,12,14,58,19,37,59,52,1,62,9,26,3,5,56,57,2,44,49,54,33,64,31,35,61,51,23,50,17,46,43,47",
    "26,45,0,1,62,25,42,13,28,17,24,4,40,15,58,11,33,19,22,31,64,10,36,7,51,55,30,23,50,56,59,21,32,61,39,3,37,44,49,27,48,5,60,34,43,20,63,9,57,16,6,18,29,38,41,2,35,46,47,8,54,52,53,14,65,12",
    "16,5,48,19,6,1,66,45,44,37,38,15,61,11,22,2,33,51,60,27,24,49,53,13,42,59,52,39,58,3,57,54,47,62,40,29,64,0,17,30,28,32,56,46,18,9,41,55,23,21,31,20,25,36,65,14,26,12,43,4,7,34,35,8,50,10,63",
    "46,5,30,34,14,66,40,7,32,51,0,38,58,29,22,17,8,21,10,4,56,36,2,27,44,31,50,20,16,43,39,9,37,3,6,48,61,1,59,45,15,64,55,11,67,41,49,24,53,18,28,54,12,60,33,52,23,42,57,25,65,13,63,26,35,62,47,19",
    "32,54,2,38,28,42,8,66,6,60,10,45,26,52,12,9,24,44,33,5,0,11,17,3,57,68,4,48,16,14,63,62,22,64,18,43,20,36,23,41,31,13,40,7,53,49,47,50,39,56,15,25,59,21,37,1,67,58,34,27,61,51,19,46,65,35,55,30,29",
    "3,37,10,67,30,47,44,51,40,59,15,22,18,69,4,65,56,41,19,55,32,49,27,35,39,57,16,58,60,31,9,61,7,6,46,63,24,42,8,53,17,66,33,29,1,52,13,38,0,2,14,62,34,20,12,68,45,64,26,36,5,48,21,50,43,54,25,11,23,28",
    "21,18,47,58,13,12,8,7,5,2,29,32,49,52,3,61,17,68,45,38,4,30,9,50,0,55,19,70,53,60,65,42,69,54,36,44,40,62,11,64,66,28,23,59,24,48,26,37,63,57,31,67,56,51,6,39,22,43,20,25,27,1,10,35,14,33,46,15,34,41,16",
    "71,39,34,41,60,17,32,57,51,56,52,29,1,45,33,61,30,25,49,59,66,9,10,43,35,69,48,7,64,67,31,44,23,24,47,2,70,14,13,36,5,20,15,40,54,6,50,0,27,26,19,12,11,16,68,55,63,53,58,42,21,8,4,22,37,18,3,38,46,28,65,62",
    "59,15,41,67,72,5,11,45,29,12,71,69,25,21,70,0,66,2,3,65,58,31,14,49,13,63,26,1,62,35,9,57,10,24,68,33,37,4,39,27,50,34,36,8,51,17,44,47,23,55,52,7,56,48,53,64,42,6,20,16,22,32,54,30,19,28,61,40,60,38,46,18,43",
    "52,4,43,20,65,6,27,40,19,12,69,54,51,30,73,11,33,5,25,22,57,50,63,35,71,0,67,7,72,16,42,13,37,15,29,8,62,1,49,2,44,58,34,31,24,18,32,17,14,55,36,10,46,3,70,53,23,38,56,9,60,59,64,28,68,21,66,61,26,45,48,41,39,47",
    "15,17,35,36,21,40,66,72,49,30,11,57,43,27,19,18,53,70,51,58,37,13,9,52,2,44,41,54,5,16,1,73,33,28,6,47,20,29,39,26,23,68,22,64,50,55,25,46,32,45,61,48,8,63,10,67,56,7,12,69,62,60,4,65,34,74,38,31,0,59,24,71,14,3,42",
    "65,54,45,16,10,72,69,30,75,52,37,68,51,18,57,64,67,44,70,60,15,34,39,42,24,6,55,43,28,5,41,20,63,7,66,46,59,1,48,33,25,31,22,0,61,19,50,14,8,29,49,53,2,74,62,23,40,11,26,3,71,35,73,12,4,32,56,27,36,9,38,13,47,17,58,21",
    "38,39,62,54,66,8,76,42,64,22,24,52,72,0,58,73,20,16,26,6,70,75,3,10,68,36,40,51,34,48,5,49,9,46,44,18,61,65,21,1,29,32,41,4,31,30,74,12,50,14,11,28,56,47,45,69,13,19,7,2,60,53,23,27,43,59,17,71,63,25,37,15,57,55,33,67,35",
    "38,25,18,52,28,75,6,45,0,39,20,9,26,21,58,67,65,73,3,74,7,50,42,19,30,53,24,59,10,31,51,77,13,44,1,37,5,71,8,70,36,66,15,56,11,64,41,72,54,33,43,61,40,68,27,69,14,46,17,48,49,16,2,76,12,62,23,32,35,60,55,29,57,22,47,4,63,34",
    "27,66,73,70,9,77,67,52,65,49,69,46,31,32,36,3,21,57,39,60,0,64,19,35,7,74,13,68,47,53,55,54,25,56,2,41,63,76,37,38,51,45,12,78,18,71,1,5,6,30,61,59,10,23,15,14,28,44,4,17,8,58,42,29,16,43,40,62,48,75,34,33,20,11,26,50,22,72,24",
    "32,34,70,56,13,26,54,62,78,8,22,52,38,50,48,44,46,36,40,58,3,12,37,53,60,67,68,14,72,16,17,20,41,2,31,71,24,77,47,0,33,76,42,69,11,6,1,18,29,49,74,61,27,28,39,59,66,73,21,75,30,10,9,43,63,79,5,4,25,55,23,65,19,57,35,7,15,45,64,51",
    "47,66,9,32,39,16,53,63,11,70,35,68,5,18,37,50,4,76,17,48,27,41,15,34,31,51,77,56,45,78,29,80,3,52,13,59,75,73,7,79,38,49,10,62,36,71,69,74,44,72,20,42,2,60,46,1,24,25,64,55,40,19,6,61,28,33,43,58,26,21,8,23,12,54,22,57,14,65,30,67,0",
    "59,48,33,14,57,78,63,15,45,24,41,30,43,18,51,38,47,58,75,7,77,35,36,64,81,9,50,2,21,70,79,12,69,54,68,4,34,17,73,67,49,31,71,28,46,16,22,39,52,0,40,29,74,27,42,10,65,11,62,53,20,60,76,13,44,55,6,25,61,8,56,19,66,1,80,23,26,5,72,3,32,37",
    "50,7,78,37,68,5,52,40,32,13,80,2,64,31,62,25,22,56,26,1,82,19,38,43,18,60,42,73,48,41,58,4,76,14,72,33,35,47,16,11,66,8,49,23,20,21,15,3,28,74,79,45,71,63,57,54,30,24,77,29,55,6,69,53,65,12,17,81,9,0,59,10,67,34,75,46,61,70,27,44,39,36,51",
    "58,18,55,79,3,50,72,42,74,20,44,8,21,26,82,68,30,38,52,0,78,60,70,80,1,34,40,24,36,56,35,22,66,77,4,69,37,33,41,32,29,51,9,10,16,67,19,57,76,12,11,47,6,63,54,83,46,65,28,2,5,53,27,75,13,49,25,59,64,45,62,14,48,17,31,73,71,81,39,43,7,61,23,15",
    "45,17,7,53,29,39,23,73,61,79,82,44,51,59,13,65,25,69,57,33,78,67,37,24,60,49,21,83,5,75,43,19,31,38,74,71,64,22,1,47,58,10,50,77,72,81,40,63,9,18,80,46,42,32,66,55,34,30,3,2,27,0,84,8,11,4,76,12,52,56,15,28,54,14,26,41,48,35,70,6,20,68,36,62,16",
    "63,57,49,33,69,23,67,13,55,5,51,62,79,21,59,54,81,76,42,1,85,27,83,19,53,43,20,80,40,15,38,7,6,41,74,3,32,35,50,30,65,17,73,11,77,31,10,29,2,9,56,47,22,18,75,60,61,78,48,25,39,66,0,28,26,44,46,37,4,68,16,58,64,45,12,82,14,36,70,72,34,84,8,24,71,52",
    "63,43,17,30,31,65,51,77,5,15,29,22,41,21,23,36,39,75,27,71,57,48,35,2,69,28,47,37,9,85,53,6,58,8,19,59,55,32,11,33,7,38,1,13,78,67,68,45,66,25,60,81,3,61,50,0,54,83,44,40,86,4,76,10,52,79,80,24,72,73,20,49,74,12,64,46,42,18,56,14,84,16,70,34,62,26,82",
    "43,83,72,75,71,45,33,55,76,77,21,37,51,73,82,57,7,87,1,23,64,69,36,78,25,67,46,65,5,85,9,61,28,0,49,81,22,41,4,40,17,59,48,18,11,42,47,31,86,32,39,53,35,2,27,6,58,16,70,63,15,79,62,24,3,56,13,38,44,10,30,8,68,12,66,74,84,50,19,34,60,80,29,14,52,54,26,20",
    "39,83,27,59,11,79,7,10,45,37,13,61,49,75,33,43,51,38,77,87,3,81,1,18,80,41,21,63,5,15,19,6,35,71,42,26,46,22,55,65,73,24,84,17,88,69,78,2,25,53,82,44,57,0,31,54,40,58,29,14,70,12,9,48,4,67,32,47,68,85,52,20,74,23,34,36,60,8,86,66,64,30,76,16,72,28,50,56,62",
    "3,67,7,25,11,63,5,37,21,17,33,73,39,77,27,35,76,85,56,83,80,20,66,75,57,30,34,43,71,55,29,61,31,53,64,87,15,49,68,40,74,69,13,79,46,59,60,54,32,48,84,16,86,62,45,6,41,18,88,81,78,0,19,14,1,50,52,65,9,12,82,89,23,28,72,42,36,8,22,24,70,58,51,2,47,10,44,4,26,38",
    "61,60,29,74,45,66,9,39,41,40,27,46,59,72,33,23,31,64,67,86,47,77,63,42,73,81,13,56,21,62,25,44,35,65,85,84,43,79,14,88,87,78,7,19,4,69,51,36,1,37,5,15,55,48,52,76,57,30,28,82,50,17,2,83,58,32,24,68,6,80,26,70,34,75,16,54,38,11,18,71,20,3,8,90,12,89,10,53,22,49,0",
    "44,63,46,14,74,4,80,45,52,18,72,40,48,77,28,61,64,22,90,87,84,0,88,66,26,27,82,8,78,83,12,62,76,38,58,71,24,2,39,73,68,6,53,70,5,54,23,55,60,34,15,16,41,36,11,57,47,85,49,89,37,67,65,20,56,30,31,17,3,42,50,75,7,69,51,32,13,59,9,10,21,91,29,86,25,81,33,79,1,35,43,19",
    "22,73,8,67,72,47,16,65,14,19,40,51,38,52,2,71,7,39,50,53,17,31,4,46,60,13,23,43,12,35,28,49,45,57,0,87,18,37,54,81,36,55,27,68,5,91,77,64,30,76,85,69,42,58,3,83,20,59,74,90,9,86,25,92,10,78,24,44,1,48,63,70,41,56,32,89,29,84,15,88,75,26,6,82,11,66,79,62,21,34,33,80,61",
    "16,43,74,49,38,27,52,7,80,37,44,3,46,61,92,67,88,39,64,19,77,28,85,13,34,25,47,5,22,81,58,2,76,26,75,9,82,48,70,36,53,79,87,69,78,32,84,0,90,63,86,50,68,33,65,55,54,17,56,10,42,66,73,18,51,21,29,41,11,6,83,40,35,1,31,20,57,4,45,24,89,30,23,72,59,14,71,8,93,62,15,60,91,12",
    "51,54,69,60,63,85,81,72,55,84,53,88,59,68,49,90,33,94,14,74,11,80,5,38,78,93,3,50,40,58,6,86,29,66,1,64,35,71,9,83,16,82,27,87,21,37,48,24,32,62,15,42,0,73,2,22,23,67,39,70,92,89,26,30,56,45,44,41,17,7,43,76,13,19,12,75,10,79,34,61,36,25,20,77,46,57,8,91,52,47,4,31,18,65,28",
    "68,38,46,5,12,80,48,91,10,35,56,1,26,62,44,17,20,85,16,60,30,47,11,77,2,21,42,51,9,43,36,86,29,52,14,71,32,41,4,63,0,95,50,92,22,67,72,54,55,73,6,81,25,69,93,70,78,75,23,27,8,28,7,76,15,89,37,33,19,90,18,84,79,82,83,34,65,87,53,40,59,88,3,24,31,61,57,94,45,66,49,64,39,58,13,74",
    "26,77,28,85,36,67,52,61,56,59,54,95,11,45,10,88,32,35,2,23,70,5,44,89,14,41,6,39,38,73,62,71,37,79,15,83,50,69,31,18,53,47,3,93,30,68,40,80,19,49,64,58,25,51,12,46,16,82,34,92,20,78,8,91,17,87,0,96,27,76,55,84,21,29,22,24,1,90,75,74,57,66,43,86,9,42,65,72,13,48,63,4,81,94,7,60,33",
    "88,70,44,28,90,22,50,26,78,82,48,42,31,32,18,38,74,0,46,14,36,4,60,6,86,79,56,67,3,12,16,69,34,2,9,24,94,81,72,87,41,64,92,61,68,43,23,20,52,8,66,95,80,89,96,54,11,63,27,30,49,97,58,55,13,10,1,91,25,75,7,37,84,47,53,62,65,76,21,77,5,17,51,59,57,40,39,93,15,85,35,73,29,71,19,45,33,83",
    "59,68,95,32,97,28,15,98,47,0,89,22,73,21,37,6,51,31,30,20,93,34,91,10,71,38,87,50,36,26,9,14,41,11,65,4,80,2,90,44,39,23,74,62,76,16,84,56,12,52,83,8,85,35,77,27,75,55,88,17,18,53,86,48,46,1,58,60,66,3,70,81,94,49,92,29,82,33,43,5,69,19,78,45,64,57,96,63,40,25,67,79,42,61,24,7,72,13,54",
    "27,84,35,62,81,26,71,58,11,98,21,68,87,22,47,50,13,88,54,69,5,89,63,23,8,76,41,86,36,28,9,72,91,90,31,78,51,95,7,80,1,56,40,93,15,77,60,94,82,79,70,42,32,3,37,92,20,19,29,75,10,61,2,45,16,99,14,96,59,73,67,49,38,43,6,97,30,85,48,74,0,53,64,39,12,65,52,66,44,33,4,25,34,17,46,57,18,83,24,55",
    "17,55,35,50,45,95,9,51,61,65,19,79,5,93,20,16,13,24,53,8,77,75,31,89,29,73,56,43,1,83,39,34,23,41,47,59,94,52,25,58,66,10,7,84,96,12,21,46,11,91,54,0,98,71,33,99,37,97,80,36,100,4,15,44,26,49,3,63,90,88,28,14,6,81,40,2,62,85,60,74,27,82,42,69,76,86,48,67,92,78,18,57,64,32,38,30,70,87,72,22,68",
    "7,28,65,82,45,86,11,78,47,96,67,92,26,98,35,100,21,50,81,87,33,72,97,76,91,40,31,75,57,56,17,73,18,88,27,85,19,48,10,61,1,54,13,70,25,55,9,62,14,101,4,46,79,15,5,29,52,84,41,59,8,71,30,39,3,95,60,49,6,58,24,53,2,51,12,90,0,80,38,77,42,23,36,94,32,43,66,22,74,63,44,37,64,99,34,83,20,89,16,93,68,69",
    "34,69,64,67,54,85,28,57,48,33,24,13,52,83,8,61,10,65,12,93,26,27,36,32,22,37,56,91,18,81,3,63,16,60,55,78,44,102,82,87,4,88,43,79,75,95,20,89,0,15,62,99,6,92,29,59,25,68,5,38,41,86,30,101,9,74,45,19,51,66,2,70,47,14,21,100,7,97,39,40,72,73,49,94,35,90,31,80,71,96,23,46,11,98,1,76,77,58,42,50,17,84,53",
    "17,96,5,83,23,36,31,42,89,26,29,86,75,97,7,69,15,50,45,72,44,66,51,57,11,6,47,94,53,92,9,87,1,24,39,74,27,49,25,22,21,63,93,84,13,85,33,102,54,16,40,65,62,77,0,35,10,4,76,20,12,88,37,59,2,95,58,52,78,71,3,99,19,101,80,60,82,81,28,79,18,38,56,91,8,100,70,67,98,64,30,103,46,73,32,90,68,61,34,41,14,43,48,55",
    "71,97,31,14,25,19,27,61,35,62,85,58,33,43,7,30,45,26,53,79,65,83,67,28,63,87,88,91,49,101,15,37,1,21,51,99,23,103,82,2,39,59,77,11,98,4,76,55,5,70,56,68,42,47,9,32,69,41,64,95,17,22,78,0,57,75,94,8,104,12,66,36,52,93,96,6,72,90,46,81,13,16,54,38,100,29,80,18,92,10,3,48,84,34,86,24,74,44,102,73,60,89,40,20,50",
    "85,40,83,70,37,14,97,36,48,34,29,46,49,31,93,32,79,28,13,58,96,54,43,4,77,0,67,21,91,20,99,38,1,27,53,59,56,25,105,3,61,26,52,55,102,75,80,87,95,100,47,22,68,63,69,15,90,39,101,23,66,30,72,6,103,10,17,24,78,65,62,16,35,19,84,71,88,2,74,12,8,11,86,7,94,89,64,9,76,73,98,18,82,81,50,5,104,57,42,51,44,41,92,45,60,33",
    "73,39,103,61,35,21,97,57,77,46,32,81,99,71,89,43,9,5,75,27,55,67,59,45,93,13,29,102,68,49,44,65,79,37,16,53,69,3,95,104,40,106,23,7,91,80,24,11,4,15,17,54,22,88,60,42,14,41,74,51,83,62,0,31,36,33,101,92,8,86,26,78,63,1,48,72,28,100,2,84,105,96,12,70,87,19,18,56,6,52,47,66,30,98,85,82,38,25,58,50,34,76,20,94,64,90,10",
    "4,92,38,96,80,52,20,90,40,94,0,86,8,46,79,11,67,74,44,54,70,76,12,83,28,13,68,26,22,88,6,33,73,60,36,56,71,5,105,98,42,102,30,84,2,100,16,104,14,9,61,106,18,64,97,43,10,48,24,55,34,62,63,17,59,89,50,1,103,82,32,78,81,19,85,57,107,29,75,58,51,3,65,95,66,7,99,37,53,72,31,77,45,21,39,49,91,15,93,69,47,25,27,23,87,41,101,35",
    "18,91,68,51,8,29,22,79,13,101,82,89,10,73,64,33,34,35,28,94,44,93,26,61,38,97,14,83,40,77,9,106,85,63,69,19,20,103,52,65,3,78,0,53,16,57,5,104,6,99,43,88,12,76,11,74,66,92,98,81,50,90,31,27,17,105,59,102,2,56,45,80,15,70,42,36,4,108,37,30,39,58,47,107,23,46,67,71,32,62,1,24,55,100,95,96,7,54,87,86,41,48,21,72,49,60,75,84,25",
    "10,82,28,72,14,64,30,76,16,54,24,94,39,106,26,21,56,68,66,88,20,44,79,55,48,58,8,31,46,70,12,86,32,80,74,5,71,19,0,96,103,37,22,92,2,9,4,100,18,78,40,13,38,23,95,49,61,1,15,90,6,63,62,7,105,108,53,102,34,98,69,43,42,60,52,29,27,51,97,57,36,104,109,33,59,77,81,89,99,67,83,50,41,3,75,47,107,91,45,11,87,35,25,17,93,73,101,84,85,65",
    "21,8,85,22,81,12,61,13,97,14,93,6,87,58,109,16,67,28,55,17,71,10,99,72,15,44,73,76,105,48,39,56,102,34,51,9,107,88,91,52,77,24,64,40,100,4,43,11,68,50,103,18,98,75,23,32,7,1,95,70,78,2,104,37,69,30,46,31,90,53,84,0,33,79,65,35,106,41,36,27,101,19,94,63,86,20,82,26,29,57,66,45,110,42,60,83,62,25,38,3,108,89,92,49,80,59,54,5,96,47,74",
    "26,10,76,56,102,16,80,58,32,82,38,12,41,4,37,68,62,60,98,22,7,51,57,52,44,46,19,97,110,18,66,40,108,42,64,28,50,53,21,8,104,74,72,78,13,61,84,14,9,36,24,91,100,75,94,20,11,0,106,6,45,88,1,48,30,2,35,95,49,67,34,69,59,101,54,109,92,79,90,65,31,73,15,93,70,105,96,89,29,111,17,47,33,103,86,83,5,63,71,85,39,77,3,87,23,99,27,107,55,43,25,81",
    "108,22,62,42,88,16,68,52,90,109,106,99,102,94,86,111,46,8,84,4,56,78,64,24,72,95,36,32,104,30,14,34,3,69,98,2,54,96,1,18,67,29,110,40,20,53,25,26,50,28,7,33,80,70,35,83,11,93,74,6,9,60,112,82,39,12,100,105,13,97,87,27,71,48,101,44,92,51,76,107,17,38,15,73,19,77,37,58,21,41,23,89,5,65,45,91,31,66,43,47,63,81,79,0,55,103,57,10,61,59,49,85,75",
    "49,76,41,84,13,34,79,96,65,92,73,62,35,66,95,52,97,86,25,103,17,82,5,68,1,102,47,110,85,80,9,46,26,43,61,70,0,67,55,112,2,109,15,72,29,98,38,105,22,45,77,3,19,100,24,111,57,106,20,58,71,90,7,104,32,91,40,75,31,107,108,60,50,88,78,64,44,39,16,87,59,113,48,27,10,23,11,53,14,33,28,94,4,37,54,21,6,99,42,81,56,51,12,83,36,101,8,63,18,93,30,89,74,69",
    "41,32,89,72,79,62,71,90,63,38,91,54,95,14,59,50,94,30,31,8,113,39,105,24,97,56,47,2,61,12,83,76,80,26,109,36,107,74,86,18,99,96,22,34,81,69,66,11,106,17,104,78,65,3,60,110,101,92,93,67,75,68,55,15,111,49,58,42,77,13,114,19,44,23,84,52,87,7,82,57,100,0,103,4,10,29,64,33,48,27,43,5,98,37,46,21,112,51,40,45,102,53,6,35,16,73,108,1,70,85,20,25,88,9,28",
    "41,70,58,36,88,10,18,56,60,2,26,72,114,6,90,40,68,98,3,28,102,0,106,76,52,14,108,12,50,4,38,8,43,30,100,64,92,62,34,20,1,101,86,80,11,32,84,75,54,44,77,63,23,46,15,97,74,42,47,105,13,91,35,59,73,99,5,71,96,24,29,107,85,48,31,61,112,111,66,17,55,16,94,95,110,33,81,22,82,109,37,115,65,67,27,87,25,51,19,49,78,89,104,21,57,103,45,113,39,69,53,79,9,83,7,93",
    "93,97,31,39,107,73,83,65,61,92,105,34,111,75,101,21,23,91,59,104,79,77,95,11,41,47,103,63,85,17,28,96,89,102,2,112,57,49,1,116,87,76,113,29,6,106,56,3,13,55,42,114,5,71,99,43,37,78,62,33,81,86,12,110,32,27,50,19,35,108,69,45,46,109,26,74,51,100,10,9,115,90,14,66,8,84,20,88,98,15,4,67,0,25,64,36,53,94,48,70,52,44,16,7,18,80,24,68,22,60,30,54,40,72,58,82,38",
    "68,41,88,70,12,25,40,23,89,19,42,50,32,47,34,35,20,31,82,14,100,60,98,43,94,3,44,103,54,56,53,59,113,71,106,28,74,2,95,33,114,15,52,38,22,8,87,7,108,9,116,24,26,58,62,64,93,36,84,77,30,21,75,49,55,10,48,11,111,6,92,78,81,57,105,104,29,46,91,5,16,0,73,86,85,51,107,27,67,4,69,18,101,17,109,72,102,61,99,80,115,1,45,76,63,66,97,96,39,112,117,13,79,110,65,37,83,90",
    "23,116,39,32,29,90,65,86,47,20,35,98,89,50,63,66,49,108,17,64,53,110,31,52,4,76,15,68,59,38,13,112,5,74,107,42,19,40,2,113,67,102,46,56,1,87,7,75,43,118,92,97,25,103,70,106,18,72,30,48,80,95,57,88,94,100,69,55,0,83,60,71,82,51,34,104,9,115,16,45,41,93,11,84,21,91,26,28,3,105,96,27,8,114,6,79,22,33,73,37,12,101,58,111,62,85,36,77,10,81,44,99,54,61,14,109,78,117,24",
    "116,54,68,6,108,74,48,78,1,4,96,22,84,99,98,18,112,16,9,66,106,80,88,46,3,60,38,56,71,8,50,72,104,24,64,28,15,34,31,26,114,32,90,2,21,0,87,69,59,111,58,101,110,93,70,97,76,12,75,10,52,109,102,36,61,65,29,77,47,42,82,33,100,79,11,14,118,89,17,49,13,20,85,83,94,40,30,113,107,117,92,44,39,115,91,81,5,103,57,67,86,53,7,95,105,37,23,45,41,119,27,19,62,43,25,73,51,55,35,63",
    "25,117,21,73,27,113,43,9,29,109,111,33,35,49,31,103,47,45,5,105,61,79,75,42,11,101,96,85,39,77,108,119,60,95,41,26,15,83,1,2,63,69,7,81,104,44,86,54,17,99,57,87,120,59,55,91,84,24,71,40,66,10,19,56,110,107,118,4,114,38,112,93,106,100,36,115,13,34,3,94,37,32,98,67,78,88,23,8,76,22,51,65,58,6,90,18,53,97,102,70,89,30,64,46,50,12,74,16,68,62,92,0,116,28,20,82,80,48,52,14,72",
    "74,95,100,13,76,23,120,77,94,19,104,121,110,11,115,83,86,5,88,53,59,55,118,25,68,15,64,97,91,10,89,71,82,85,116,45,70,27,80,75,92,37,58,1,90,57,107,17,50,48,112,20,119,8,81,79,106,103,31,36,93,2,105,22,101,0,69,34,39,14,108,38,62,18,102,7,109,32,65,4,41,9,73,33,49,60,52,98,3,96,72,6,114,56,117,35,113,44,47,28,21,16,29,24,40,12,43,66,99,46,111,54,61,84,63,30,67,42,87,26,51,78",
    "81,38,75,60,89,4,49,66,93,54,35,42,119,104,39,36,77,24,115,30,117,68,45,58,105,10,63,32,69,72,78,23,92,2,37,25,48,18,73,50,87,76,102,12,114,20,71,6,103,44,86,70,55,9,109,53,101,98,94,16,96,52,95,31,107,67,83,8,11,91,106,27,82,51,113,111,74,7,121,0,22,5,112,99,84,3,61,56,62,41,47,33,28,97,64,59,120,15,116,57,88,1,118,19,122,29,100,85,90,21,80,17,40,43,108,65,14,26,34,13,46,79,110",
    "20,18,112,17,24,37,32,3,98,99,36,109,40,15,70,10,64,22,16,27,94,73,52,47,92,63,44,31,60,19,108,21,82,50,48,65,106,7,116,76,66,41,122,51,84,89,56,77,100,54,67,9,78,39,59,42,110,23,74,26,49,6,120,12,35,5,102,93,75,25,118,57,11,113,105,14,107,1,123,2,111,28,95,30,104,88,13,43,119,96,114,0,85,58,61,83,45,34,103,86,101,38,115,29,69,72,91,55,121,62,87,33,71,90,81,80,117,4,79,68,97,46,53,8",
    "95,90,47,48,65,14,87,8,67,84,77,38,122,26,20,92,71,50,89,12,53,40,83,108,85,23,82,6,36,32,93,74,109,42,91,51,21,16,29,27,97,44,105,114,99,81,123,62,119,22,72,43,68,35,61,88,106,104,111,13,113,39,41,54,102,19,107,0,66,4,70,3,103,46,24,34,64,17,110,75,124,60,55,45,121,59,120,15,56,2,101,37,52,63,115,5,86,79,30,117,78,18,116,25,100,69,28,57,80,31,58,49,33,9,118,1,112,10,96,11,98,73,94,7,76",
    "120,22,94,74,46,20,96,28,80,86,31,26,42,34,108,56,84,8,48,90,45,50,13,44,7,30,32,99,39,72,17,24,14,98,82,2,106,40,18,105,19,78,62,10,11,116,27,68,104,21,9,103,112,51,100,6,36,69,47,64,41,12,5,97,61,95,55,66,88,52,110,123,1,38,124,60,37,58,67,125,3,107,122,121,114,0,57,89,33,115,76,119,81,117,54,87,15,4,35,109,91,75,102,71,70,16,53,65,93,83,92,79,25,23,118,113,85,111,77,49,43,63,59,101,29,73",
    "89,66,103,56,83,96,1,98,13,88,7,76,97,100,65,104,109,78,87,118,73,110,5,79,75,92,40,31,58,108,9,49,55,44,63,120,16,112,41,90,85,114,0,60,82,116,8,102,77,80,43,105,35,72,19,121,22,122,71,81,21,54,37,124,17,106,46,47,11,74,2,24,64,67,27,62,45,50,70,113,51,68,14,91,86,53,29,94,38,126,3,39,20,115,10,123,12,69,23,61,48,95,6,25,84,125,4,99,36,15,59,117,28,119,34,93,32,101,42,111,30,33,26,107,52,57,18",
    "105,19,41,93,109,65,115,1,107,77,42,83,89,37,25,3,85,13,112,5,73,11,55,119,113,23,75,63,121,47,90,21,127,71,51,116,56,91,50,9,16,29,99,49,101,110,32,68,87,31,45,61,76,108,95,7,4,94,69,36,123,57,81,33,8,43,26,106,59,86,46,120,97,15,111,96,12,78,24,35,39,92,28,67,79,53,125,52,14,88,22,126,10,44,6,27,40,20,58,118,2,102,0,17,30,124,18,122,38,84,34,70,54,66,103,74,117,80,62,60,64,98,72,82,48,104,100,114",
    "6,125,32,9,14,89,8,35,88,105,34,59,2,65,40,95,50,104,44,41,38,45,60,107,54,87,30,99,24,83,4,47,10,123,48,116,18,43,28,115,46,55,33,117,80,122,11,85,12,77,23,72,17,113,98,126,100,61,42,79,62,16,22,63,37,92,114,119,3,127,19,121,15,78,56,67,5,66,0,128,103,86,101,120,51,108,21,94,81,110,25,58,7,93,71,118,91,74,39,124,75,64,26,82,69,70,57,84,109,52,1,112,13,102,97,90,111,76,31,36,53,96,29,20,73,68,49,106,27",
    "37,89,15,63,67,47,29,107,1,99,23,95,39,97,9,123,92,55,69,127,7,49,19,28,17,77,27,93,53,57,33,71,45,32,59,46,22,75,11,34,120,50,85,87,25,81,62,0,13,125,83,129,106,68,124,115,3,79,110,74,43,111,128,117,78,73,5,121,104,113,116,101,41,6,51,64,31,60,102,30,24,20,66,119,38,91,98,2,88,16,112,103,36,14,72,65,118,61,122,80,48,10,94,84,21,4,76,86,114,52,35,40,126,58,96,105,100,108,109,12,56,42,70,8,90,82,44,18,54,26",
    "81,27,77,55,73,29,63,9,8,5,109,53,65,13,111,7,18,41,14,37,116,45,49,67,39,83,80,17,125,33,113,25,87,43,103,100,72,21,91,11,42,75,123,15,93,19,20,31,59,51,105,102,6,79,61,128,26,30,97,66,60,3,129,1,101,114,117,118,32,57,56,96,54,122,12,47,121,35,107,71,115,48,88,23,95,110,89,78,127,130,85,50,69,120,119,106,90,92,76,70,86,84,2,104,99,108,38,126,28,44,36,112,0,124,94,64,52,40,74,62,4,24,58,10,46,82,16,68,34,22,98",
    "36,61,32,117,68,107,88,113,18,115,44,79,46,95,6,121,64,73,38,98,104,123,20,77,58,125,5,67,19,131,102,85,26,89,16,41,90,100,80,75,50,69,11,128,30,111,34,101,37,116,86,59,62,127,99,52,42,91,13,65,103,10,4,31,25,118,17,56,70,14,60,49,7,105,74,129,22,106,8,24,0,71,27,54,87,92,12,43,1,122,23,84,35,40,51,130,47,108,21,119,15,82,45,120,9,2,63,124,110,28,97,126,93,109,29,114,3,78,33,112,53,48,39,66,57,76,83,72,55,96,81,94",
    "1,54,19,106,81,36,13,66,59,114,63,121,7,111,45,70,15,118,53,120,33,50,51,72,25,112,23,96,6,132,17,68,37,28,9,130,55,48,21,103,24,100,108,78,61,113,3,79,84,82,69,126,43,46,2,124,29,58,12,67,73,123,39,94,110,8,31,131,40,80,44,92,16,76,27,125,56,115,5,104,10,87,34,35,26,122,95,77,128,83,4,119,90,105,0,101,116,97,18,99,22,85,86,62,11,129,32,47,30,109,38,57,64,71,41,127,14,117,20,91,60,107,74,93,88,75,102,49,42,89,52,65,98",
    "115,72,117,20,49,26,107,7,111,92,71,48,83,88,99,38,77,50,101,74,105,100,104,25,79,58,97,95,133,62,103,37,82,10,131,29,127,5,86,122,89,8,112,67,11,16,35,4,121,27,59,44,113,108,85,18,123,70,128,53,47,15,120,2,125,84,116,6,46,42,76,23,52,0,126,12,98,73,90,41,118,30,119,93,80,63,61,55,22,75,109,1,106,33,32,17,66,34,129,39,28,40,94,87,132,45,68,13,96,57,130,3,110,91,24,51,64,60,124,65,54,21,14,69,36,31,114,81,102,9,56,43,78,19",
    "100,62,125,88,6,60,52,80,82,106,46,74,28,104,89,96,65,120,44,108,76,66,22,134,107,110,42,54,38,86,64,128,2,112,40,92,81,68,18,124,12,132,117,59,50,33,16,114,32,122,111,17,51,94,4,90,24,85,30,9,29,55,113,102,48,101,0,20,77,31,131,15,133,37,87,79,119,70,121,116,84,56,129,130,8,78,109,71,58,11,14,98,36,3,34,57,5,45,105,118,47,49,123,43,83,126,10,73,35,1,127,95,39,7,21,13,91,27,61,63,53,19,115,99,72,67,75,69,41,23,93,103,26,25,97",
    "110,23,76,85,30,17,128,9,38,49,98,33,122,71,114,7,48,27,101,47,99,53,84,93,86,97,120,69,124,5,68,83,62,25,46,105,116,109,106,89,24,41,80,10,118,18,61,2,125,19,102,78,104,15,92,95,107,67,81,32,88,112,70,4,13,45,58,21,96,44,51,8,130,1,123,37,60,94,87,26,126,40,90,100,75,115,59,3,117,16,108,11,135,0,132,14,134,64,111,72,121,56,55,39,133,6,131,28,57,35,29,52,91,34,113,54,127,22,103,31,63,36,79,42,73,50,119,20,77,12,129,74,43,82,65,66",
    "44,81,62,71,60,129,66,77,26,113,12,120,18,99,20,119,70,23,4,123,80,111,36,117,14,39,90,35,48,83,134,54,52,107,42,40,27,94,13,98,6,132,9,101,24,53,22,95,29,135,38,72,93,57,102,85,3,125,104,121,63,133,8,21,2,49,30,118,19,59,65,51,33,130,128,47,37,103,28,112,50,126,11,92,17,127,55,69,16,74,15,84,109,61,0,78,105,110,32,136,97,108,31,124,91,82,87,122,1,86,46,96,5,100,75,88,115,64,41,106,25,116,7,10,89,76,73,56,43,34,131,114,45,68,67,58,79",
    "102,24,104,52,44,28,72,88,122,76,66,12,64,36,48,87,54,42,120,86,94,77,50,63,126,68,84,4,92,25,108,14,74,40,99,119,100,8,112,2,60,97,62,18,118,124,98,85,114,6,80,34,32,110,79,41,45,56,132,0,106,35,3,131,7,46,70,55,33,43,82,90,96,10,38,93,15,89,61,57,128,101,17,109,83,58,78,22,37,95,107,91,9,117,27,127,116,103,134,129,71,113,53,73,130,105,49,125,69,20,39,31,29,111,11,16,136,115,1,137,65,30,21,26,47,75,5,121,51,81,13,123,59,19,23,135,67,133",
    "22,61,100,43,10,49,106,17,110,39,32,25,84,41,98,37,56,95,34,91,62,81,88,79,70,23,128,75,72,21,138,47,73,58,92,13,118,5,116,57,52,51,90,64,78,7,71,59,124,11,105,31,38,3,130,2,112,53,120,0,76,44,134,111,136,6,103,127,24,26,66,27,83,8,137,40,74,55,115,14,104,46,94,16,122,1,45,50,126,19,67,4,85,29,123,30,97,108,109,93,135,9,77,82,133,96,114,18,132,63,117,68,87,36,35,15,107,86,129,12,101,54,119,80,99,28,113,60,125,33,65,102,131,48,121,20,69,42,89",
    "23,73,45,113,71,105,53,103,55,101,43,93,65,83,9,107,128,15,11,125,33,87,47,135,3,99,70,50,29,75,59,119,19,18,63,77,134,137,109,97,79,129,80,6,7,95,136,117,37,34,13,139,92,52,61,67,57,123,108,74,41,115,68,127,98,62,49,131,1,121,94,26,124,118,60,42,31,8,17,78,25,22,69,35,27,84,91,56,114,14,46,89,5,66,39,28,132,51,16,90,116,20,102,24,32,112,106,122,138,0,100,133,82,2,111,85,44,36,72,104,21,40,38,12,48,30,130,58,110,4,126,10,96,81,64,120,76,86,88,54",
    "92,116,72,54,108,130,32,110,22,128,26,96,74,104,129,76,94,84,98,44,34,114,66,58,122,80,50,48,38,106,18,62,64,36,49,13,109,107,28,17,137,5,20,78,117,86,40,70,24,134,10,112,102,118,2,132,93,67,6,15,8,19,52,11,14,7,0,136,16,51,135,126,89,88,101,56,77,21,73,75,105,124,60,90,133,37,115,100,42,53,68,33,125,27,39,120,47,138,95,57,131,82,30,29,111,3,113,71,139,25,87,23,81,140,46,61,55,63,4,9,103,83,123,43,31,59,91,65,97,85,99,41,127,1,35,45,121,69,12,79,119",
    "116,34,96,128,76,135,98,40,21,86,52,56,134,70,46,62,58,72,74,114,88,119,126,121,104,92,48,50,37,123,54,4,124,26,120,44,122,8,11,16,68,141,106,14,138,131,82,32,108,133,94,0,84,93,100,113,78,24,53,30,83,38,112,42,25,97,140,28,90,22,43,60,110,63,118,95,7,80,39,10,59,36,19,20,9,77,130,18,61,102,27,35,132,6,41,71,51,105,73,64,13,2,3,65,5,12,66,117,15,137,109,107,23,89,69,57,136,33,81,79,1,91,47,99,111,67,49,129,115,139,45,101,55,103,75,31,17,127,87,125,29,85",
    "83,52,44,112,66,114,92,58,2,142,94,96,42,88,48,136,36,102,73,70,20,106,4,38,141,124,14,126,46,72,116,98,0,76,113,18,24,128,62,85,6,11,91,108,68,110,60,41,78,35,99,118,107,5,64,130,22,84,30,120,127,138,10,140,139,104,40,37,56,67,50,122,125,3,34,82,133,13,65,134,93,69,119,1,117,74,16,55,28,7,115,90,17,132,89,43,135,100,81,109,32,27,131,71,129,77,86,25,121,21,26,75,12,79,63,23,61,15,54,31,137,111,8,9,95,57,80,97,105,45,123,19,51,47,49,87,53,39,101,59,103,33,29",
    "95,31,127,59,55,105,71,57,91,83,43,81,141,25,99,47,97,130,119,75,79,104,24,73,89,41,67,113,123,126,131,3,121,40,125,5,137,7,103,70,133,111,129,140,109,110,77,138,93,13,65,80,42,29,107,101,58,39,49,120,115,72,135,128,61,108,14,11,69,37,30,132,0,1,68,21,78,19,60,76,139,33,143,136,63,94,85,112,54,53,90,15,44,142,16,118,100,9,32,87,12,84,82,23,86,134,18,52,4,106,20,38,74,17,64,27,48,88,34,116,6,50,2,22,98,117,10,51,62,46,92,45,114,35,8,124,26,96,66,122,56,28,36,102",
    "34,101,74,55,45,139,46,127,96,123,58,103,68,79,40,85,44,115,28,131,20,73,36,119,13,82,16,120,100,137,19,71,1,109,0,95,108,140,56,37,70,77,93,112,48,135,53,35,43,143,64,129,4,65,10,117,8,31,12,33,88,128,87,144,92,141,22,122,113,81,26,38,116,84,76,59,67,106,60,86,51,98,24,121,7,66,5,78,97,133,105,130,21,132,30,90,99,110,89,42,63,142,62,111,15,126,6,11,29,104,39,125,2,138,49,52,27,107,3,54,47,134,91,102,14,18,17,94,75,50,69,124,83,118,9,32,25,114,23,136,61,80,57,72,41",
    "54,96,80,102,116,10,118,20,68,94,106,61,78,48,122,0,110,74,82,14,98,77,120,62,136,50,67,84,70,26,112,22,45,139,73,16,100,137,24,32,104,46,138,2,1,30,130,119,128,44,140,87,76,60,64,127,25,12,39,65,132,28,114,133,5,8,124,99,92,143,126,58,37,72,69,111,142,40,144,105,89,6,17,131,88,107,90,103,86,113,134,34,41,109,66,7,83,141,3,121,53,52,101,123,27,35,55,31,91,36,9,71,81,95,29,85,33,51,19,42,13,38,21,56,108,18,115,129,15,97,79,4,11,135,49,145,43,93,125,117,63,59,57,75,47,23",
    "133,51,6,65,34,27,84,97,48,95,18,69,88,98,24,115,3,93,17,135,15,127,90,117,82,45,21,43,40,123,58,109,12,77,14,125,121,47,22,59,10,146,7,87,33,137,4,55,101,49,56,13,72,134,44,118,9,145,0,143,50,111,16,41,42,116,94,61,85,54,52,30,31,75,67,138,26,100,23,73,107,140,36,114,8,63,79,139,2,131,19,142,64,108,32,124,11,128,46,130,86,122,105,66,83,102,1,29,103,112,119,60,62,136,141,20,28,126,5,106,129,38,57,144,78,104,81,110,37,132,89,92,99,74,91,96,53,70,113,80,71,120,39,76,35,68,25",
    "108,85,116,69,86,133,94,113,100,33,84,17,54,101,106,21,143,14,142,63,124,42,102,11,74,51,130,25,122,5,126,93,44,19,134,2,36,89,80,37,98,91,132,59,136,6,104,23,53,83,138,75,128,87,110,45,140,60,117,43,90,30,141,4,146,13,72,107,88,18,48,71,121,3,50,1,38,56,20,31,81,24,127,40,78,120,82,35,118,41,125,0,131,68,129,15,119,39,111,10,65,32,77,7,79,66,139,92,95,55,57,22,115,46,29,9,144,112,145,114,67,103,105,12,27,62,97,64,135,8,47,96,49,76,147,70,61,26,137,58,123,16,73,34,109,52,99,28",
    "137,57,127,35,119,103,59,1,79,11,111,73,53,104,31,21,77,81,61,71,93,85,115,99,105,110,89,128,87,132,2,64,145,113,133,48,68,3,141,51,101,121,8,142,117,69,143,47,67,95,129,131,135,144,25,39,109,27,18,123,58,98,91,122,139,49,55,146,147,15,84,148,46,106,70,43,33,41,28,63,80,29,38,75,34,136,83,9,107,76,36,17,4,40,50,92,125,120,26,42,0,126,12,108,66,90,97,37,94,45,74,7,82,5,16,130,13,19,10,134,6,116,62,24,20,138,22,86,112,72,60,65,54,124,32,140,114,78,30,118,56,96,44,23,52,100,14,102,88",
    "81,61,101,102,119,114,111,35,89,87,109,105,57,95,121,41,59,136,129,49,117,98,131,47,69,134,143,45,113,78,91,13,93,21,43,146,97,90,137,53,139,31,99,82,75,15,133,140,85,88,135,65,145,148,26,55,123,19,50,11,32,9,125,3,107,23,64,51,71,34,6,5,63,27,147,83,24,29,79,116,144,128,103,142,10,122,56,37,110,60,46,17,68,92,2,150,16,126,141,36,30,22,72,124,138,8,12,127,86,118,52,67,73,77,20,33,4,100,0,96,80,39,44,1,132,25,62,66,149,76,48,115,14,108,120,28,84,94,104,70,58,7,18,106,74,40,54,112,42,130,38",
    "108,80,42,92,22,24,82,44,102,28,64,132,76,25,56,96,8,81,52,48,26,140,12,66,126,106,36,98,50,32,10,146,58,116,119,84,16,78,117,72,18,114,112,104,97,152,20,138,129,130,38,87,74,150,105,124,90,63,30,144,107,148,46,19,70,60,123,45,53,128,151,11,4,88,62,3,101,9,135,100,0,67,71,118,103,15,35,113,6,29,94,5,127,110,141,31,147,41,34,43,115,91,65,33,59,69,51,7,131,136,54,134,145,17,111,142,133,120,93,47,143,21,40,86,109,57,73,55,14,27,61,13,137,23,85,122,139,1,149,68,2,95,125,49,75,79,83,77,99,37,89,39,121",
    "151,132,125,108,55,110,139,70,101,54,27,28,83,154,111,136,99,51,79,58,93,122,123,19,121,118,134,88,117,78,143,36,105,115,103,94,107,37,53,96,141,63,59,35,155,56,113,76,126,48,65,6,149,80,97,52,133,32,129,1,85,61,39,109,91,44,74,50,124,43,135,84,71,40,14,12,153,4,106,42,89,23,75,16,142,49,131,0,152,81,114,2,120,138,119,21,20,3,34,66,147,11,82,10,144,5,92,67,150,13,60,18,112,57,137,26,104,38,156,33,140,47,46,15,72,9,24,8,68,7,86,64,148,17,145,87,116,77,30,29,102,41,128,73,130,95,22,69,146,127,62,25,100,45,98,31,90",
    "105,64,123,16,49,10,69,62,131,2,85,72,33,40,53,26,59,50,63,46,135,74,61,18,107,108,140,5,93,94,115,15,134,12,138,75,97,22,73,8,114,54,82,1,159,76,31,67,147,106,153,36,144,30,139,96,119,9,145,44,45,68,79,20,43,55,99,58,124,6,65,52,121,154,155,17,142,24,127,11,143,38,111,4,39,27,150,0,152,95,103,19,109,14,104,51,146,56,28,80,91,48,90,92,122,21,151,133,126,137,88,23,156,7,130,113,117,3,42,87,125,129,118,60,32,57,78,77,98,29,158,47,148,35,128,157,132,149,160,141,84,25,120,41,136,83,102,37,112,70,116,81,86,89,110,13,100,101,34,71,66",
    "118,47,42,91,82,153,62,137,128,43,26,83,2,89,116,105,12,125,29,84,90,133,48,99,51,163,56,157,0,121,46,78,33,101,58,77,106,138,53,111,50,69,8,87,22,71,68,122,41,145,146,155,3,134,70,13,65,127,7,165,52,117,16,151,110,126,20,73,34,81,38,143,59,14,44,119,30,152,5,160,1,63,61,93,113,140,4,103,32,161,9,115,18,142,6,147,74,86,37,72,159,54,123,166,76,92,27,141,55,164,139,154,10,124,114,150,11,36,40,158,35,156,31,162,97,108,149,104,25,85,15,88,129,23,79,132,39,107,60,144,135,148,75,100,28,112,19,24,17,66,57,130,109,80,49,98,136,94,45,64,131,96,21,102,67,120,95",
    "93,138,173,15,165,130,69,129,91,25,53,37,169,151,161,49,51,77,105,148,103,43,121,158,149,5,115,61,83,160,33,17,111,54,99,166,141,150,123,42,23,139,97,82,137,39,71,73,47,132,175,19,125,164,92,9,147,79,59,110,157,35,155,86,171,162,85,112,163,45,2,128,127,168,95,7,20,8,117,75,88,146,145,154,113,67,74,89,26,152,133,62,57,1,68,172,38,31,135,98,11,90,46,27,76,156,106,136,36,174,143,140,14,124,101,87,131,66,52,3,0,63,60,118,32,44,10,70,12,55,58,159,22,107,84,120,28,119,6,108,114,122,16,30,80,142,102,13,96,170,4,65,18,134,41,144,48,100,78,116,40,64,50,21,94,29,34,81,24,72,126,167,104,153,56,109",
    "175,66,131,30,67,64,141,88,25,48,165,138,105,24,85,14,123,140,69,102,115,92,87,16,65,22,177,86,19,4,142,46,147,32,62,43,26,91,176,18,117,54,39,28,173,153,109,166,81,36,155,6,167,0,108,50,137,120,163,74,160,179,182,77,83,20,97,63,181,3,37,23,82,60,158,27,157,52,184,98,128,8,55,51,130,101,114,89,49,76,135,125,139,90,73,21,169,12,143,2,99,103,124,38,183,93,168,9,121,107,113,53,180,161,150,58,171,44,122,34,126,1,172,149,152,57,100,42,132,11,70,15,118,17,80,7,78,129,178,31,110,29,68,159,106,151,40,133,164,95,119,5,144,10,170,111,94,61,116,47,146,145,174,41,154,127,96,75,136,71,134,13,162,33,112,56,72,45,104,79,148,59,156,35,84",
    "48,97,20,167,88,73,10,145,172,157,78,21,0,133,100,53,70,37,58,89,146,51,178,181,130,43,4,107,34,139,106,199,50,155,40,79,86,175,8,121,28,189,23,163,64,141,45,180,87,123,2,99,25,151,85,193,24,131,42,166,38,169,41,161,74,187,46,49,32,110,82,112,1,128,26,103,136,104,52,126,56,197,22,191,54,154,105,122,76,65,13,117,127,182,125,75,31,174,14,164,39,192,92,186,11,198,66,114,61,115,59,171,173,195,33,176,77,143,101,184,7,170,91,147,3,140,153,116,111,35,16,177,9,168,183,60,30,80,129,188,108,150,12,190,55,68,6,194,149,196,67,158,83,165,185,144,137,72,29,152,95,36,94,159,47,156,63,162,135,142,57,148,17,90,15,120,81,134,69,62,27,102,18,113,179,84,93,132,5,160,44,118,109,96,71,124,119,138,19,98",
    "175,96,47,90,111,122,117,174,137,30,165,94,115,88,140,52,213,34,145,130,121,12,195,71,151,124,155,68,193,166,85,55,125,32,141,62,142,150,167,7,105,119,43,190,95,48,212,56,197,132,191,110,183,114,109,4,211,54,159,75,156,170,131,18,219,45,171,31,139,44,177,176,157,38,189,120,149,6,181,144,194,11,209,161,187,192,164,162,179,99,97,126,185,67,153,0,103,101,134,37,180,9,14,214,65,82,78,129,168,80,169,17,118,33,70,204,184,16,147,66,84,74,203,15,201,93,50,198,215,10,202,28,218,91,163,53,72,25,146,49,116,24,217,57,172,102,152,61,216,79,136,133,42,60,108,46,64,138,199,113,196,143,58,86,100,8,182,59,205,40,98,89,148,39,26,19,200,1,207,3,106,5,178,13,22,135,188,29,173,127,158,123,210,107,160,69,92,27,20,35,76,51,112,21,206,23,208,41,104,87,186,73,36,83,128,81,2,77,154,63",
    "227,216,187,56,137,206,135,166,136,52,69,92,39,12,47,108,91,114,112,138,208,221,139,105,3,198,79,152,55,143,65,218,103,122,97,224,213,202,184,59,212,19,165,35,0,211,182,81,193,222,186,132,34,168,214,64,217,93,226,180,149,37,183,5,41,169,127,172,109,141,58,130,117,177,146,185,26,231,95,191,24,148,42,13,232,115,96,199,78,61,25,154,8,76,119,53,60,90,125,215,181,209,11,140,86,163,147,233,45,124,88,164,99,106,229,48,16,155,22,160,234,210,153,196,128,126,98,15,100,230,49,68,120,63,36,38,111,27,178,85,162,62,66,83,190,144,220,219,14,9,50,142,158,44,31,51,94,145,75,204,71,43,237,107,123,102,110,157,174,161,167,73,28,57,7,70,194,195,6,121,84,46,67,104,173,18,159,54,189,10,21,40,2,176,171,205,150,82,207,131,20,87,89,74,77,156,23,170,201,228,29,200,118,151,225,179,197,30,1,235,203,129,236,134,32,175,188,192,133,223,113,116,17,80,72,4,101,33",
    "13,76,93,10,15,136,60,241,173,16,161,179,227,168,30,58,110,192,72,165,89,83,164,151,64,237,137,27,200,69,207,48,196,211,120,61,50,39,182,117,46,177,218,174,102,139,70,59,43,55,219,126,44,33,127,213,135,7,121,28,238,138,100,158,208,45,62,80,40,98,142,31,118,92,223,23,75,9,112,77,199,103,171,53,203,86,162,226,71,49,141,73,95,242,157,106,148,18,232,194,54,36,176,201,52,132,128,84,178,185,12,116,163,94,156,166,65,175,115,42,221,105,114,113,96,119,210,204,181,81,108,150,205,34,195,8,25,222,107,197,154,234,236,191,74,111,41,22,82,206,19,99,101,235,91,3,47,68,131,20,21,67,133,152,220,240,29,180,14,17,63,124,66,129,216,202,26,87,79,231,155,0,134,146,233,159,1,78,228,198,188,144,145,215,130,56,97,122,38,212,123,2,217,6,225,214,5,51,167,35,172,193,147,4,11,229,153,224,190,160,85,184,104,125,189,209,88,186,140,57,109,243,244,169,230,143,37,183,170,149,90,24,187,32,239",
    "147,103,213,38,225,54,230,137,44,239,90,206,229,124,83,126,111,254,98,40,131,180,73,144,7,155,96,80,61,251,166,120,146,216,184,183,113,173,247,93,256,175,160,236,139,6,35,217,76,228,202,87,136,224,47,33,16,112,129,28,115,197,222,77,201,46,8,158,4,187,233,57,232,154,42,209,0,23,156,170,102,223,171,31,89,176,56,48,14,245,11,178,242,52,188,172,249,133,12,165,116,88,64,104,27,81,200,118,107,97,220,41,244,63,221,66,34,21,128,55,227,198,162,15,211,177,204,207,252,75,199,58,130,231,100,192,68,50,191,157,53,168,85,161,71,152,238,36,140,234,51,37,95,218,203,13,1,153,26,79,20,9,219,132,150,105,10,49,24,189,67,91,32,127,215,255,62,19,214,18,17,106,43,123,190,99,109,59,186,145,141,45,208,237,74,246,142,194,92,143,70,210,72,205,240,108,86,174,193,212,163,22,5,167,125,82,248,94,121,169,30,226,25,39,243,65,122,257,149,159,138,78,3,179,148,253,151,235,114,250,195,182,2,29,196,84,164,117,181,69,241,134,135,60,110,101,185,119",
    "52,44,244,60,4,195,236,13,257,70,202,76,67,156,278,48,273,116,191,55,196,134,238,8,264,277,258,212,108,64,82,104,162,254,240,49,164,10,239,99,106,128,93,271,81,22,85,11,253,132,183,147,182,190,150,19,213,167,137,226,229,174,241,14,181,17,35,205,143,69,56,126,242,58,16,72,7,61,59,235,246,122,175,86,33,250,216,208,135,218,78,186,32,136,21,163,141,194,245,28,172,198,189,232,50,79,90,173,129,100,53,160,123,68,154,5,185,223,178,120,31,180,87,96,171,117,15,169,166,89,140,184,170,54,25,252,233,24,188,262,57,101,43,199,274,36,161,219,20,215,187,66,209,111,204,269,73,231,63,27,270,133,125,201,121,51,153,142,193,149,107,103,146,130,29,152,80,139,151,9,37,192,159,260,247,211,279,176,148,113,84,41,267,230,251,88,144,206,255,276,179,94,91,23,38,62,224,109,266,131,220,237,2,197,127,75,0,3,138,268,165,34,110,115,227,259,77,249,98,114,275,225,12,248,30,102,145,157,92,124,158,234,155,228,74,214,256,207,263,47,112,18,221,95,265,203,200,46,1,40,177,210,168,105,39,6,118,119,217,45,26,83,222,261,97,42,272,65,71,243",
    "54,185,112,36,190,191,145,227,49,219,290,99,243,166,32,9,147,250,108,37,78,217,126,127,156,224,104,203,292,70,27,137,288,139,238,110,184,111,55,282,153,79,226,58,138,30,128,140,167,144,33,51,256,209,232,258,56,204,212,123,76,116,91,180,222,270,242,240,118,39,225,28,149,2,43,15,115,93,301,117,103,107,83,71,262,34,263,257,259,161,60,74,297,17,211,264,275,0,236,285,75,11,72,255,40,170,172,89,207,53,160,241,286,193,261,45,24,176,141,59,88,46,69,165,287,77,228,231,1,7,96,57,294,220,187,150,100,4,252,66,215,68,234,283,266,42,86,62,105,38,19,248,14,253,151,280,169,195,295,254,265,64,281,157,216,97,278,146,132,102,230,61,136,304,291,272,196,131,175,284,80,293,41,296,202,52,92,25,267,245,303,124,182,233,158,189,249,246,84,113,6,289,135,95,8,200,188,214,198,134,173,192,186,152,5,12,206,63,44,174,143,114,221,273,300,48,87,177,121,171,229,302,35,10,274,67,271,159,101,178,268,125,223,148,29,109,208,277,129,23,133,18,81,94,237,199,47,260,181,31,210,21,239,213,298,299,154,122,22,168,73,119,235,120,16,251,106,197,82,205,247,164,162,244,276,194,3,50,183,279,26,13,201,20,65,142,98,218,269,163,130,85,155,179,90",
    "117,185,255,156,30,186,120,90,254,102,2,95,282,323,311,99,4,308,150,166,297,241,85,262,57,302,305,128,279,295,315,336,80,289,116,272,179,27,9,273,239,341,281,64,100,189,6,208,180,343,66,141,20,322,163,230,74,83,58,159,56,174,196,245,138,201,43,41,244,211,44,252,318,283,101,182,275,218,250,192,181,204,25,300,193,86,236,213,307,173,65,60,10,124,140,183,243,304,296,54,265,79,111,298,38,269,261,231,131,328,132,21,119,331,115,232,229,228,216,314,247,226,23,136,165,316,197,97,22,313,11,15,67,87,268,161,61,162,188,299,153,338,271,227,293,81,75,29,123,143,291,42,203,205,342,113,206,312,257,49,235,260,303,169,106,335,126,270,73,309,59,194,301,48,217,16,176,0,154,274,55,199,8,78,224,69,333,94,334,175,267,36,68,135,170,149,178,122,168,290,248,40,251,13,1,5,171,172,46,337,306,332,114,160,7,238,28,133,285,45,325,330,33,249,284,234,107,127,71,98,34,225,31,167,125,177,240,14,324,77,294,12,210,147,148,223,280,62,3,329,207,139,242,63,157,112,187,155,146,70,164,53,219,264,32,198,92,96,91,110,190,129,142,130,326,277,18,39,286,158,340,288,276,88,144,278,233,212,50,339,215,103,266,214,221,202,253,76,222,319,292,145,108,256,191,134,109,321,89,200,26,259,237,209,82,121,104,195,37,17,118,24,52,72,47,320,317,105,246,287,35,93,84,258,184,310,152,137,327,220,263,51,151,19",
    "360,147,23,205,191,244,112,338,200,58,355,339,47,240,389,387,212,95,3,311,304,41,174,110,150,249,258,227,342,225,81,183,124,14,151,393,197,36,391,349,128,367,126,379,268,121,19,262,189,374,340,247,233,277,105,78,265,219,216,139,358,176,408,333,163,64,405,326,89,336,187,111,144,392,130,73,271,146,309,306,85,204,154,321,87,248,61,148,33,279,218,332,122,32,292,69,364,382,318,255,399,93,66,301,368,25,232,116,331,273,59,160,152,75,30,220,251,281,269,335,403,97,22,79,115,0,315,119,149,29,65,15,172,313,401,92,291,381,74,280,319,267,12,348,276,290,243,123,76,366,302,353,354,250,24,400,241,253,282,56,363,157,162,312,86,395,239,90,308,120,231,299,230,229,10,263,351,226,175,4,48,11,211,179,209,143,356,40,289,178,49,28,272,305,320,310,140,361,153,46,369,202,198,242,88,134,283,236,193,404,223,18,129,195,9,228,161,101,169,359,67,329,386,260,259,294,287,42,83,397,106,156,199,390,378,137,138,45,365,370,192,35,70,60,388,181,190,217,206,103,131,168,164,34,53,224,184,330,117,44,50,286,347,245,297,407,142,77,396,376,214,99,167,84,155,208,417,384,295,96,235,113,108,37,133,415,337,345,307,215,344,1,256,52,237,357,322,377,371,238,234,21,394,274,254,210,385,300,414,145,57,380,316,135,194,413,104,412,346,383,186,362,201,17,343,13,372,31,170,20,98,16,141,375,2,196,317,296,288,102,109,188,298,62,207,158,80,165,409,54,82,352,180,275,173,63,327,341,43,334,257,222,203,285,5,411,26,171,7,27,350,261,221,185,136,314,100,252,159,293,177,68,416,402,182,55,246,132,323,6,284,406,324,118,328,270,266,72,373,278,213,125,39,94,38,114,91,325,166,127,398,264,303,51,8,410,71,107",
    "459,86,213,419,282,486,206,311,114,197,523,276,290,166,426,34,260,284,233,76,384,211,446,458,160,236,74,292,436,55,52,177,130,438,127,190,319,40,500,113,195,519,20,511,257,385,84,192,491,323,395,200,473,365,530,286,158,144,201,253,179,433,51,408,435,386,263,484,482,393,441,262,168,400,297,234,117,534,367,105,136,5,140,374,22,343,87,337,122,154,418,149,7,417,37,407,12,518,229,520,495,124,93,196,538,383,249,536,357,121,464,41,475,349,88,183,100,423,137,25,148,67,409,296,350,146,82,379,157,421,378,437,125,340,303,203,307,91,65,23,198,424,391,313,431,372,377,457,288,222,265,189,354,181,96,235,432,274,159,3,397,514,539,308,228,302,243,278,61,171,301,94,71,476,118,477,69,496,348,428,231,273,501,334,169,346,267,502,132,221,411,247,413,306,98,305,21,510,289,194,360,293,361,317,110,300,515,43,170,6,415,167,492,238,99,209,450,452,447,24,493,53,104,27,39,272,46,505,509,139,336,11,218,266,134,32,287,339,44,239,394,333,63,9,525,258,75,255,60,314,116,338,512,521,57,358,529,469,242,516,85,225,434,271,261,173,507,237,156,472,366,490,430,224,165,208,445,316,376,375,461,62,129,345,537,119,440,513,107,474,328,199,531,103,439,150,396,31,49,142,429,370,133,463,402,212,387,444,35,214,15,403,175,304,172,321,277,325,58,443,246,448,368,33,215,101,351,359,330,155,147,102,483,59,401,186,362,460,219,185,456,355,312,115,254,389,390,315,223,17,207,28,499,335,256,259,230,392,54,141,108,36,174,111,508,373,68,264,527,425,126,216,497,462,427,112,329,406,13,388,26,465,327,466,524,451,250,220,324,455,128,182,188,269,89,480,217,322,479,533,283,299,405,1,109,414,326,176,241,50,380,485,498,503,353,294,420,416,363,8,454,488,398,204,280,528,468,320,90,56,344,191,331,138,332,120,298,19,162,532,517,285,364,30,178,470,78,279,540,504,240,226,381,123,92,248,341,106,180,151,404,268,275,145,152,14,64,72,47,77,70,449,309,95,143,522,412,232,295,356,535,347,442,399,478,131,453,252,4,10,48,487,0,2,29,369,251,422,73,83,210,270,291,382,352,42,205,163,153,371,161,66,38,245,81,45,97,187,489,135,506,494,193,164,80,342,467,471,526,202,318,16,410,244,310,18,184,79,481,281,227",
    "667,636,261,169,225,124,4,385,671,649,411,386,20,494,364,371,13,311,621,746,198,734,688,116,265,530,282,431,427,172,181,102,601,151,723,136,112,317,84,527,392,184,583,55,700,517,337,140,86,29,63,537,303,495,100,233,478,301,25,724,267,71,73,211,573,666,578,130,763,479,255,43,175,657,153,491,292,453,471,372,484,608,572,185,327,694,709,664,672,123,338,370,182,343,224,584,139,356,51,85,481,316,345,712,154,564,599,507,581,645,461,45,304,732,75,241,171,93,619,685,53,663,315,52,299,500,320,335,70,418,126,457,236,333,624,319,612,394,743,361,413,552,695,312,565,615,159,352,702,631,551,430,147,600,269,620,575,482,634,297,465,513,721,272,524,176,220,548,764,280,676,167,757,262,563,389,129,440,682,39,113,275,736,222,296,256,425,580,432,423,483,557,58,759,594,516,382,704,270,344,326,72,391,325,592,448,183,747,11,643,706,8,466,727,673,323,35,374,719,523,547,106,266,252,302,330,610,641,561,429,2,189,201,740,240,439,758,650,307,560,174,715,473,98,200,569,420,442,725,638,543,321,716,231,514,160,336,191,632,426,306,146,521,697,353,277,769,668,285,652,347,623,745,640,762,359,397,276,149,135,227,248,288,69,669,202,357,449,749,349,111,137,142,475,693,107,54,597,144,242,550,417,22,443,463,458,450,520,768,376,489,82,742,595,503,358,493,647,38,110,279,633,209,156,164,526,131,6,648,281,659,741,271,708,264,65,684,456,16,121,99,720,680,257,79,309,644,134,188,387,108,118,197,665,300,498,476,250,404,81,412,132,342,83,34,298,117,331,434,318,384,522,718,756,141,438,618,555,733,31,603,617,396,656,419,585,340,158,362,46,446,80,350,435,268,556,50,567,541,5,163,403,554,421,553,679,406,89,162,348,505,76,562,504,379,535,690,355,192,531,152,127,294,469,424,582,591,611,62,593,705,48,221,467,459,239,414,528,278,512,94,284,150,210,451,735,230,651,259,274,235,41,91,533,492,681,509,21,324,223,692,642,243,97,7,170,701,12,263,88,687,10,283,291,60,19,464,753,66,683,744,415,49,155,470,377,422,246,1,760,339,173,751,468,368,322,511,408,56,670,214,696,755,273,766,675,366,445,367,454,409,204,17,187,447,576,433,568,628,602,616,354,622,15,109,714,497,717,186,168,485,0,428,226,341,737,542,32,28,332,588,401,228,383,654,74,571,215,506,286,536,767,765,587,606,238,577,655,18,199,487,196,206,212,157,178,689,77,125,180,589,234,558,416,128,193,295,455,195,726,707,219,378,502,400,165,251,499,68,232,518,64,614,213,630,365,699,402,629,549,122,539,216,179,203,245,101,609,748,145,244,208,120,78,247,59,538,373,133,661,730,346,114,477,87,237,662,23,444,190,436,229,639,310,92,460,452,519,496,47,441,437,27,728,290,96,37,260,36,738,529,590,515,570,613,574,254,627,351,217,161,289,395,678,14,388,586,104,138,605,532,480,148,399,508,249,3,67,258,253,752,731,119,360,462,710,658,103,115,713,363,405,625,44,218,660,534,566,305,729,57,205,194,375,501,105,691,177,525,686,166,604,369,472,722,637,598,540,703,308,698,607,9,545,410,677,207,95,490,40,334,711,293,393,761,328,646,544,510,559,546,398,287,635,750,653,24,474,596,579,407,380,314,90,33,486,626,739,143,674,26,754,329,42,488,381,313,61,30,390"
  ]
  data.map fun s => (s.splitOn ",").filterMap String.toNat?

def threshold (n : Nat) : Nat :=
  if n ≤ 53 then halfCap phi n
  else if n ≤ 149 then diagCap phi n
  else scoreLimit n (cut n)

def scores : List (Nat × Nat) := samples.map fun p => (p.length, score p)

/- The largest example is long enough for repeated linked-list indexing
   to dominate the check. Prove equivalence before using an array. -/
private def arrayScore (p : List Nat) : Nat :=
  let a := p.toArray
  let ds := (List.range p.length).flatMap fun i =>
    (List.range i).map fun j =>
      direction (i-j) ((a[i]! - a[j]!) + (a[j]! - a[i]!))
  (Std.HashSet.ofList ds).size

private theorem array_eq : arrayScore = score := by
  funext p
  have get (i : Nat) (hi : i < p.length) : p.toArray[i]! = p[i]! := by
    have ha : i < p.toArray.size := by simpa using hi
    rw [getElem!_pos p.toArray i ha, getElem!_pos p i hi, List.getElem_toArray]
  unfold arrayScore score directionList
  apply congrArg (fun xs : List (Nat × Nat) => (Std.HashSet.ofList xs).size)
  rw [List.flatMap_def, List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro i hi
  apply List.map_congr_left
  intro j hj
  have h := List.mem_range.mp hi
  rw [get i h, get j (Nat.lt_trans (List.mem_range.mp hj) h)]

def checkRows : Bool :=
  samples.all fun p => p.isPerm (List.range p.length)

def checkScores (data : List (Nat × Nat)) : Bool :=
  (List.range 791).all fun i =>
    let bound := threshold (i+9)
    data.any fun x => decide (x.1 ≤ i + 9 ∧ bound < x.2)

def checkSizes : Bool := checkScores scores

theorem verified_rows : checkRows = true := by native_decide
theorem verified_sizes : checkSizes = true := by
  unfold checkSizes scores
  rw [← array_eq]
  native_decide

theorem witness {n : Nat} (lo : 9 ≤ n) (hi : n ≤ 799) :
    ∃ w, Board w.length w ∧ w.length ≤ n ∧ threshold n < score w := by
  have hn : n-9 ∈ List.range 791 := List.mem_range.mpr (by omega)
  have hit := List.all_eq_true.mp verified_sizes (n-9) hn
  change (scores.any fun x => decide (x.1 ≤ n-9+9 ∧ threshold (n-9+9) < x.2)) = true at hit
  rw [Nat.sub_add_cancel lo] at hit
  obtain ⟨x, hx, hv⟩ := List.any_eq_true.mp hit
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
  have wValid := List.isPerm_iff.mp ((List.all_eq_true.mp verified_rows) w hw)
  exact ⟨w, wValid, of_decide_eq_true hv⟩

theorem optimum_gt {n : Nat} {p : List Nat} (lo : 9 ≤ n) (hi : n ≤ 799)
    (hp : Optimal n p) : threshold n < score p := by
  obtain ⟨w, hw, hle, hgt⟩ := witness lo hi
  exact Nat.lt_of_lt_of_le hgt (witness_le_optimum hp hw hle)

theorem opt_half {n : Nat} {p : List Nat} (lo : 9 ≤ n) (hi : n ≤ 53)
    (hp : Optimal n p) : halfCap phi n < score p := by
  have h := optimum_gt lo (by omega) hp
  rw [threshold, if_pos hi] at h
  exact h

theorem opt_diag {n : Nat} {p : List Nat} (lo : 54 ≤ n) (hi : n ≤ 149)
    (hp : Optimal n p) : diagCap phi n < score p := by
  have h := optimum_gt (by omega) (by omega) hp
  rw [threshold, if_neg (show ¬ n ≤ 53 by omega), if_pos hi] at h
  exact h

theorem opt_cut {n : Nat} {p : List Nat} (lo : 150 ≤ n) (hi : n ≤ 799)
    (hp : Optimal n p) : scoreLimit n (cut n) < score p := by
  have h := optimum_gt (by omega) hi hp
  rw [threshold, if_neg (show ¬ n ≤ 53 by omega), if_neg (show ¬ n ≤ 149 by omega)] at h
  exact h

#print axioms score_append
#print axioms optimum_gt

end RookWitnesses

/- RookLoss.lean -/
/-!
A deterministic alternative to the random lower bound.

Let k = n/4. In the rectangle 0 ≤ i < k, k ≤ j < 3k, count pairs
with both 2*i+1 and 2*j+1 divisible by the odd integer 2*l+1. The
product of these counts is summed over 1 ≤ l < k. A telescoping integer
potential bounds this sum, without using the real numbers.
-/

namespace RookFamily
open RookBounds

def hits (a len h : Nat) :=
  total (fun t => if (2*(a+t)+1)%h = 0 then 1 else 0) len

def term (k j : Nat) :=
  hits 0 k (2*j+1) * hits k (2*k) (2*j+1)

def loss (k : Nat) := total (fun t => term k (t+1)) (k-1)

private theorem odd_residue {j x : Nat} (hv : (2*x+1)%(2*j+1) = 0) :
    (x+j+1)%(2*j+1) = 0 := by
  have m : (j+1)*(2*x+1) = (2*j+1)*x + (x+j+1) := by
    rw [Nat.mul_add, Nat.mul_one, Nat.add_mul j 1, Nat.add_mul (2*j) 1,
      Nat.one_mul, Nat.one_mul, Nat.mul_left_comm j 2, Nat.mul_assoc 2 j]
    omega
  have hd : ((2*j+1)*x + (x+j+1))%(2*j+1) = 0 := by
    rw [← m, Nat.mul_mod, hv, Nat.mul_zero, Nat.zero_mod]
  rw [Nat.mul_add_mod_self_left] at hd
  exact hd

private theorem hits_phase (a len j : Nat) :
    (2*j+1) * hits a len (2*j+1) + (a+j+len)%(2*j+1) ≤ len + 2*j := by
  let h := 2*j+1
  have hp : 0 < h := by omega
  induction len with
  | zero =>
    have hh : hits a 0 h = 0 := rfl
    change h * hits a 0 h + (a+j+0)%h ≤ _
    rw [hh, Nat.mul_zero]
    have := Nat.mod_lt (a+j+0) hp
    omega
  | succ t ih =>
    change h * hits a t h + (a+j+t)%h ≤ _ at ih
    change h * (hits a t h + (if (2*(a+t)+1)%h = 0 then 1 else 0)) +
      (a+j+(t+1))%h ≤ _
    have e : (a+j+(t+1))%h = ((a+j+t)%h+1)%h := by
      rw [Nat.mod_add_mod, Nat.add_assoc (a+j) t 1]
    have hm := Nat.mod_lt (a+j+t) hp
    rw [Nat.mul_add]
    by_cases hv : (2*(a+t)+1)%h = 0
    · have hz : (a+j+(t+1))%h = 0 := by
        rw [show a+j+(t+1) = a+t+j+1 by omega]
        exact odd_residue hv
      have hs : (a+j+t)%h+1 = h := by
        by_cases hl : (a+j+t)%h + 1 < h
        · rw [Nat.mod_eq_of_lt hl] at e
          omega
        · omega
      rw [if_pos hv, Nat.mul_one]
      omega
    · rw [if_neg hv, Nat.mul_zero]
      have := Nat.mod_le ((a+j+t)%h+1) h
      omega

theorem hits_bound (a len j : Nat) :
    (2*j+1) * hits a len (2*j+1) ≤ len + (2*j+1) := by
  have := hits_phase a len j
  omega

/-- The integer potential is floor(10*k^2/j). -/
def potential (k j : Nat) := (10*(k*k))/j

/-- (2j+1)^2 times the rounded difference dominates 40 k^2. -/
private theorem potential_drop (k j : Nat) (hj : 1 ≤ j) :
    ((2*j+1)*(2*j+1)) * potential k (j+1) + 40*(k*k) ≤
    ((2*j+1)*(2*j+1)) * (potential k j + 1) := by
  let N := 10*(k*k)
  let p := potential k j
  let q := potential k (j+1)
  have low : (j+1)*q ≤ N := Nat.mul_div_le N (j+1)
  have high : N ≤ j*(p+1) := by
    have eq : N % j + j*p = N := Nat.mod_add_div N j
    have rem := Nat.mod_lt N hj
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have smaller : q ≤ p+1 := by
    apply Nat.le_of_mul_le_mul_left _ hj
    exact Nat.le_trans (Nat.mul_le_mul_right q (Nat.le_succ j)) (Nat.le_trans low high)
  have h1 := Nat.mul_le_mul_left j low
  have h2 := Nat.mul_le_mul_left (j+1) high
  rw [← Nat.mul_assoc j (j+1)] at h1
  rw [← Nat.mul_assoc (j+1) j, Nat.mul_comm (j+1) j, Nat.add_mul j 1 N, Nat.one_mul] at h2
  have e : (2*j+1)*(2*j+1) = 4*(j*(j+1))+1 := by
    rw [Nat.mul_add, Nat.mul_one, Nat.add_mul (2*j) 1 (2*j), Nat.one_mul,
      Nat.mul_left_comm (2*j) 2 j, Nat.mul_assoc 2 j j, Nat.mul_add j j 1, Nat.mul_one]
    omega
  change ((2*j+1)*(2*j+1))*q + 40*(k*k) ≤ ((2*j+1)*(2*j+1))*(p+1)
  rw [e, Nat.add_mul _ 1 q, Nat.add_mul _ 1 (p+1), Nat.one_mul, Nat.one_mul,
    Nat.mul_assoc 4 _ q, Nat.mul_assoc 4 _ (p+1)]
  omega

private theorem product_estimate (k j : Nat) :
    ((2*j+1)*(2*j+1)) * term k j ≤
    2*(k*k) + 3*(k*(2*j+1)) + ((2*j+1)*(2*j+1)) := by
  let h := 2*j+1
  let u := hits 0 k h
  let v := hits k (2*k) h
  change (h*h)*(u*v) ≤ 2*(k*k)+3*(k*h)+h*h
  calc
    (h*h)*(u*v) = (h*u)*(h*v) := by ac_rfl
    _ ≤ (k+h)*(2*k+h) := Nat.mul_le_mul (hits_bound 0 k j) (hits_bound k (2*k) j)
    _ = _ := by
      rw [Nat.add_mul, Nat.mul_add k, Nat.mul_add h, Nat.mul_left_comm k 2 k,
        Nat.mul_left_comm h 2 k, Nat.mul_comm h k]
      omega

/-- The first eight and the first thirty-two terms
    receive additional allowances that leave only a linear total error. -/
private def allowance (k j : Nat) :=
  k + (if j ≤ 32 then 4*k else 0) + (if j ≤ 8 then 20*k else 0)

private theorem allowance_bound (k j : Nat) (hj : 1 ≤ j) :
    60*k ≤ (2*j+1) * allowance k j := by
  by_cases ha : j ≤ 8
  · have h := Nat.mul_le_mul_right (allowance k j) (show 3 ≤ 2*j+1 by omega)
    have he : allowance k j = k + 4*k + 20*k := by
      unfold allowance
      rw [if_pos (show j ≤ 32 by omega), if_pos ha]
    rw [he] at h ⊢
    omega
  · by_cases hb : j ≤ 32
    · have h := Nat.mul_le_mul_right (allowance k j) (show 19 ≤ 2*j+1 by omega)
      have he : allowance k j = k + 4*k := by simp [allowance, ha, hb]
      rw [he] at h ⊢
      omega
    · have h := Nat.mul_le_mul_right k (show 60 ≤ 2*j+1 by omega)
      simpa [allowance, ha, hb] using h

private theorem term_estimate (k j : Nat) (hj : 1 ≤ j) :
    20*term k j + potential k (j+1) ≤ potential k j + allowance k j + 21 := by
  let h := 2*j+1
  have ht := product_estimate k j
  have hp := potential_drop k j hj
  have ha := Nat.mul_le_mul_left h (allowance_bound k j hj)
  rw [Nat.mul_left_comm h 60 k, Nat.mul_comm h k, ← Nat.mul_assoc h (2*j+1)] at ha
  apply Nat.le_of_mul_le_mul_left _ (show 0 < h*h from Nat.mul_pos (by omega) (by omega))
  rw [Nat.mul_add, Nat.mul_left_comm (h*h) 20,
    Nat.mul_add (h*h) _ 21, Nat.mul_add (h*h) _ (allowance k j),
    Nat.mul_comm (h*h) 21]
  rw [Nat.mul_add _ (potential k j) 1, Nat.mul_one] at hp
  unfold h at ha ⊢
  omega

private theorem loss_prefix (k t : Nat) :
    20*total (fun i => term k (i+1)) t + potential k (t+1) ≤
      10*(k*k) + t*k + min t 32 * (4*k) + min t 8 * (20*k) + 21*t := by
  induction t with
  | zero => simp [total, potential]
  | succ t ih =>
    have hs := term_estimate k (t+1) (by omega)
    rw [total_succ _ t, Nat.add_mul t 1 k, Nat.one_mul]
    unfold allowance at hs
    by_cases ha : t+1 ≤ 8
    · have hb : t+1 ≤ 32 := by omega
      rw [if_pos ha, if_pos hb] at hs
      rw [Nat.min_eq_left (show t ≤ 32 by omega), Nat.min_eq_left (show t ≤ 8 by omega)] at ih
      rw [Nat.min_eq_left hb, Nat.min_eq_left ha, Nat.add_mul t 1 (4*k),
        Nat.add_mul t 1 (20*k), Nat.one_mul, Nat.one_mul]
      omega
    · by_cases hb : t+1 ≤ 32
      · rw [if_neg ha, if_pos hb] at hs
        rw [Nat.min_eq_left (show t ≤ 32 by omega), Nat.min_eq_right (show 8 ≤ t by omega)] at ih
        rw [Nat.min_eq_left hb, Nat.min_eq_right (show 8 ≤ t+1 by omega),
          Nat.add_mul t 1 (4*k), Nat.one_mul]
        omega
      · rw [if_neg hb, if_neg ha] at hs
        rw [Nat.min_eq_right (show 32 ≤ t by omega), Nat.min_eq_right (show 8 ≤ t by omega)] at ih
        rw [Nat.min_eq_right (show 32 ≤ t+1 by omega), Nat.min_eq_right (show 8 ≤ t+1 by omega)]
        omega

theorem loss_upper (k : Nat) : 20*loss k ≤ 11*(k*k)+309*k := by
  have h := loss_prefix k (k-1)
  have h0 := Nat.mul_le_mul_right k (show k-1 ≤ k by omega)
  have h1 := Nat.mul_le_mul_right (4*k) (show min (k-1) 32 ≤ 32 by omega)
  have h2 := Nat.mul_le_mul_right (20*k) (show min (k-1) 8 ≤ 8 by omega)
  unfold loss
  omega

theorem familyLower {n S : Nat} (hn : 800 ≤ n)
    (hs : 2*(n/4*(n/4)) ≤ S + loss (n/4)) : n*n+12 < 12*S := by
  let k := n/4
  have hk : 200 ≤ k := by omega
  have h1 := Nat.mul_le_mul_right k hk
  have h2 := loss_upper k
  have h3 : n ≤ 4*k+3 := by omega
  have h4 := Nat.mul_le_mul h3 h3
  rw [Nat.add_mul, Nat.mul_add (4*k), Nat.mul_add 3, Nat.mul_left_comm (4*k) 4 k,
    Nat.mul_assoc 4 k k, Nat.mul_comm (4*k) 3] at h4
  change 2*(k*k) ≤ S + loss k at hs
  omega

end RookFamily

/- RookFamily.lean -/
/-!
An explicit lower-bound construction. Reverse the first 2k rows and leave
the rest fixed. Each coprime pair of odd numbers of the indicated sizes
produces a different primitive direction. Only 4k ≤ n is needed here.
-/

namespace RookSwap.Family

open RookSwap RookSwap.Gain

variable {n k : Nat}

def blocks (h : 4*k ≤ n) (x : Fin n) : Fin n :=
  ⟨if x.val < 2*k then 2*k - 1 - x.val else x.val, by
    have := x.isLt
    split <;> omega⟩

theorem blocks_legal (h : 4*k ≤ n) : isPerm (blocks h) := by
  intro i j hij
  have he := congrArg Fin.val hij
  apply Fin.ext
  simp only [blocks] at he
  split at he <;> split at he <;> omega

theorem odd_primitive {i j : Nat} (hij : i < j)
    (g : Nat.gcd (2*i+1) (2*j+1) = 1) :
    Nat.gcd (i+j+1) (j-i) = 1 := by
  have left := Nat.gcd_dvd_left (i+j+1) (j-i)
  have right := Nat.gcd_dvd_right (i+j+1) (j-i)
  have h₁ := Nat.dvd_sub left right
  have h₂ := Nat.dvd_add left right
  rw [show i+j+1-(j-i) = 2*i+1 by omega] at h₁
  rw [show i+j+1+(j-i) = 2*j+1 by omega] at h₂
  have d := Nat.dvd_gcd h₁ h₂
  rw [g] at d
  exact Nat.eq_one_of_dvd_one d

def encode (p : Nat × Nat) : Direction := (p.2-p.1, p.1+p.2+1)

def good (k : Nat) (p : Nat × Nat) : Prop :=
  p.1 < k ∧ k ≤ p.2 ∧ p.2 < 3*k ∧ Nat.gcd (2*p.1+1) (2*p.2+1) = 1

theorem encode_present (h : 4*k ≤ n) {p : Nat × Nat} (hp : good k p) :
    present (blocks h) (encode p) := by
  rcases p with ⟨i,j⟩
  change i < k ∧ k ≤ j ∧ j < 3*k ∧ Nat.gcd (2*i+1) (2*j+1) = 1 at hp
  obtain ⟨hi,hj,hjk,g⟩ := hp
  let x : Fin n := ⟨k-1-i, by omega⟩
  let z : Fin n := ⟨k+j, by omega⟩
  have xval : x.val = k-1-i := rfl
  have zval : z.val = k+j := rfl
  have xz : x ≠ z := by
    intro e
    rw [e] at xval
    omega
  have bx : (blocks h x).val = k+i := by
    simp only [blocks, if_pos (show x.val < 2*k by omega)]
    omega
  have bz : (blocks h z).val = k+j := by
    simp only [blocks, if_neg (show ¬ z.val < 2*k by omega)] <;> exact zval
  have gx : gap x.val z.val = i+j+1 := by unfold gap; omega
  have gy : gap (blocks h x).val (blocks h z).val = j-i := by
    unfold gap
    omega
  refine ⟨x, z, xz, ?_⟩
  unfold dir
  rw [gx, gy]
  have a : min (i+j+1) (j-i) = j-i := by omega
  have b : max (i+j+1) (j-i) = i+j+1 := by omega
  have c := odd_primitive (i := i) (j := j) (by omega) g
  simp [encode, normalize, a, b, c]

theorem encode_injective {p q : Nat × Nat} (_hp : good k p) (hq : good k q)
    (he : encode p = encode q) : p = q := by
  unfold good at hq
  have ha : p.2-p.1 = q.2-q.1 := congrArg Prod.fst he
  have hb : p.1+p.2+1 = q.1+q.2+1 := congrArg Prod.snd he
  apply Prod.ext <;> omega

theorem encoded_unique (ps : List (Nat × Nat)) (nd : ps.Nodup)
    (ok : ∀ p ∈ ps, good k p) : (ps.map encode).Nodup := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨hp, hps⟩ := List.nodup_cons.mp nd
    have tailOk : ∀ q ∈ ps, good k q :=
      fun q h => ok q (List.mem_cons.mpr (Or.inr h))
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hps tailOk⟩
    intro mem
    obtain ⟨q, hq, heq⟩ := List.mem_map.mp mem
    have eq := encode_injective (tailOk q hq) (ok p (by simp)) heq
    exact hp (eq ▸ hq)

theorem blocks_score (h : 4*k ≤ n) (ps : List (Nat × Nat)) (nd : ps.Nodup)
    (ok : ∀ p ∈ ps, good k p) : ps.length ≤ score (blocks h) := by
  have subset : ps.map encode ⊆ directions (blocks h) := by
    intro d hd
    obtain ⟨p, hp, eq⟩ := List.mem_map.mp hd
    rw [← eq, mem_directions]
    exact encode_present h (ok p hp)
  have hl := (encoded_unique ps nd ok).length_le_of_subset subset
  rw [List.length_map] at hl
  exact hl

theorem optimum_score {π : Fin n → Fin n} (opt : optimum π) (h : 4*k ≤ n)
    (ps : List (Nat × Nat)) (nd : ps.Nodup) (ok : ∀ p ∈ ps, good k p) :
    ps.length ≤ score π :=
  Nat.le_trans (blocks_score h ps nd ok) (opt.2 _ (blocks_legal h))

end RookSwap.Family

/- RookGoodList.lean -/
/-!
# Counting the coprime pairs for the block construction

For i < k and k ≤ j < 3k, if gcd(2i+1,2j+1) is not 1, the gcd itself
is one of the odd numbers 3,5,...,2k-1. Charging every such pair to
*all* its possible common odd divisors gives an upper bound on losses.
-/

namespace RookFamily
open RookBounds

private def coprimeCell (k i j : Nat) : Nat :=
  if Nat.gcd (2*i+1) (2*(k+j)+1) = 1 then 1 else 0

private def divisor (b : Nat) := 2*(b+1)+1

private def mark (a i b : Nat) : Nat :=
  if (2*(a+i)+1) % divisor b = 0 then 1 else 0

private def cellLoss (k i j b : Nat) := mark 0 i b * mark k j b

private theorem point_bound (k i j : Nat) (hi : i < k) :
    1 ≤ coprimeCell k i j + total (cellLoss k i j) (k-1) := by
  let g := Nat.gcd (2*i+1) (2*(k+j)+1)
  by_cases hg : g = 1
  · have e : coprimeCell k i j = 1 := if_pos hg
    omega
  have left : g ∣ 2*i+1 := Nat.gcd_dvd_left _ _
  have right : g ∣ 2*(k+j)+1 := Nat.gcd_dvd_right _ _
  have odd : g % 2 = 1 := by
    by_cases h : g%2 = 0
    · have hp : 2 ∣ 2*i+1 := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h) left
      have bad := Nat.mod_eq_zero_of_dvd hp
      omega
    · omega
  have small : g ≤ 2*i+1 := Nat.gcd_le_left _ (by omega)
  let b := g/2-1
  have val : divisor b = g := by unfold divisor; omega
  have hb : b < k-1 := by omega
  have hit : cellLoss k i j b = 1 := by
    simp [cellLoss, mark, val, Nat.mod_eq_zero_of_dvd left, Nat.mod_eq_zero_of_dvd right]
  have step := total_at (cellLoss k i j) hb
  omega

private theorem split_sum {f g h : Nat → Nat} (e : ∀ b, f b = g b + h b) (m : Nat) :
    total f m = total g m + total h m := by
  induction m with
  | zero => rfl
  | succ b ih =>
    rw [total_succ f b, total_succ g b, total_succ h b, e b]
    omega

private def row (k i : Nat) : Nat → List (Nat × Nat)
  | 0 => []
  | j+1 =>
      if Nat.gcd (2*i+1) (2*(k+j)+1) = 1 then (i,k+j) :: row k i j
      else row k i j

private theorem row_members (k i m : Nat) :
    (row k i m).Nodup ∧
    ∀ p ∈ row k i m,
      p.1 = i ∧ k ≤ p.2 ∧ p.2 < k+m ∧ Nat.gcd (2*p.1+1) (2*p.2+1) = 1 := by
  induction m with
  | zero => simp [row]
  | succ j ih =>
    obtain ⟨nd, spec⟩ := ih
    rw [row]
    split
    next h =>
      constructor
      · apply List.nodup_cons.mpr
        refine ⟨?_, nd⟩
        intro hm
        have bad : k+j < k+j := (spec _ hm).2.2.1
        exact Nat.lt_irrefl _ bad
      · intro p hp
        rcases List.mem_cons.mp hp with eq | hm
        · subst p
          exact ⟨rfl, by simp, by simp, h⟩
        · obtain ⟨e, a, b, c⟩ := spec p hm
          exact ⟨e, a, by omega, c⟩
    next =>
      refine ⟨nd, ?_⟩
      intro p hp
      obtain ⟨e, a, b, c⟩ := spec p hp
      exact ⟨e, a, by omega, c⟩

private def rowLoss (k i m b : Nat) := mark 0 i b * hits k m (divisor b)

private theorem row_bound (k i m : Nat) (hi : i < k) :
    m ≤ (row k i m).length + total (rowLoss k i m) (k-1) := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    have step : (row k i (j+1)).length = (row k i j).length + coprimeCell k i j := by
      by_cases h : Nat.gcd (2*i+1) (2*(k+j)+1) = 1 <;> simp [row, coprimeCell, h]
    have cost : total (rowLoss k i (j+1)) (k-1) =
        total (rowLoss k i j) (k-1) + total (cellLoss k i j) (k-1) := by
      apply split_sum
      intro b
      unfold rowLoss hits cellLoss
      rw [total_succ _ j, Nat.mul_add] <;> rfl
    have cell := point_bound k i j hi
    omega

private def grid (k : Nat) : Nat → List (Nat × Nat)
  | 0 => []
  | i+1 => row k i (2*k) ++ grid k i

private theorem nodup_join {xs ys : List (Nat × Nat)} (hx : xs.Nodup) (hy : ys.Nodup)
    (sep : ∀ p ∈ xs, p ∉ ys) : (xs ++ ys).Nodup := by
  induction xs with
  | nil => exact hy
  | cons x xs ih =>
    obtain ⟨out, tail⟩ := List.nodup_cons.mp hx
    rw [List.cons_append, List.nodup_cons]
    constructor
    · intro hm
      rcases List.mem_append.mp hm with hf | hg
      · exact out hf
      · exact sep x (by simp) hg
    · exact ih tail (fun p hp => sep p (List.mem_cons.mpr (Or.inr hp)))

private theorem grid_members (k m : Nat) :
    (grid k m).Nodup ∧
    ∀ p ∈ grid k m,
      p.1 < m ∧ k ≤ p.2 ∧ p.2 < 3*k ∧ Nat.gcd (2*p.1+1) (2*p.2+1) = 1 := by
  induction m with
  | zero => simp [grid]
  | succ i ih =>
    obtain ⟨ng, sg⟩ := ih
    obtain ⟨nr, sr⟩ := row_members k i (2*k)
    rw [grid]
    constructor
    · apply nodup_join nr ng
      intro p hp1 hp2
      have e := (sr p hp1).1
      have l := (sg p hp2).1
      omega
    · intro p hp
      rcases List.mem_append.mp hp with h | h
      · obtain ⟨e,a,b,c⟩ := sr p h
        exact ⟨by omega, a, by omega, c⟩
      · obtain ⟨e,a,b,c⟩ := sg p h
        exact ⟨by omega, a, b, c⟩

private def gridLoss (k m b : Nat) :=
  hits 0 m (divisor b) * hits k (2*k) (divisor b)

private theorem grid_bound (k m : Nat) (hm : m ≤ k) :
    m * (2*k) ≤ (grid k m).length + total (gridLoss k m) (k-1) := by
  induction m with
  | zero => simp
  | succ i ih =>
    have before := ih (by omega)
    have nextRow := row_bound k i (2*k) (by omega)
    have step : total (gridLoss k (i+1)) (k-1) =
        total (gridLoss k i) (k-1) + total (rowLoss k i (2*k)) (k-1) := by
      apply split_sum
      intro b
      unfold gridLoss rowLoss hits
      rw [total_succ _ i, Nat.add_mul] <;> rfl
    rw [grid, List.length_append, Nat.succ_mul]
    omega

theorem good_list (k : Nat) :
    ∃ l : List (Nat × Nat), l.Nodup ∧
      (∀ p ∈ l, p.1 < k ∧ k ≤ p.2 ∧ p.2 < 3*k ∧ Nat.gcd (2*p.1+1) (2*p.2+1) = 1) ∧
      2*(k*k) ≤ l.length + loss k := by
  obtain ⟨nd, spec⟩ := grid_members k k
  refine ⟨grid k k, nd, spec, ?_⟩
  rw [Nat.mul_left_comm 2 k k]
  exact grid_bound k k (Nat.le_refl _)

/-- Any optimum must beat the explicit quadratic benchmark. -/
theorem optimum_lower {n : Nat} {π : Fin n → Fin n} (hn : 800 ≤ n)
    (opt : RookSwap.Gain.optimum π) : n*n+12 < 12*RookSwap.Gain.score π := by
  obtain ⟨ps, nd, ok, count⟩ := good_list (n/4)
  have le := RookSwap.Family.optimum_score opt
    (show 4*(n/4) ≤ n by omega) ps nd ok
  exact familyLower hn (Nat.le_trans count (Nat.add_le_add_right le _))

#print axioms good_list
#print axioms optimum_lower

end RookFamily

/- RookDiagonal.lean -/
/-!
# Exclusion of the half-turn and transposition for all orders ≥ 9

For transposition, orient the board so a moved column closest to either
end is on the left. Swapping two moved rooks then yields the upper
bound on the number of moved indices. The score lower bounds contradict
that upper bound.
-/
namespace RookSwap.Diagonal

open RookBounds RookSwap.Gain RookSwap.Bridge RookSwap.Local

variable {n : Nat} {π : Fin n → Fin n}

private theorem small_half (hn : 9 ≤ n) (hi : n ≤ 53) (opt : optimum π) :
    halfCap phi n < score π := by
  rw [← score_eq π]
  exact RookWitnesses.opt_half hn hi ((list_optimal_iff π opt.1).mpr opt)

theorem half_excluded (hn : 9 ≤ n) (opt : optimum π)
    (hsymm : ∀ i, π (turn i) = turn (π i)) : False := by
  by_cases h : n ≤ 53
  · exact (Nat.not_lt.mpr (ScoreCaps.half_bound opt.1 hsymm)) (small_half hn h opt)
  · have large : 54 ≤ n := by omega
    exact halfImpossible RookIntervals.short_intervals large (half_swap opt large hsymm)

private theorem middle_lower (hn : 150 ≤ n) (opt : optimum π) (hi : n < 800) :
    scoreLimit n (cut n) < score π := by
  rw [← score_eq π]
  exact RookWitnesses.opt_cut hn (by omega) ((list_optimal_iff π opt.1).mpr opt)

private theorem nonempty (hn : 150 ≤ n) (opt : optimum π)
    (hinv : ∀ i, π (π i) = i) : 0 < (moved π).length := by
  have lower : 1 < score π := by
    by_cases h : n < 800
    · have hlt := middle_lower hn opt h
      unfold scoreLimit at hlt
      omega
    · have hlt := RookFamily.optimum_lower (by omega) opt
      omega
  have upper : score π ≤ scoreLimit n (moved π).length :=
    RookScore.score_bound (by omega) hinv
  by_cases h : (moved π).length = 0
  · simp [scoreLimit, h] at upper
    omega
  · omega

private theorem oriented (hn : 150 ≤ n) (opt : optimum π)
    (hinv : ∀ i, π (π i) = i) (u : Fin n) (hu : π u ≠ u)
    (support : ∀ i, π i ≠ i → u.val ≤ i.val ∧ i.val ≤ n-1-u.val) : False := by
  have even : (moved π).length % 2 = 0 := RookEven.moved_even hinv
  have pos := nonempty hn opt hinv
  have count := support_count π u.val (fun i hi => (support i hi).1)
  exact diagImpossible' RookIntervals.short_intervals hn
    (show n-1-u.val < n by omega) (by omega) even (by omega)
    (diagonal_swap opt (by omega) hinv u hu support)
    (RookScore.score_bound (by omega) hinv)
    (middle_lower hn opt) (fun h => RookFamily.optimum_lower h opt)

private def radius (i : Fin n) : Nat := min i.val (turn i).val

private theorem closest (xs : List (Fin n)) (h : 0 < xs.length) :
    ∃ u ∈ xs, ∀ i ∈ xs, radius u ≤ radius i := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    by_cases t : 0 < xs.length
    · obtain ⟨u,hu,best⟩ := ih t
      by_cases e : radius x ≤ radius u
      · refine ⟨x, by simp, ?_⟩
        intro i hi
        rcases List.mem_cons.mp hi with f | f
        · exact f.symm ▸ Nat.le_refl (radius x)
        · exact Nat.le_trans e (best i f)
      · refine ⟨u, List.mem_cons.mpr (Or.inr hu), ?_⟩
        intro i hi
        rcases List.mem_cons.mp hi with f | f
        · rw [f]
          omega
        · exact best i f
    · cases xs with
      | nil => exact ⟨x, by simp, by simp⟩
      | cons => simp at t

private def rotate (π : Fin n → Fin n) (i : Fin n) := turn (π (turn i))

private theorem rotated (opt : optimum π) (hinv : ∀ i, π (π i) = i) :
    optimum (rotate π) ∧ ∀ i, rotate π (rotate π i) = i := by
  have inv : ∀ i, rotate π (rotate π i) = i := by
    intro i
    simp only [rotate, turn_twice, hinv]
  have legal : isPerm (rotate π) := by
    intro i j h
    have e := congrArg (rotate π) h
    rw [inv i, inv j] at e
    exact e
  have sub : directions π ⊆ directions (rotate π) := by
    intro d hd
    obtain ⟨i,j,ne,eq⟩ := (mem_directions π d).mp hd
    have neq : turn i ≠ turn j := by
      intro e
      have f := congrArg turn e
      rw [turn_twice, turn_twice] at f
      exact ne f
    apply (mem_directions _ _).mpr
    refine ⟨turn i, turn j, neq, ?_⟩
    simp only [dir, rotate, turn_twice, gap_turn]
    exact eq
  have le : score π ≤ score (rotate π) := (nodup_distinct (raw π)).length_le_of_subset sub
  exact ⟨⟨legal, fun σ h => Nat.le_trans (opt.2 σ h) le⟩, inv⟩

private theorem large_excluded (hn : 150 ≤ n) (opt : optimum π)
    (hinv : ∀ i, π (π i) = i) : False := by
  obtain ⟨u, hu, best⟩ := closest (moved π) (nonempty hn opt hinv)
  have off : π u ≠ u := of_decide_eq_true (List.mem_filter.mp hu).2
  have least (i : Fin n) (h : π i ≠ i) : radius u ≤ radius i := by
    exact best i (List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true h⟩)
  by_cases left : u.val ≤ (turn u).val
  · apply oriented hn opt hinv u off
    intro i hi
    have h := least i hi
    simp only [radius, turn] at h left
    omega
  · obtain ⟨opt', hinv'⟩ := rotated opt hinv
    have off' : rotate π (turn u) ≠ turn u := by
      intro he
      have e := congrArg turn he
      simp only [rotate, turn_twice] at e
      exact off e
    apply oriented hn opt' hinv' (turn u) off'
    intro i hi
    have ne : π (turn i) ≠ turn i := by
      intro h
      exact hi ((congrArg turn h).trans (turn_twice i))
    have h := least (turn i) ne
    simp only [radius, turn_twice] at h
    simp only [turn] at h left ⊢
    omega

theorem excluded (hn : 9 ≤ n) (opt : optimum π)
    (hinv : ∀ i, π (π i) = i) : False := by
  by_cases h : n ≤ 149
  · have upper := ScoreCaps.diag_bound hinv
    have lower : diagCap phi n < score π := by
      by_cases t : n ≤ 53
      · exact Nat.lt_of_le_of_lt (diagCap_le_halfCap phi n) (small_half hn t opt)
      · rw [← score_eq π]
        exact RookWitnesses.opt_diag (by omega) h ((list_optimal_iff π opt.1).mpr opt)
    exact (Nat.not_lt.mpr upper) lower
  · exact large_excluded (by omega) opt hinv

#print axioms half_excluded
#print axioms excluded

end RookSwap.Diagonal

/- RookTheorem.lean -/
/-!
# Optimal rook placements have eight distinct images for every n ≥ 4
-/

namespace RookTheorem

open RookSmall RookSwap

/-- A legal maximizer exists at every order. -/
theorem optimum_exists (n : Nat) : ∃ p, Optimal n p := by
  have idBoard : Board n (List.range n) := List.Perm.refl _
  have hi := (maximum_le_iff n (maximum n)).mp (Nat.le_refl _)
  by_cases zero : maximum n = 0
  · exact ⟨List.range n, idBoard, fun z hz => by have := hi z hz; omega⟩
  · by_cases attained : ∃ p, Board n p ∧ score p = maximum n
    · obtain ⟨p, hp, eq⟩ := attained
      exact ⟨p, hp, fun z hz => by rw [eq]; exact hi z hz⟩
    · have smaller : maximum n ≤ maximum n - 1 := by
        apply (maximum_le_iff _ _).mpr
        intro z hz
        have ne : score z ≠ maximum n := fun e => attained ⟨z, hz, e⟩
        have := hi z hz
        omega
      omega

/-- The statement concerns each optimal placement, including all ties. -/
theorem asymmetric (n : Nat) (hn : 4 ≤ n) : AsymmetricOptima n := by
  by_cases hi : n ≤ 8
  · exact small_asymmetry n hn hi
  · have h : 9 ≤ n := by omega
    exact Images.large_asymmetry n h
      (fun _ opt symm => Diagonal.half_excluded h opt symm)
      (fun _ opt inv => Diagonal.excluded h opt inv)

/-- Each of the eight images is optimal and all eight are different. -/
theorem eight_images (n : Nat) (hn : 4 ≤ n) (p : List Nat) (hp : Optimal n p) :
    (images p).length = 8 ∧ (images p).Nodup ∧ ∀ q ∈ images p, Optimal n q :=
  ⟨rfl, asymmetric n hn p hp, fun _ hq => (Images.images_closed hp hq).1⟩

/-- Count all optimal placements. -/
abbrev A321532 (n : Nat) : Nat := (counts n).2.1

/-- Count optimal placements that are least among their eight images. -/
abbrev A321534 (n : Nat) : Nat := (counts n).2.2

/-- A321532(n) = 8 A321534(n) at every order n ≥ 4. -/
theorem count_relation (n : Nat) (hn : 4 ≤ n) : A321532 n = 8 * A321534 n :=
  Count.counts_eq n (asymmetric n hn)

/-- The quotient formula in the OEIS conjecture. -/
theorem oeis_A321534 (n : Nat) (hn : 4 ≤ n) : A321534 n = A321532 n / 8 := by
  have := count_relation n hn
  omega

#check eight_images
#check count_relation
#check oeis_A321534
#print axioms optimum_exists
#print axioms asymmetric
#print axioms eight_images
#print axioms count_relation
#print axioms oeis_A321534

end RookTheorem
