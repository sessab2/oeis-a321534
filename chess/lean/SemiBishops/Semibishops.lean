import Std

/-!
# Semi-bishops and parity-preserving permutations

A formal bijection for OEIS A187235 and its extension to any piece count.
This AI-assisted proof is intended for independent review.
All indices start at zero. Relabeling the symbols by adding one preserves
the property that a permutation sends each symbol to one of the same parity.
The only dependency is the standard library of Lean 4.24.0.
-/

namespace Semibishops

/-- A concrete permutation on the first m natural numbers, extended by the
identity on larger numbers. The image has to preserve the parity of the input. -/
structure IsPerm (m : Nat) (p : Nat → Nat) : Prop where
  inj : Function.Injective p
  onto : Function.Surjective p
  fixed : ∀ i, m ≤ i → p i = i
  parity : ∀ i, p i % 2 = i % 2

/-- Connected components of the arrows i ↦ p i. For a permutation they
are precisely its disjoint cycles, including the singleton components. -/
inductive Together (p : Nat → Nat) : Nat → Nat → Prop
  | refl (i) : Together p i i
  | edge (i) : Together p i (p i)
  | symm {i j} : Together p i j → Together p j i
  | trans {i j l} : Together p i j → Together p j l → Together p i l

def First (p : Nat → Nat) (i : Nat) : Prop := ∀ j, Together p i j → i ≤ j

open scoped Classical in
noncomputable def cycles (m : Nat) (p : Nat → Nat) : Nat :=
  ((List.range m).filter fun i => decide (First p i)).length

/-- At stage i there are two options. Select the earlier symbol a i, or
use i itself to indicate a new singleton cycle. -/
structure Valid (m : Nat) (a : Nat → Nat) : Prop where
  bound : ∀ i, a i ≤ i
  parity : ∀ i, a i % 2 = i % 2
  fixed : ∀ i, m ≤ i → a i = i

def used (m : Nat) (a : Nat → Nat) : List Nat :=
  (List.range m).filter fun i => decide (a i < i)

@[simp] theorem mem_used {m i : Nat} {a : Nat → Nat} :
    i ∈ used m a ↔ i < m ∧ a i < i := by
  simp [used]

def exchange (m x i : Nat) : Nat :=
  if i = m then x else if i = x then m else i

@[simp] theorem exchange_m (m x : Nat) : exchange m x m = x := by simp [exchange]
@[simp] theorem exchange_x (m x : Nat) : exchange m x x = m := by
  by_cases h : x = m <;> simp [exchange, h]

@[simp] theorem exchange_twice (m x i : Nat) :
    exchange m x (exchange m x i) = i := by
  by_cases h : i = m
  · simp [h]
  by_cases e : i = x
  · simp [e]
  simp [exchange, h, e]

/-- Compose a permutation with the transposition of m and x on the right.
If m was fixed, the new arrows are x ↦ m ↦ p x. -/
def splice (m x : Nat) (p : Nat → Nat) (i : Nat) := p (exchange m x i)

@[simp] theorem splice_twice (m x : Nat) (p : Nat → Nat) :
    splice m x (splice m x p) = p := by
  funext i
  simp [splice]

theorem perm_splice {m n l x : Nat} {p : Nat → Nat}
    (hp : IsPerm n p) (he : x % 2 = m % 2)
    (hf : ∀ i, l ≤ i → splice m x p i = i) : IsPerm l (splice m x p) := by
  refine ⟨?_, ?_, hf, ?_⟩
  · intro i j eq
    have h : exchange m x i = exchange m x j := hp.inj eq
    simpa using congrArg (exchange m x) h
  · intro j
    obtain ⟨i,eq⟩ := hp.onto j
    exact ⟨exchange m x i, by simp [splice, eq]⟩
  · intro i
    rw [splice, hp.parity]
    unfold exchange
    split
    · omega
    split <;> omega

theorem insert_perm {m x : Nat} {p : Nat → Nat}
    (hp : IsPerm m p) (hx : x ≤ m) (he : x % 2 = m % 2) :
    IsPerm (m+1) (splice m x p) := by
  apply perm_splice hp he
  intro i hi
  have h : i ≠ m := by omega
  have e : i ≠ x := by omega
  simp [splice, exchange, h, e, hp.fixed i (by omega)]

theorem erase_perm {m x : Nat} {p : Nat → Nat}
    (hp : IsPerm (m+1) p) (h : p x = m) :
    x ≤ m ∧ x % 2 = m % 2 ∧ IsPerm m (splice m x p) := by
  have hx : x ≤ m := by
    by_cases q : m+1 ≤ x
    · have := hp.fixed x q
      omega
    omega
  have he : x % 2 = m % 2 := by rw [← hp.parity x, h]
  refine ⟨hx, he, perm_splice hp he ?_⟩
  intro i hi
  by_cases q : i = m
  · simp [splice, q, h]
  have e : i ≠ x := by omega
  simp [splice, exchange, q, e, hp.fixed i (by omega)]


variable {m x i j : Nat} {p a b : Nat → Nat}

theorem not_fixed_image (hp : IsPerm m p) (h : i ≠ m) : p i ≠ m := by
  intro eq
  exact h (hp.inj (eq.trans (hp.fixed m (Nat.le_refl _)).symm))

theorem expand (hp : IsPerm m p) (h : Together p i j) :
    Together (splice m x p) i j := by
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | edge i =>
    by_cases eq : i = m
    · subst i
      rw [hp.fixed m (by omega)]
      exact .refl _
    by_cases e : i = x
    · subst i
      have h1 := Together.edge (p := splice m x p) x
      have h2 := Together.edge (p := splice m x p) m
      rw [show splice m x p x = m by simp [splice, hp.fixed m (by omega)]] at h1
      rw [show splice m x p m = p x by simp [splice]] at h2
      exact h1.trans h2
    have l := Together.edge (p := splice m x p) i
    rwa [show splice m x p i = p i by simp [splice, exchange, eq, e]] at l

def collapse (m x i : Nat) := if i = m then x else i

theorem contract (hp : IsPerm m p) (hx : x < m)
    (h : Together (splice m x p) i j) :
    Together p (collapse m x i) (collapse m x j) := by
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | edge i =>
    by_cases eq : i = m
    · subst i
      simpa [collapse, splice, not_fixed_image hp (Nat.ne_of_lt hx)] using
        (show Together p x (p x) from .edge _)
    by_cases e : i = x
    · subst i
      simp [collapse, splice, hp.fixed m (by omega), eq]
      exact .refl _
    simp [collapse, splice, exchange, eq, e, not_fixed_image hp eq]
    exact .edge _

theorem first_old (hp : IsPerm m p) (hx : x ≤ m) (hi : i < m) :
    First (splice m x p) i ↔ First p i := by
  by_cases h : x = m
  · subst x
    have eq : splice m m p = p := by
      funext t
      by_cases e : t = m <;> simp [splice, exchange, e]
    rw [eq]
  constructor
  · exact fun u j hj => u j (expand hp hj)
  · intro u j hj
    by_cases e : j = m
    · omega
    apply u
    simpa [collapse, Nat.ne_of_lt hi, e] using contract hp (Nat.lt_of_le_of_ne hx h) hj

theorem first_fixed {n : Nat} (hp : IsPerm n p) (he : p m = m) : First p m := by
  have aux : ∀ i j, Together p i j → (i = m ↔ j = m) := by
    intro i j h
    induction h with
    | refl => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih ih' => exact ih.trans ih'
    | edge k =>
      exact ⟨fun h => h ▸ he, fun e => hp.inj (e.trans he.symm)⟩
  intro j hj
  exact Nat.le_of_eq ((aux _ _ hj).mp rfl).symm

theorem first_top (hp : IsPerm m p) (hx : x ≤ m) (he : x % 2 = m % 2) :
    First (splice m x p) m ↔ x = m := by
  constructor
  · intro u
    have hu := Together.edge (p := splice m x p) x
    rw [show splice m x p x = m by simp [splice, hp.fixed m (by omega)]] at hu
    exact Nat.le_antisymm hx (u x hu.symm)
  · intro e
    apply first_fixed (insert_perm hp hx he)
    simp [splice, e, hp.fixed m (by omega)]

theorem cycles_step (hp : IsPerm m p) (hx : x ≤ m) (he : x % 2 = m % 2) :
    cycles (m+1) (splice m x p) = cycles m p + (if x = m then 1 else 0) := by
  classical
  unfold cycles
  rw [List.range_succ, List.filter_append, List.length_append]
  congr 1
  · apply congrArg List.length
    apply List.filter_congr
    intro i hi
    exact decide_eq_decide.mpr (first_old hp hx (List.mem_range.mp hi))
  · simp [List.filter_cons, first_top hp hx he]
    split <;> rfl


/-- Execute the first m instructions. -/
def run (a : Nat → Nat) : Nat → Nat → Nat
  | 0 => id
  | j+1 => splice j (a j) (run a j)

theorem run_perm {l : Nat} (ha : Valid l a) (m : Nat) : IsPerm m (run a m) := by
  induction m with
  | zero =>
    exact ⟨fun _ _ h => h, fun i => ⟨i,rfl⟩, fun _ _ => rfl, fun _ => rfl⟩
  | succ j ih =>
    exact insert_perm ih (ha.bound j) (ha.parity j)

theorem used_step (a : Nat → Nat) (m : Nat) :
    (used (m+1) a).length = (used m a).length + if a m < m then 1 else 0 := by
  unfold used
  rw [List.range_succ, List.filter_append, List.length_append]
  by_cases h : a m < m <;> simp [h]

theorem accounting {l : Nat} (ha : Valid l a) (m : Nat) :
    cycles m (run a m) + (used m a).length = m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h := ha.bound m
    rw [run, cycles_step (run_perm ha m) h (ha.parity m), used_step]
    split <;> split <;> omega

theorem run_congr (h : ∀ i, i < m → a i = b i) : run a m = run b m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [run, run, h m (by omega), ih (fun i hi => h i (by omega))]

theorem run_injective_on {l : Nat} (ha : Valid l a) (hb : Valid l b)
    (h : run a m = run b m) : ∀ i, i < m → a i = b i := by
  induction m with
  | zero => omega
  | succ m ih =>
    have top : ∀ c, Valid l c → run c (m+1) (c m) = m := by
      intro c hc
      simp [run, splice, (run_perm hc m).fixed m (by omega)]
    have hm : a m = b m := by
      apply (run_perm hb (m+1)).inj
      rw [← h, top a ha, h, top b hb]
    have prev : run a m = run b m := by
      rw [run, run, hm] at h
      simpa using congrArg (splice m (b m)) h
    intro i hi
    by_cases e : i = m
    · exact e ▸ hm
    exact ih prev i (by omega)

theorem run_injective (ha : Valid m a) (hb : Valid m b) (h : run a m = run b m) :
    a = b := by
  funext i
  by_cases hi : i < m
  · exact run_injective_on ha hb h i hi
  rw [ha.fixed i (by omega), hb.fixed i (by omega)]

theorem run_surjective (hp : IsPerm m p) : ∃ a, Valid m a ∧ run a m = p := by
  induction m generalizing p with
  | zero =>
    exact ⟨id, ⟨fun _ => Nat.le_refl _, fun _ => rfl, fun _ _ => rfl⟩,
      funext fun i => (hp.fixed i (by omega)).symm⟩
  | succ m ih =>
    obtain ⟨x,u⟩ := hp.onto m
    obtain ⟨hx,he,hp'⟩ := erase_perm hp u
    obtain ⟨a,ha,eq⟩ := ih hp'
    let b := fun i => if i = m then x else a i
    have hb : Valid (m+1) b := by
      refine ⟨?_, ?_, ?_⟩
      · intro i
        have := ha.bound i
        unfold b
        split <;> omega
      · intro i
        have := ha.parity i
        unfold b
        split <;> omega
      · intro i hi
        simp [b, show i ≠ m by omega, ha.fixed i (by omega)]
    have low : run b m = run a m := by
      apply run_congr
      intro i hi
      simp [b, Nat.ne_of_lt hi]
    exact ⟨b, hb, by rw [run, low, eq, show b m = x by simp [b], splice_twice]⟩


/-! ## Turning instructions into squares -/

abbrev Square := Nat × Nat

def Inside (n : Nat) (q : Square) : Prop := q.1 < n ∧ q.2 < n

def diagonal (q : Square) : Nat := q.1 + q.2

/-- Each square receives the number of its diagonal in length order, starting
at symbol 2. Symbols 0 and 1 never have earlier symbols of the same parity. -/
def stage (n : Nat) (q : Square) : Nat :=
  if diagonal q < n then 2 * (diagonal q + 1) else 2 * (2*n - 1 - diagonal q) + 1

def prior (n : Nat) (q : Square) : Nat :=
  if diagonal q < n then 2*q.1 else 2*(n-1-q.2)+1

def cell (n i x : Nat) : Square :=
  if i % 2 = 0 then (x/2, i/2-1-x/2)
  else (n-i/2+x/2, n-1-x/2)

def Allowed (n i x : Nat) : Prop :=
  i < 2*n+1 ∧ x < i ∧ x % 2 = i % 2

variable {n : Nat} {q r : Square}

theorem pack (hq : Inside n q) :
    Allowed n (stage n q) (prior n q) ∧
    cell n (stage n q) (prior n q) = q := by
  rcases q with ⟨u,v⟩
  simp only [Inside, Allowed, cell, stage, prior, diagonal] at *
  split <;> split <;> simp only [Prod.mk.injEq] <;> omega

theorem unpack (h : Allowed n i x) :
    Inside n (cell n i x) ∧
    stage n (cell n i x) = i ∧ prior n (cell n i x) = x := by
  unfold Allowed at h
  unfold cell
  split <;> simp only [Inside, stage, prior, diagonal] <;> split <;> omega

theorem stage_iff (hq : Inside n q) (hr : Inside n r) : stage n q = stage n r ↔ diagonal q = diagonal r := by
  unfold Inside at hq hr
  unfold stage diagonal
  split <;> split <;> omega


/-- A board is a set of squares. A duplicate-free listing certifies the number
of pieces but is not part of the data of a board. -/
def Size (B : Square → Prop) (k : Nat) : Prop :=
  ∃ L : List Square, L.Nodup ∧ (∀ q, q ∈ L ↔ B q) ∧ L.length = k

structure Safe (n : Nat) (B : Square → Prop) : Prop where
  inside : ∀ q, B q → Inside n q
  clear : ∀ q r, B q → B r → diagonal q = diagonal r → q = r

/-- Placements are unordered sets of occupied squares. -/
def Board (n k : Nat) := {B : Square → Prop // Safe n B ∧ Size B k}
def Code (m k : Nat) := {a : Nat → Nat // Valid m a ∧ (used m a).length = k}
/-- Parity-preserving permutations with exactly c cycles. -/
def Permutations (m c : Nat) := {p : Nat → Nat // IsPerm m p ∧ cycles m p = c}

def squares (n : Nat) (a : Nat → Nat) : List Square :=
  (used (2*n+1) a).map fun i => cell n i (a i)

def occupied (n : Nat) (a : Nat → Nat) (q : Square) : Prop :=
  q ∈ squares n a

theorem permitted (ha : Valid (2*n+1) a) (hi : i ∈ used (2*n+1) a) :
    Allowed n i (a i) :=
  ⟨(mem_used.mp hi).1, (mem_used.mp hi).2, ha.parity i⟩

theorem squares_nodup (ha : Valid (2*n+1) a) : (squares n a).Nodup := by
  unfold squares List.Nodup
  apply List.pairwise_map.mpr
  have nodup : (used (2*n+1) a).Nodup :=
    List.nodup_range.filter _
  apply List.Pairwise.imp_of_mem _ nodup
  intro i j hi hj hne eq
  have v := (unpack (permitted ha hi)).2.1
  have w := (unpack (permitted ha hj)).2.1
  exact hne (v.symm.trans ((congrArg (stage n) eq).trans w))

theorem squares_safe (ha : Valid (2*n+1) a) : Safe n (occupied n a) := by
  constructor
  · intro q hq
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
    exact (unpack (permitted ha hi)).1
  · intro q r hq hr hd
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hr
    have v := unpack (permitted ha hi)
    have w := unpack (permitted ha hj)
    have h := (stage_iff v.1 w.1).mpr hd
    rw [v.2.1, w.2.1] at h
    rw [h]

theorem instructions_injective (ha : Valid (2*n+1) a) (hb : Valid (2*n+1) b)
    (eq : occupied n a = occupied n b) : a = b := by
  have one : ∀ f g, Valid (2*n+1) f → Valid (2*n+1) g →
      occupied n f = occupied n g → ∀ i, i < 2*n+1 → f i < i → f i = g i := by
    intro f g hf hg e i hi lt
    have ui : i ∈ used (2*n+1) f := mem_used.mpr ⟨hi, lt⟩
    have c : occupied n f (cell n i (f i)) := List.mem_map.mpr ⟨i, ui, rfl⟩
    rw [e] at c
    obtain ⟨j,hj,w⟩ := List.mem_map.mp c
    have d1 := (unpack (permitted hf ui)).2
    have d2 := (unpack (permitted hg hj)).2
    rw [w, d1.1, d1.2] at d2
    exact d2.2.trans (congrArg g d2.1.symm)
  funext i
  by_cases hi : i < 2*n+1
  · by_cases v : a i < i
    · exact one a b ha hb eq i hi v
    by_cases w : b i < i
    · exact (one b a hb ha eq.symm i hi w).symm
    have := ha.bound i
    have := hb.bound i
    omega
  rw [ha.fixed i (by omega), hb.fixed i (by omega)]

variable {B : Square → Prop}

theorem instructions_surjective (hB : Safe n B) :
    ∃ a, Valid (2*n+1) a ∧ occupied n a = B := by
  classical
  let selects := fun i q => B q ∧ stage n q = i
  let a := fun i => if h : ∃ q, selects i q then prior n (Classical.choose h) else i
  have spec : ∀ i, (a i = i ∧ ¬∃ q, selects i q) ∨
      ∃ q, B q ∧ stage n q = i ∧ prior n q = a i := by
    intro i
    unfold a
    split
    · rename_i h
      exact Or.inr ⟨Classical.choose h, (Classical.choose_spec h).1,
                      (Classical.choose_spec h).2, rfl⟩
    · rename_i h
      exact Or.inl ⟨rfl, h⟩
  have key : ∀ i, a i = i ∨ Allowed n i (a i) := by
    intro i
    rcases spec i with ⟨e,_⟩ | ⟨q, bq, e, f⟩
    · exact Or.inl e
    · right
      rw [← f, ← e]
      exact (pack (hB.inside _ bq)).1
  have hvalid : Valid (2*n+1) a := by
    constructor
    · intro i
      have := key i
      unfold Allowed at this
      omega
    · intro i
      have := key i
      unfold Allowed at this
      omega
    · intro i _
      have := key i
      unfold Allowed at this
      omega
  refine ⟨a, hvalid, ?_⟩
  funext q
  apply propext
  constructor
  · intro hq
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
    rcases spec i with ⟨e,_⟩ | ⟨r, br, e, f⟩
    · have := (mem_used.mp hi).2
      omega
    rw [← f, ← e, (pack (hB.inside _ br)).2]
    exact br
  · intro bq
    rcases spec (stage n q) with ⟨_,h⟩ | ⟨r, br, e, f⟩
    · exact False.elim (h ⟨q,bq,rfl⟩)
    have hq := hB.inside q bq
    have hr := hB.inside r br
    have er := hB.clear r q br bq ((stage_iff hr hq).mp e)
    subst r
    have v := pack hq
    apply List.mem_map.mpr
    refine ⟨stage n q, ?_, ?_⟩
    · exact mem_used.mpr ⟨v.1.1, by rw [← f]; exact v.1.2.1⟩
    · rw [← f]
      exact v.2


/-! ## Assembling the bijections -/

variable {k : Nat}

/-- Two finite sets have the same number of elements if there is a bijection. -/
def SameNumber (α β : Type) : Prop :=
  ∃ f : α → β, Function.Injective f ∧ Function.Surjective f

theorem sizes_agree {k' : Nat} (u : Size B k) (v : Size B k') : k = k' := by
  obtain ⟨l,nd,e,rfl⟩ := u
  obtain ⟨l',nd',e',rfl⟩ := v
  apply List.Perm.length_eq
  apply List.perm_iff_count.mpr
  intro q
  have eq := (e q).trans (e' q).symm
  rw [nd.count, nd'.count]
  by_cases h : q ∈ l'
  · rw [if_pos h, if_pos (eq.mpr h)]
  rw [if_neg h, if_neg (fun v => h (eq.mp v))]

theorem squares_size (ha : Valid (2*n+1) a) :
    Size (occupied n a) (used (2*n+1) a).length := by
  exact ⟨squares n a, squares_nodup ha, fun _ => Iff.rfl, List.length_map _⟩

def draw (c : Code (2*n+1) k) : Board n k :=
  ⟨occupied n c.val, squares_safe c.property.1, by
    have h := squares_size c.property.1
    rwa [c.property.2] at h⟩

theorem draw_injective : Function.Injective (@draw n k) := by
  intro a b h
  apply Subtype.ext
  exact instructions_injective a.property.1 b.property.1 (congrArg Subtype.val h)

theorem draw_surjective : Function.Surjective (@draw n k) := by
  intro B
  obtain ⟨a,ha,e⟩ := instructions_surjective B.property.1
  have h := squares_size ha
  rw [e] at h
  exact ⟨⟨a,ha,sizes_agree h B.property.2⟩, Subtype.ext e⟩

def arrange (c : Code m k) : Permutations m (m-k) :=
  ⟨run c.val m, run_perm c.property.1 m, by
    have h := accounting c.property.1 m
    rw [c.property.2] at h
    omega⟩

theorem arrange_injective : Function.Injective (@arrange m k) := by
  intro a b h
  apply Subtype.ext
  exact run_injective a.property.1 b.property.1 (congrArg Subtype.val h)

theorem arrange_surjective (bound : k ≤ m) : Function.Surjective (@arrange m k) := by
  intro p
  obtain ⟨a,ha,e⟩ := run_surjective p.property.1
  have h := accounting ha m
  rw [e, p.property.2] at h
  have hk : (used m a).length = k := by omega
  exact ⟨⟨a,ha,hk⟩, Subtype.ext e⟩

/-- Choose the unique code of a placement, then build the encoded permutation. -/
noncomputable def toPermutation (B : Board n k) :
    Permutations (2*n+1) (2*n+1-k) :=
  arrange (Classical.choose (draw_surjective B))

theorem toPermutation_injective : Function.Injective (@toPermutation n k) := by
  intro b c h
  have e := arrange_injective h
  exact (Classical.choose_spec (draw_surjective b)).symm.trans
    ((congrArg draw e).trans (Classical.choose_spec (draw_surjective c)))

theorem toPermutation_surjective (bound : k ≤ 2*n+1) :
    Function.Surjective (@toPermutation n k) := by
  intro p
  obtain ⟨a,ha⟩ := arrange_surjective bound p
  refine ⟨draw a, ?_⟩
  unfold toPermutation
  have eq := draw_injective (Classical.choose_spec (draw_surjective (draw a)))
  rw [eq, ha]

/-- For any k in the board's possible range, nonattacking semi-bishop placements
correspond one-to-one with parity-preserving permutations with 2n+1-k cycles. -/
theorem placements_and_cycles (n k : Nat) (h : k ≤ 2*n-1) :
    SameNumber (Board n k) (Permutations (2*n+1) (2*n+1-k)) :=
  ⟨toPermutation, toPermutation_injective, toPermutation_surjective (by omega)⟩

/-- Peter Luschny's conjecture in OEIS A187235. -/
theorem oeis_A187235 (n : Nat) :
    SameNumber (Board n n) (Permutations (2*n+1) (n+1)) := by
  have h := placements_and_cycles n n (by omega)
  rwa [show 2*n+1-n=n+1 by omega] at h

#print axioms placements_and_cycles
#print axioms oeis_A187235


/-! ## Exact cardinalities

The code count has a two-term recurrence. We certify its output by constructing
duplicate-free finite lists containing every code, every board, and every
parity-preserving permutation with the specified cycle count.
-/

def choices (m : Nat) := (List.range (m/2)).map (fun i => m%2 + 2*i)

theorem choices_spec : x ∈ choices m ↔ x < m ∧ x%2 = m%2 := by
  simp only [choices, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i,hi,e⟩
    omega
  · intro h
    exact ⟨x/2, by omega, by omega⟩

theorem choices_nodup (m : Nat) : (choices m).Nodup := by
  exact List.nodup_range.map _ (fun i j h e => by omega)

def setAt (m x : Nat) (a : Nat → Nat) (i : Nat) := if i = m then x else a i

theorem setAt_used (a : Nat → Nat) (m x : Nat) :
    (used m (setAt m x a)) = used m a := by
  apply List.filter_congr
  intro i hi
  have := List.mem_range.mp hi
  simp [setAt, Nat.ne_of_lt this]

theorem clearLast (ha : Valid (m+1) a) : Valid m (setAt m m a) := by
  constructor
  · intro i
    unfold setAt
    split
    · omega
    exact ha.bound i
  · intro i
    unfold setAt
    split
    · omega
    exact ha.parity i
  · intro i hi
    unfold setAt
    split
    · omega
    exact ha.fixed _ (by omega)

theorem addLast (ha : Valid m a) (hx : x ∈ choices m) :
    Valid (m+1) (setAt m x a) := by
  have he := choices_spec.mp hx
  constructor
  · intro i
    unfold setAt
    split
    · omega
    exact ha.bound i
  · intro i
    unfold setAt
    split
    · omega
    exact ha.parity i
  · intro i hi
    simp [setAt, ha.fixed i (by omega), show i ≠ m by omega]

def codes : Nat → Nat → List (Nat → Nat)
  | 0, 0 => [id]
  | 0, _+1 => []
  | m+1, 0 => codes m 0
  | m+1, k+1 => codes m (k+1) ++
      (choices m).flatMap (fun x => (codes m k).map (setAt m x))

theorem codes_spec : a ∈ codes m k ↔ Valid m a ∧ (used m a).length = k := by
  induction m generalizing a k with
  | zero =>
    cases k with
    | zero =>
      constructor
      · intro h
        have e : a = id := by simpa [codes] using h
        subst a
        exact ⟨⟨fun _ => Nat.le_refl _, fun _ => rfl, fun _ _ => rfl⟩, rfl⟩
      · intro h
        have e : a = id := funext fun i => h.1.fixed i (by omega)
        simp [codes, e]
    | succ k => simp [codes, used]
  | succ m ih =>
    have unchanged : Valid m a ↔ Valid (m+1) a ∧ a m = m := by
      constructor
      · intro v
        exact ⟨⟨v.bound, v.parity, fun i hi => v.fixed i (by omega)⟩, v.fixed m (by omega)⟩
      · rintro ⟨v,e⟩
        exact ⟨v.bound, v.parity, fun i hi => by
          by_cases q : i = m
          · rwa [q]
          exact v.fixed _ (by omega)⟩
    cases k with
    | zero =>
      rw [codes, ih, unchanged, used_step]
      constructor
      · rintro ⟨⟨v,e⟩,j⟩
        exact ⟨v, by simp [e, j]⟩
      · rintro ⟨v,j⟩
        have h := v.bound m
        exact ⟨⟨v, by split at j <;> omega⟩, by omega⟩
    | succ k =>
      rw [codes, List.mem_append, ih, unchanged, List.mem_flatMap, used_step]
      constructor
      · rintro (⟨⟨v,e⟩,j⟩ | ⟨x, hx, b⟩)
        · exact ⟨v, by simp [e, j]⟩
        · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp b
          obtain ⟨v,j⟩ := ih.mp hc
          exact ⟨addLast v hx, by rw [setAt_used]; simp [j, setAt, (choices_spec.mp hx).1]⟩
      · rintro ⟨v,j⟩
        by_cases e : a m = m
        · exact Or.inl ⟨⟨v,e⟩, by simpa [e] using j⟩
        have h := v.bound m
        have lt : a m < m := by omega
        refine Or.inr ⟨a m, choices_spec.mpr ⟨lt, v.parity _⟩,
          List.mem_map.mpr ⟨setAt m m a, ih.mpr ⟨clearLast v, ?_⟩, ?_⟩⟩
        · rw [setAt_used]
          simpa [lt] using j
        · funext i
          by_cases em : i = m <;> simp [setAt, em]


theorem codes_nodup (m k : Nat) : (codes m k).Nodup := by
  induction m generalizing k with
  | zero => cases k <;> simp [codes]
  | succ m ih =>
    cases k with
    | zero => exact ih 0
    | succ k =>
      rw [codes]
      apply List.pairwise_append.mpr
      refine ⟨ih _, List.pairwise_flatMap.mpr ⟨?_,?_⟩, ?_⟩
      · intro x _
        apply List.pairwise_map.mpr
        apply List.Pairwise.imp_of_mem _ (ih k)
        intro a b ha hb ne eq
        apply ne
        funext i
        by_cases e : i = m
        · rw [e, (codes_spec.mp ha).1.fixed m (by omega), (codes_spec.mp hb).1.fixed m (by omega)]
        simpa [setAt, e] using congrFun eq i
      · apply List.Pairwise.imp _ (choices_nodup m)
        intro x y hxy f hf g hg
        obtain ⟨a,_,rfl⟩ := List.mem_map.mp hf
        obtain ⟨b,_,rfl⟩ := List.mem_map.mp hg
        intro eq
        apply hxy
        simpa [setAt] using congrFun eq m
      · intro a ha b hb
        obtain ⟨x,hx,hh⟩ := List.mem_flatMap.mp hb
        obtain ⟨c,_,rfl⟩ := List.mem_map.mp hh
        intro eq
        have e := congrFun eq m
        have u := (choices_spec.mp hx).1
        simp only [setAt, if_true, (codes_spec.mp ha).1.fixed m (by omega)] at e
        omega

/-- Count instructions by whether the last step creates a singleton. -/
def count : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _+1 => 0
  | m+1, 0 => count m 0
  | m+1, k+1 => count m (k+1) + (m/2) * count m k

theorem codes_length (m k : Nat) : (codes m k).length = count m k := by
  induction m generalizing k with
  | zero => cases k <;> rfl
  | succ m ih =>
    cases k with
    | zero => exact ih 0
    | succ k =>
      have h : ∀ T : List Nat, (T.flatMap
          (fun x => (codes m k).map (setAt m x))).length = T.length * count m k := by
        intro t
        induction t with
        | nil => simp
        | cons x xs hyp =>
          simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_map,
                     hyp, ih, Nat.add_mul, Nat.one_mul]
          omega
      rw [codes, List.length_append, h, count, ih]
      simp [choices]

/-- A finite type has u elements when it admits a complete duplicate-free
enumeration of length u. -/
def Cardinal (α : Type) (u : Nat) : Prop :=
  ∃ L : List α, L.Nodup ∧ (∀ x, x ∈ L) ∧ L.length = u

theorem cardinal_map {α β : Type} {u : Nat} {f : α → β}
    (h : Cardinal α u) (hi : Function.Injective f) (hs : Function.Surjective f) :
    Cardinal β u := by
  obtain ⟨xs,nd,all,hx⟩ := h
  refine ⟨xs.map f, nd.map f (fun _ _ hne e => hne (hi e)), ?_, by simpa using hx⟩
  intro y
  obtain ⟨x,e⟩ := hs y
  exact List.mem_map.mpr ⟨x,all x,e⟩

theorem code_count (m k : Nat) : Cardinal (Code m k) (count m k) := by
  let ls := codes m k
  let tag : {a // a ∈ ls} → Code m k := fun a => ⟨a.val, codes_spec.mp a.property⟩
  refine ⟨ls.attach.map tag, ?_, ?_, ?_⟩
  · have val : (ls.attach.map tag).map Subtype.val = ls := by
      rw [List.map_map]
      exact (List.attach_map_val (l:=ls) (f:=id)).trans (List.map_id ls)
    apply List.Pairwise.of_map (S:=Ne) Subtype.val (fun _ _ h e => h (congrArg Subtype.val e))
    rw [val]
    exact codes_nodup m k
  · intro c
    let d : {a // a ∈ ls} := ⟨c.val, codes_spec.mpr c.property⟩
    exact List.mem_map.mpr ⟨d,List.mem_attach ls d,rfl⟩
  · rw [List.length_map, List.length_attach]
    exact codes_length m k

theorem count_all (n k : Nat) (h : k ≤ 2*n-1) :
    Cardinal (Board n k) (count (2*n+1) k) ∧
    Cardinal (Permutations (2*n+1) (2*n+1-k)) (count (2*n+1) k) := by
  have c := code_count (2*n+1) k
  exact ⟨cardinal_map c draw_injective draw_surjective,
         cardinal_map c arrange_injective (arrange_surjective (by omega))⟩

/-- A187235 expressed via the verified recurrence. -/
def sequence (n : Nat) := count (2*n+1) n

theorem oeis_count (n : Nat) :
    Cardinal (Board n n) (sequence n) ∧
    Cardinal (Permutations (2*n+1) (n+1)) (sequence n) := by
  have h := count_all n n (by omega)
  rw [show 2*n+1-n=n+1 by omega] at h
  exact h

#print axioms count_all
#print axioms oeis_count

/-! ## Efficient evaluation

Keep only a single row of counts for the first w+1 piece counts. This
avoids enumerating permutations or repeatedly solving the same subproblems.
-/

def lookup (v : List Nat) (i : Nat) := (v[i]?).getD 0

def next (m : Nat) (v : List Nat) : Nat → Nat
  | 0 => lookup v 0
  | j+1 => lookup v (j+1) + (m/2) * lookup v j

def row (w : Nat) : Nat → List Nat
  | 0 => [1]
  | j+1 =>
    let v := row w j
    (List.range (w+1)).map (next j v)

theorem row_eq (m w k : Nat) (h : k ≤ w) : lookup (row w m) k = count m k := by
  induction m generalizing k with
  | zero => cases k <;> rfl
  | succ m ih =>
    have hw : k < w+1 := by omega
    have step : lookup (row w (m+1)) k = next m (row w m) k := by
      simp [lookup, row, List.getElem?_range hw]
    rw [step]
    cases k with
    | zero => exact ih 0 h
    | succ k => rw [next, count, ih _ h, ih k (by omega)]

def evalA187235 (n : Nat) := lookup (row n (2*n+1)) n

theorem eval_correct (n : Nat) :
    Cardinal (Board n n) (evalA187235 n) ∧
    Cardinal (Permutations (2*n+1) (n+1)) (evalA187235 n) := by
  rw [evalA187235, row_eq _ _ _ (Nat.le_refl _)]
  exact oeis_count n

#print axioms eval_correct
end Semibishops
