import Std

/-!
# Seven queens at a time, OEIS A309746 and A309669

A board is a set of cells in cube coordinates. A legal board meets each
queen line at most once. We count each distinct set, including its images
under rotation and reflection.

Lean 4.24.0 with the standard library. AI-assisted draft for independent review.
-/

namespace HexQueens

structure Cell where
  x : Int
  y : Int
  z : Int
  deriving DecidableEq, Repr

abbrev Board := Cell → Prop

/-- A hexagon of side n, including its boundary. -/
def inside (n : Nat) (p : Cell) : Prop :=
  p.x + p.y + p.z = 0 ∧
    1-(n : Int) ≤ p.x ∧ p.x < n ∧ 1-(n : Int) ≤ p.y ∧ p.y < n ∧
    1-(n : Int) ≤ p.z ∧ p.z < n

inductive Axis where
  | x | y | z | xy | yz | zx
  deriving DecidableEq

def line : Axis → Cell → Int
  | .x, p => p.x
  | .y, p => p.y
  | .z, p => p.z
  | .xy, p => p.x - p.y
  | .yz, p => p.y - p.z
  | .zx, p => p.z - p.x

/-- A legal placement of exactly 2n−1 queens. The list witnesses the size only. -/
structure Legal (n : Nat) (P : Board) : Prop where
  onBoard : ∀ p, P p → inside n p
  safe : ∀ (a : Axis) p q, P p → P q → line a p = line a q → p = q
  size : ∃ l : List Cell, l.Nodup ∧ l.length = 2*n-1 ∧ ∀ p, p ∈ l ↔ P p

theorem someQueen {n : Nat} {P : Board} (h : Legal n P) (hn : 1 ≤ n) : ∃ p, P p := by
  obtain ⟨l, _, len, mem⟩ := h.size
  obtain ⟨p,hp⟩ := List.length_pos_iff_exists_mem.mp (show 0 < l.length by omega)
  exact ⟨p,(mem p).mp hp⟩

/-! ## The two local patterns -/

/-- Index the seven dots by a digit. Reflect by exchanging x and y. -/
def dot (b : Bool) (i : Fin 7) : Cell :=
  let p : Cell := match i.val with
    | 0 => ⟨0,0,0⟩
    | 1 => ⟨1,2,-3⟩
    | 2 => ⟨2,-3,1⟩
    | 3 => ⟨3,-1,-2⟩
    | 4 => ⟨-3,1,2⟩
    | 5 => ⟨-2,3,-1⟩
    | _ => ⟨-1,-2,3⟩
  if b then ⟨p.y,p.x,p.z⟩ else p

private theorem dotBounds (b : Bool) (i : Fin 7) : inside 4 (dot b i) := by
  revert i b
  unfold inside
  decide +kernel

private theorem dotCross (b c : Bool) (i j : Fin 7)
    (hx : (dot b i).x % 7 = (dot c j).x % 7)
    (hy : (dot b i).y % 7 = (dot c j).y % 7) :
    (b = c ∧ i = j) ∨ (i = 0 ∧ j = 0) := by
  revert hy hx j i c b
  decide +kernel

def join (p q : Cell) : Cell := ⟨7*p.x + q.x, 7*p.y + q.y, 7*p.z + q.z⟩

theorem join_inside {n : Nat} {p : Cell} (hp : inside n p) (b : Bool) (i : Fin 7) :
    inside (7*n-3) (join p (dot b i)) := by
  have hq := dotBounds b i
  unfold inside at *
  simp only [join]
  omega

theorem line_join (a : Axis) (p q : Cell) : line a (join p q) = 7*line a p + line a q := by
  cases a <;> simp only [line, join] <;> omega

private theorem congr7 {r s x y : Int} (h : 7*r + x = 7*s + y) : x % 7 = y % 7 := by
  omega

theorem join_unique {b c : Bool} {i j : Fin 7} {p q : Cell}
    (e : join p (dot b i) = join q (dot c j)) :
    p = q ∧ i = j ∧ (b = c ∨ i = 0) := by
  have cross := dotCross b c i j (congr7 (congrArg Cell.x e)) (congr7 (congrArg Cell.y e))
  have canc : ∀ a : Cell, join p a = join q a → p = q := by
    cases p; cases q
    simp only [join, Cell.mk.injEq]
    intros
    omega
  rcases cross with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨canc _ e,rfl,.inl rfl⟩
  · have z : dot b 0 = dot c 0 := by cases b <;> cases c <;> rfl
    rw [z] at e
    exact ⟨canc _ e,rfl,.inr rfl⟩

abbrev Orientation := Cell → Bool

def replaceAll (P : Board) (f : Orientation) : Board :=
  fun x => ∃ p i, P p ∧ join p (dot (f p) i) = x

def expand (b : Bool) (P : Board) : Board := replaceAll P (fun _ => b)

-- A residue fixes the whole local label, even across different orientations.
-- Once the parent is known, its orientation fixes the digit as well.
set_option maxHeartbeats 2000000 in
private theorem same_digit (a : Axis) (u v : Bool) (i j : Fin 7)
    (e : line a (dot u i) % 7 = line a (dot v j) % 7) :
    line a (dot u i) = line a (dot v j) ∧ (u = v → i = j) := by
  revert e j i v u
  cases a <;> decide +kernel

private def cluster (f : Orientation) (p : Cell) :=
  List.ofFn (fun i => join p (dot (f p) i))

private theorem cluster_nodup (f : Orientation) (p : Cell) : (cluster f p).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [cluster, List.getElem_ofFn]
  exact fun e => Nat.ne_of_lt hij (congrArg Fin.val (join_unique e).2.1)

/-- Joining equal-sized lists multiplies their lengths. -/
theorem uniform_length {α β : Type} {xs : List α} {f : α → List β} {k : Nat}
    (h : ∀ x ∈ xs, (f x).length = k) : (xs.flatMap f).length = xs.length * k := by
  rw [List.length_flatMap, List.map_congr_left (g := fun _ => k) h,
    List.map_const', List.sum_replicate_nat]

/-- If a child determines its parent, distinct parents give disjoint lists. -/
theorem disjoint_families {α β : Type} {xs : List α} {f : α → List β}
    (nd : xs.Nodup) (each : ∀ p ∈ xs, (f p).Nodup)
    (decode : ∀ p ∈ xs, ∀ q ∈ xs, ∀ x ∈ f p, x ∈ f q → p = q) :
    (xs.flatMap f).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_flatMap]
  refine ⟨each, List.Pairwise.imp_of_mem ?_ nd⟩
  rintro p q hp hq ne x hx _ hy rfl
  exact ne (decode p hp q hq x hx hy)

/-- The seven dots at each parent may be reflected independently. -/
theorem replaceAll_legal {n : Nat} {P : Board} (h : Legal n P) (f : Orientation) :
    Legal (7*n-3) (replaceAll P f) := by
  constructor
  · rintro _ ⟨p,i,hp,rfl⟩
    exact join_inside (h.onBoard p hp) _ _
  · rintro a _ _ ⟨p,i,hp,rfl⟩ ⟨q,j,hq,rfl⟩ e
    rw [line_join, line_join] at e
    obtain ⟨label, digit⟩ := same_digit a (f p) (f q) i j (congr7 e)
    have pq := h.safe a p q hp hq (by omega)
    subst q
    rw [digit rfl]
  · obtain ⟨l,nd,len,mem⟩ := h.size
    refine ⟨l.flatMap (cluster f), ?_, ?_, ?_⟩
    · apply disjoint_families nd (fun p _ => cluster_nodup f p)
      intro p _ q _ x hx hy
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
      obtain ⟨j,e⟩ := List.mem_ofFn.mp hy
      exact (join_unique e).1.symm
    · rw [uniform_length (f := cluster f) (k := 7) (fun _ _ => List.length_ofFn)]
      omega
    · intro p
      simp only [List.mem_flatMap, cluster, List.mem_ofFn, mem, replaceAll]
      exact ⟨fun ⟨q,hq,i,e⟩ => ⟨q,i,hq,e⟩, fun ⟨q,i,hq,e⟩ => ⟨q,hq,i,e⟩⟩

theorem expand_legal {n : Nat} {P : Board} (h : Legal n P) (b : Bool) :
    Legal (7*n-3) (expand b P) :=
  replaceAll_legal h (fun _ => b)

private theorem recover_at (b : Bool) (P : Board) (p : Cell) (j : Fin 7) :
    expand b P (join p (dot b j)) ↔ P p := by
  constructor
  · rintro ⟨q,i,hq,e⟩
    exact (join_unique e).1 ▸ hq
  · exact fun hp => ⟨p,j,hp,rfl⟩

theorem recover (b : Bool) (P : Board) (p : Cell) :
    expand b P (join p (dot b 0)) ↔ P p := recover_at b P p 0

theorem expand_injective {P Q : Board} {b : Bool} (e : expand b P = expand b Q) :
    P = Q := by
  funext p
  apply propext
  rw [← recover b P p, e, recover]

theorem expand_disjoint {n : Nat} {P Q : Board} (h : Legal n P) (hn : 1 ≤ n) :
    expand false P ≠ expand true Q := by
  intro e
  obtain ⟨p,hp⟩ := someQueen h hn
  have hit : expand true Q (join p (dot false 1)) := e ▸ (show
      expand false P (join p (dot false 1)) from ⟨p,1,hp,rfl⟩)
  obtain ⟨q,i,_,he⟩ := hit
  rcases (join_unique he.symm).2.2 with ne | ne <;> contradiction

/-! ## Counting the actual subsets of the board -/

private def cube (n : Nat) : List Cell :=
  let coords := (List.range (2*n)).map (fun i : Nat => (i : Int) - n + 1)
  coords.flatMap fun x => coords.flatMap fun y => coords.map fun z => ⟨x,y,z⟩

private theorem inside_in_cube {n : Nat} {p : Cell} (h : inside n p) : p ∈ cube n := by
  let coords := (List.range (2*n)).map (fun i : Nat => (i : Int) - n + 1)
  have inRange : ∀ x : Int, 1-(n : Int) ≤ x → x < n → x ∈ coords := by
    intro x lo hi
    apply List.mem_map.mpr
    exact ⟨(x + n - 1).toNat, List.mem_range.mpr (by omega), by omega⟩
  exact List.mem_flatMap.mpr ⟨p.x, inRange p.x h.2.1 h.2.2.1, List.mem_flatMap.mpr
    ⟨p.y, inRange p.y h.2.2.2.1 h.2.2.2.2.1, List.mem_map.mpr
      ⟨p.z, inRange p.z h.2.2.2.2.2.1 h.2.2.2.2.2.2, rfl⟩⟩⟩

private def sublists {α : Type} : List α → List (List α)
  | [] => [[]]
  | x::xs => sublists xs ++ (sublists xs).map (x :: ·)

private theorem sublists_filter {α : Type} (l : List α) (f : α → Bool) :
    l.filter f ∈ sublists l := by
  induction l with
  | nil => simp [sublists]
  | cons x xs ih =>
    rw [sublists]
    cases h : f x with
    | false => simpa only [List.filter_cons, h, Bool.false_eq_true, ↓reduceIte] using
        (List.mem_append_left ((sublists xs).map (x :: ·)) ih)
    | true =>
      simp only [List.filter_cons, h, ↓reduceIte]
      exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,ih,rfl⟩))

open Classical in
noncomputable def distinct {α : Type} : List α → List α
  | [] => []
  | x::xs => if x ∈ xs then distinct xs else x :: distinct xs

theorem distinct_mem {α : Type} {x : α} {xs : List α} :
    x ∈ distinct xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [distinct]
  | cons y ys ih =>
    rw [distinct]
    split
    · rename_i hy
      rw [ih, List.mem_cons]
      exact ⟨Or.inr, fun h => h.elim (fun e => e.symm ▸ hy) id⟩
    · rw [List.mem_cons, ih, List.mem_cons]

theorem distinct_nodup {α : Type} (xs : List α) : (distinct xs).Nodup := by
  induction xs with
  | nil => simp [distinct]
  | cons x xs ih =>
    rw [distinct]
    split <;> simp_all only [List.nodup_cons, distinct_mem, not_false_eq_true, and_self]

/-- Move a duplicate-free subcollection to the front, retaining the leftovers. -/
theorem perm_remainder {α : Type} {xs ys : List α}
    (nd : xs.Nodup) (incl : ∀ x ∈ xs, x ∈ ys) : ∃ zs, ys.Perm (xs ++ zs) := by
  classical
  induction xs generalizing ys with
  | nil => exact ⟨ys, .refl _⟩
  | cons x xs ih =>
    obtain ⟨notin,rest⟩ := List.nodup_cons.mp nd
    have hx := incl x List.mem_cons_self
    obtain ⟨zs,hz⟩ := ih (ys := ys.erase x) rest (by
      intro y hy
      rw [List.mem_erase_of_ne (show y ≠ x from fun e => notin (e ▸ hy))]
      exact incl y (.tail _ hy))
    exact ⟨zs,(List.perm_cons_erase hx).trans (.cons x hz)⟩

theorem le_of_inclusion {α : Type} {xs ys : List α}
    (nd : xs.Nodup) (incl : ∀ x, x ∈ xs → x ∈ ys) : xs.length ≤ ys.length := by
  obtain ⟨zs,hz⟩ := perm_remainder nd incl
  rw [hz.length_eq, List.length_append]
  exact Nat.le_add_right _ _

open Classical in
noncomputable def boards (n : Nat) : List Board :=
  distinct (((sublists (cube n)).map (fun ps p => p ∈ ps)).filter
    (fun P => decide (Legal n P)))

theorem boards_nodup (n : Nat) : (boards n).Nodup := distinct_nodup _

theorem boards_mem {n : Nat} {P : Board} : P ∈ boards n ↔ Legal n P := by
  classical
  rw [boards, distinct_mem, List.mem_filter, decide_eq_true_eq]
  refine ⟨And.right, fun h => ⟨?_,h⟩⟩
  apply List.mem_map.mpr
  refine ⟨_, sublists_filter (cube n) (fun p => decide (P p)), ?_⟩
  funext p
  apply propext
  change p ∈ (cube n).filter _ ↔ _
  rw [List.mem_filter, decide_eq_true_eq]
  exact ⟨And.right, fun hp => ⟨inside_in_cube (h.onBoard p hp),hp⟩⟩

/-- Count every legal subset once. Symmetry-related copies may be distinct. -/
noncomputable def A (n : Nat) : Nat := (boards n).length

theorem nd_map_inj {α β : Type} {xs : List α} (d : xs.Nodup) (f : α → β)
    (inj : ∀ a b, a ∈ xs → b ∈ xs → f a = f b → a = b) : (xs.map f).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  exact List.Pairwise.imp_of_mem (fun {a b} ha hb h e => h (inj a b ha hb e)) d

/-- Each parent produces k children. If a child identifies its parent,
we may add these counts without counting any board twice. -/
theorem count_children {parents children : List Board} {k : Nat}
    (nd : parents.Nodup) (R : Board → Board → Prop)
    (unique : ∀ {P Q X}, R P X → R Q X → P = Q)
    (make : ∀ P ∈ parents, ∃ l : List Board, l.Nodup ∧ l.length = k ∧
      ∀ X ∈ l, X ∈ children ∧ R P X) : parents.length * k ≤ children.length := by
  classical
  let family P := if hp : P ∈ parents then (make P hp).choose else []
  have spec (P) (hp : P ∈ parents) : (family P).Nodup ∧ (family P).length = k ∧
      ∀ X ∈ family P, X ∈ children ∧ R P X := by
    simpa only [family, dif_pos hp] using (make P hp).choose_spec
  rw [← uniform_length (f := family) (fun P hp => (spec P hp).2.1)]
  apply le_of_inclusion
  · apply disjoint_families nd (fun P hp => (spec P hp).1)
    intro P hp Q hq X hx hy
    exact unique ((spec P hp).2.2 X hx).2 ((spec Q hq).2.2 X hy).2
  · intro X hx
    obtain ⟨P,hp,hx⟩ := List.mem_flatMap.mp hx
    exact ((spec P hp).2.2 X hx).1

/-- The two constructions produce twice as many distinct legal boards. -/
theorem doubling (n : Nat) (hn : 1 ≤ n) : 2 * A n ≤ A (7*n-3) := by
  rw [Nat.mul_comm]
  apply count_children (boards_nodup n) (fun P X => ∀ p, X (join p ⟨0,0,0⟩) ↔ P p)
  · intro P Q X hp hq
    exact funext fun p => propext ((hp p).symm.trans (hq p))
  · intro P hp
    have h := boards_mem.mp hp
    refine ⟨[expand false P, expand true P], by simp [expand_disjoint h hn], rfl, ?_⟩
    intro X hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨boards_mem.mpr (expand_legal h false), recover false P⟩
    · exact ⟨boards_mem.mpr (expand_legal h true), recover true P⟩

def origin : Cell := ⟨0,0,0⟩

theorem one : Legal 1 (fun p => p = origin) := by
  constructor
  · rintro p rfl; unfold inside origin; decide
  · rintro a p q rfl rfl _; rfl
  · exact ⟨[origin],by simp,rfl,fun p => List.mem_singleton⟩

theorem A_pos {n : Nat} : 0 < A n ↔ ∃ P, Legal n P := by
  simp only [A, List.length_pos_iff_exists_mem, boards_mem]

def side (k : Nat) := (7^k + 1)/2

theorem side_succ (k : Nat) : side (k+1) = 7*side k-3 := by
  have h : 7^k % 2 = 1 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Nat.pow_succ]; omega
  unfold side
  rw [Nat.pow_succ]
  omega

theorem growing (k : Nat) : k+1 ≤ side k := by
  induction k with
  | zero => exact Nat.le_refl 1
  | succ k ih => rw [side_succ]; omega

theorem powers_of_seven (k : Nat) : 2^k ≤ A ((7^k + 1)/2) := by
  change 2^k ≤ A (side k)
  induction k with
  | zero => exact A_pos.mpr ⟨_,one⟩
  | succ k ih =>
    rw [side_succ, Nat.pow_succ]
    have h := growing k
    exact Nat.le_trans (show 2^k * 2 ≤ 2 * A (side k) by omega)
      (doubling (side k) (by omega))

theorem infinitely_many (M : Nat) : ∃ n > M, 0 < A n :=
  ⟨side M, growing M, Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) (powers_of_seven M)⟩

/-! ## Reflecting individual rotation orbits -/

def cyc (p : Cell) : Cell := ⟨p.y,p.z,p.x⟩
def neg (p : Cell) : Cell := ⟨-p.x,-p.y,-p.z⟩
def swap (p : Cell) : Cell := ⟨p.y,p.x,p.z⟩

/-- A 120° rotation and a half-turn generate the rotations by 60°. -/
structure Symmetric (P : Board) : Prop where
  cycle : ∀ p, P p → P (cyc p)
  opposite : ∀ p, P p → P (neg p)

theorem expand_symmetric {P : Board} (h : Symmetric P) :
    Symmetric (expand false P) := by
  constructor
  · rintro _ ⟨p,i,hp,rfl⟩
    have inQ : ∀ i, ∃ j, dot false j = cyc (dot false i) := by decide +kernel
    obtain ⟨j,e⟩ := inQ i
    exact ⟨_,j,h.cycle p hp, by rw [e]; rfl⟩
  · rintro _ ⟨p,i,hp,rfl⟩
    have inQ : ∀ i, ∃ j, dot false j = neg (dot false i) := by decide +kernel
    obtain ⟨j,e⟩ := inQ i
    refine ⟨_,j,h.opposite p hp, ?_⟩
    rw [e]
    simp only [neg,join,Cell.mk.injEq]
    omega

/-- A key constant on an orbit and its mirror image. -/
def radius (p : Cell) : Int := max (max (max p.x (-p.x)) (max p.y (-p.y))) (max p.z (-p.z))

private theorem rad_neg (p : Cell) : radius (neg p) = radius p := by
  simp only [neg, radius]; omega

private theorem rad_cyc (p : Cell) : radius (cyc p) = radius p := by
  simp only [cyc, radius]; omega

private theorem rad_swap (p : Cell) : radius (swap p) = radius p := by
  simp only [swap, radius]; omega

private theorem swap_swap (p : Cell) : swap (swap p) = p := rfl

private theorem swapped_absent {n : Nat} {P : Board} (h : Legal n P) (s : Symmetric P)
    (p : Cell) (hp : P p) (ne : p ≠ origin) : ¬P (swap p) := by
  intro hs
  have he := h.safe .z p _ hp hs rfl
  have same : line .xy p = line .xy (neg p) := by
    have e := congrArg Cell.x he
    simp only [swap] at e
    simp only [line, neg]
    omega
  have e := h.safe _ _ _ hp (s.opposite p hp) same
  apply ne; cases p
  simp only [origin, neg, Cell.mk.injEq] at e ⊢
  omega

abbrev Choice := Int → Bool

def flip (f : Choice) (p : Cell) := if f (radius p) then swap p else p

def changed (f : Choice) (P : Board) : Board := fun q => ∃ p, P p ∧ flip f p = q

private theorem flip_flip (f : Choice) (p : Cell) : flip f (flip f p) = p := by
  cases e : f (radius p) <;> simp [flip, e, rad_swap, swap_swap]

private theorem flip_inj {f : Choice} {p q : Cell} (h : flip f p = flip f q) : p = q := by
  rw [← flip_flip f p, h, flip_flip]

theorem changed_mem (f : Choice) (P : Board) (p : Cell) : changed f P p ↔ P (flip f p) := by
  constructor
  · rintro ⟨q,hq,rfl⟩; rw [flip_flip]; exact hq
  · intro h; exact ⟨_,h,flip_flip _ _⟩

theorem changed_symmetric {P : Board} (h : Symmetric P) (f : Choice) :
    Symmetric (changed f P) := by
  constructor
  · intro p hp
    rw [changed_mem] at hp ⊢
    cases e : f (radius p) <;> simp only [flip, rad_cyc, e, Bool.false_eq_true,
      ↓reduceIte] at hp ⊢
    · exact h.cycle _ hp
    · exact h.cycle _ (h.cycle _ hp)
  · intro p hp
    rw [changed_mem] at hp ⊢
    cases e : f (radius p) <;> simp only [flip, rad_neg, e, Bool.false_eq_true,
      ↓reduceIte] at hp ⊢ <;> exact h.opposite _ hp

/-- On any of the six axes a reflected queen shares its label with one of
the rotations of the original queen. -/
private def shadow : Axis → Cell → Cell
  | .x, p => cyc p
  | .y, p => cyc (cyc p)
  | .z, p => p
  | .xy, p => neg p
  | .yz, p => neg (cyc p)
  | .zx, p => neg (cyc (cyc p))

private theorem shadow_line (a : Axis) (p : Cell) :
    line a (swap p) = line a (shadow a p) := by
  cases a <;> simp only [line, swap, shadow, neg, cyc] <;> omega

private theorem shadow_rad (a : Axis) (p : Cell) : radius (shadow a p) = radius p := by
  cases a <;> simp only [shadow, rad_neg, rad_cyc]

private theorem shadow_inj (a : Axis) {p q : Cell} (e : shadow a p = shadow a q) : p = q := by
  cases p; cases q; cases a <;> simp only [shadow, neg, cyc, Cell.mk.injEq] at e ⊢ <;> omega

private theorem shadow_mem {P : Board} (s : Symmetric P) (a : Axis) {p : Cell} (h : P p) :
    P (shadow a p) := by
  have h1 := s.cycle _ h
  have h2 := s.cycle _ h1
  cases a
  · exact h1
  · exact h2
  · exact h
  · exact s.opposite _ h
  · exact s.opposite _ h1
  · exact s.opposite _ h2

theorem changed_legal {n : Nat} {P : Board} (h : Legal n P) (s : Symmetric P)
    (f : Choice) : Legal n (changed f P) := by
  constructor
  · rintro _ ⟨p,hp,rfl⟩
    have mem := h.onBoard p hp
    unfold flip
    split
    · simp only [inside, swap] at mem ⊢; omega
    · exact mem
  · rintro a _ _ ⟨p,hp,rfl⟩ ⟨q,hq,rfl⟩ e
    cases ep : f (radius p) <;> cases eq : f (radius q) <;>
      simp only [flip, ep, eq, Bool.false_eq_true, ↓reduceIte, shadow_line] at e ⊢
    · exact h.safe _ _ _ hp hq e
    · have r := congrArg radius (h.safe _ _ _ hp (shadow_mem s a hq) e)
      rw [shadow_rad] at r
      rw [r,eq] at ep
      contradiction
    · have r := congrArg radius (h.safe _ _ _ (shadow_mem s a hp) hq e)
      rw [shadow_rad] at r
      rw [r,eq] at ep
      contradiction
    · rw [shadow_inj a (h.safe _ _ _ (shadow_mem s a hp) (shadow_mem s a hq) e)]
  · obtain ⟨l,nd,len,mem⟩ := h.size
    refine ⟨l.map (flip f), nd_map_inj nd _ (fun _ _ _ _ => flip_inj), ?_, ?_⟩
    · rw [List.length_map,len]
    · intro p; simp only [List.mem_map, mem, changed]

private theorem changed_ne {n : Nat} {P : Board} (h : Legal n P) (s : Symmetric P)
    {f g : Choice} (hit : ∃ p, P p ∧ p ≠ origin ∧ f (radius p) ≠ g (radius p)) :
    changed f P ≠ changed g P := by
  obtain ⟨p,hp,ne,diff⟩ := hit
  have other := swapped_absent h s p hp ne
  intro e
  have iff : P (flip f p) ↔ P (flip g p) := by rw [← changed_mem f P p, e, changed_mem]
  cases ef : f (radius p) <;> cases eg : g (radius p) <;>
    simp [flip, ef, eg, hp, other] at diff iff

/-! ## How many independent choices are available? -/

/-- A ring of fixed radius has six sides. Choose one side containing each cell. -/
private def slot (p : Cell) : Nat :=
  if p.x = radius p then 0 else
  if p.x = -radius p then 1 else
  if p.y = radius p then 2 else
  if p.y = -radius p then 3 else
  if p.z = radius p then 4 else 5

private theorem slot_lt (p : Cell) : slot p < 6 := by
  unfold slot
  repeat' split
  all_goals decide

private theorem slot_last (p : Cell) (h : slot p = 5) : p.z = -radius p := by
  unfold slot at h
  repeat' first | contradiction | split at h
  unfold radius at *
  omega

private theorem slot_spec (p : Cell) :
    (slot p = 0 ∧ p.x = radius p) ∨ (slot p = 1 ∧ p.x = -radius p) ∨
    (slot p = 2 ∧ p.y = radius p) ∨ (slot p = 3 ∧ p.y = -radius p) ∨
    (slot p = 4 ∧ p.z = radius p) ∨ (slot p = 5 ∧ p.z = -radius p) := by
  have last := slot_last p
  unfold slot at last ⊢
  repeat' split
  all_goals simp_all

private theorem slot_tie {p q : Cell} (e : radius p = radius q) (h : slot p = slot q) :
    p.x = q.x ∨ p.y = q.y ∨ p.z = q.z := by
  have hp := slot_spec p
  have hq := slot_spec q
  omega

private theorem ring_bound {n : Nat} {P : Board} (h : Legal n P) {l : List Cell}
    (nd : l.Nodup) (inc : ∀ p, p ∈ l → P p) (r : Int) :
    (l.filter (fun p => decide (radius p = r))).length ≤ 6 := by
  let test := fun p => decide (radius p = r)
  have d : ((l.filter test).map slot).Nodup := by
    apply nd_map_inj (nd.filter test)
    intro p q hp hq he
    have ⟨mp,rp⟩ := List.mem_filter.mp hp
    have ⟨mq,rq⟩ := List.mem_filter.mp hq
    have re : radius p = radius q :=
      (of_decide_eq_true rp).trans (of_decide_eq_true rq).symm
    rcases slot_tie re he with ex|ey|ez
    · exact h.safe .x _ _ (inc _ mp) (inc _ mq) ex
    · exact h.safe .y _ _ (inc _ mp) (inc _ mq) ey
    · exact h.safe .z _ _ (inc _ mp) (inc _ mq) ez
  have len := le_of_inclusion (ys := List.range 6) d (by
    intro s hs
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hs
    exact List.mem_range.mpr (slot_lt p))
  rw [List.length_map, List.length_range] at len
  exact len

def Disagree {α : Type} (l : List α) (f g : α → Bool) : Prop :=
  ∃ p, p ∈ l ∧ f p ≠ g p

/-- Cell orientations and ring reflections both require one independent bit per key. -/
theorem binary_choices {α : Type} [DecidableEq α] (l : List α) (d : l.Nodup) :
    ∃ fs : List (α → Bool), fs.length = 2^l.length ∧ fs.Pairwise (Disagree l) := by
  induction l with
  | nil => exact ⟨[fun _ => false], rfl, by simp⟩
  | cons p l ih =>
    obtain ⟨notin,nd⟩ := List.nodup_cons.mp d
    obtain ⟨fs,fl,fd⟩ := ih nd
    let put := fun (b : Bool) (f : α → Bool) (q : α) => if q = p then b else f q
    have side : ∀ b, (fs.map (put b)).Pairwise (Disagree (p :: l)) := by
      intro b
      apply List.Pairwise.map (put b) _ fd
      rintro f g ⟨q,hq,ne⟩
      have h : q ≠ p := fun e => notin (e ▸ hq)
      exact ⟨q,List.mem_cons.mpr (.inr hq),by simpa [put,h] using ne⟩
    refine ⟨fs.map (put false) ++ fs.map (put true), ?_, ?_⟩
    · rw [List.length_append,List.length_map,List.length_map,fl,List.length_cons,Nat.pow_succ]
      omega
    · refine List.pairwise_append.mpr ⟨side _,side _,?_⟩
      intro f hf g hg
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hf
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hg
      exact ⟨p,List.mem_cons_self,by simp [put]⟩

/-- Select t occupied rings, each containing a noncentral queen.
Removing a ring discards at most six queens. -/
private theorem select_rings {n : Nat} {P : Board} (h : Legal n P) {l : List Cell}
    (nd : l.Nodup) (inc : ∀ p, p ∈ l → P p) (t : Nat) (big : 6*t+1 ≤ l.length) :
    ∃ rs : List Int, rs.Nodup ∧ rs.length = t ∧
      ∀ r ∈ rs, ∃ p ∈ l, p ≠ origin ∧ radius p = r := by
  induction t generalizing l with
  | zero => exact ⟨[],by simp⟩
  | succ t ih =>
    have pick : ∃ p, p ∈ l ∧ p ≠ origin := by
      apply Classical.byContradiction
      intro none
      have le := le_of_inclusion (ys := [origin]) nd (fun p hp =>
        List.mem_singleton.mpr (Decidable.byContradiction (fun ne => none ⟨p,hp,ne⟩)))
      simp only [List.length_cons, List.length_nil] at le
      omega
    obtain ⟨p,hp,ne⟩ := pick
    let test := fun q => decide (radius q = radius p)
    let rem := l.filter (fun q => !(test q))
    have kept : ∀ q, q ∈ rem → q ∈ l ∧ radius q ≠ radius p := by
      intro q hq; simpa [rem, test] using hq
    have small := ring_bound h nd inc (radius p)
    have len : 6*t+1 ≤ rem.length := by
      change (l.filter test).length ≤ 6 at small
      have eq := List.length_eq_countP_add_countP test (l := l)
      simp only [List.countP_eq_length_filter, decide_not, Bool.decide_eq_true] at eq
      unfold rem
      omega
    obtain ⟨rs,rd,rl,rm⟩ := ih (nd.filter (fun q => !(test q)))
      (fun q hq => inc q (kept q hq).1) len
    refine ⟨radius p :: rs, List.nodup_cons.mpr ⟨?_,rd⟩, by rw [List.length_cons,rl], ?_⟩
    · intro hit
      obtain ⟨q,hq,_,eq⟩ := rm _ hit
      exact (kept q hq).2 eq
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨p,hp,ne,rfl⟩
      · obtain ⟨q,hq,other⟩ := rm _ hr
        exact ⟨q,(kept q hq).1,other⟩

/-- On a symmetric board large enough for t rings, at least 2^t distinct
symmetric boards result by independently reflecting entire rings. -/
theorem mirror_choices {n : Nat} {P : Board} (h : Legal n P) (s : Symmetric P)
    (t : Nat) (big : 6*t+1 ≤ 2*n-1) :
    ∃ l : List Board, l.Nodup ∧ l.length = 2^t ∧ ∀ Q, Q ∈ l →
      Legal n Q ∧ Symmetric Q ∧ ∃ f, Q = changed f P := by
  obtain ⟨ps,nd,len,mem⟩ := h.size
  obtain ⟨rs,rd,rl,rm⟩ := select_rings h nd (fun p hp => (mem _).mp hp) t (len.symm ▸ big)
  obtain ⟨fs,fl,fd⟩ := binary_choices rs rd
  refine ⟨fs.map (fun f => changed f P), ?_, by rw [List.length_map,fl,rl], ?_⟩
  · rw [List.nodup_iff_pairwise_ne]
    apply List.Pairwise.map _ _ fd
    rintro f g ⟨r,hr,diff⟩
    obtain ⟨p,hp,ne,rfl⟩ := rm r hr
    exact changed_ne h s ⟨p,(mem _).mp hp,ne,diff⟩
  · intro Q hQ
    obtain ⟨f,_,rfl⟩ := List.mem_map.mp hQ
    exact ⟨changed_legal h s f, changed_symmetric s f, f, rfl⟩

/-- A nonzero local dot in a specified residue class identifies a parent.
Look at both mirror images so the choices of rings do not matter. -/
theorem decode (P : Board) (f : Choice) (p : Cell) :
    let q := join p (dot false 1)
    let Q := changed f (expand false P)
    (Q q ∨ Q (swap q)) ↔ P p := by
  let q := join p (dot false 1)
  have present : expand false P q ↔ P p := recover_at false P p 1
  have absent : ¬ expand false P (swap q) := by
    rintro ⟨u,i,_,e⟩
    have alt : swap q = join (swap p) (dot true 1) := rfl
    rw [alt] at e
    rcases (join_unique e.symm).2.2 with he|he <;> contradiction
  change (changed f (expand false P) q ∨ changed f (expand false P) (swap q)) ↔ _
  rw [changed_mem, changed_mem]
  cases e : f (radius q) <;> simp [flip, e, rad_swap, swap_swap, absent, present]

theorem parent_unique {P Q : Board} {f g : Choice}
    (e : changed f (expand false P) = changed g (expand false Q)) : P = Q := by
  funext p
  apply propext
  have u := decode P f p
  rw [e] at u
  exact u.symm.trans (decode Q g p)

open Classical in
noncomputable def symmetricBoards (n : Nat) := (boards n).filter (fun p => decide (Symmetric p))

theorem symmetric_mem {n : Nat} {P : Board} :
    P ∈ symmetricBoards n ↔ Legal n P ∧ Symmetric P := by
  classical
  rw [symmetricBoards,List.mem_filter,boards_mem,decide_eq_true_eq]

/-- Number of legal placements invariant under rotation by 60 degrees. -/
noncomputable def S (n : Nat) := (symmetricBoards n).length

theorem S_le_A (n : Nat) : S n ≤ A n := by
  classical
  exact List.length_filter_le _ _

theorem rotation_growth (n t : Nat) (big : 6*t+1 ≤ 2*(7*n-3)-1) :
    S n * 2^t ≤ S (7*n-3) := by
  classical
  apply count_children ((boards_nodup n).filter (fun P => decide (Symmetric P)))
    (fun P X => ∃ f, X = changed f (expand false P))
  · rintro P Q _ ⟨f,rfl⟩ ⟨g,e⟩
    exact parent_unique e
  · intro P hp
    obtain ⟨h,s⟩ := symmetric_mem.mp hp
    obtain ⟨ps,nd,len,mem⟩ := mirror_choices (expand_legal h false) (expand_symmetric s) t big
    refine ⟨ps,nd,len,?_⟩
    intro X hx
    obtain ⟨leg,sym,choice⟩ := mem X hx
    exact ⟨symmetric_mem.mpr ⟨leg,sym⟩, choice⟩

def exponent (k : Nat) := (7^(k+1) - 7 - 6*k)/36

private theorem exponent_eq (k : Nat) : 7^(k+1) = 36*exponent k + 7 + 6*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold exponent
    rw [Nat.pow_succ 7 (k+1)]
    omega

theorem lower_symmetric (k : Nat) : 2^exponent k ≤ S (side k) := by
  induction k with
  | zero =>
    have sym : Symmetric (fun p => p = origin) := by
      constructor <;> rintro _ rfl <;> rfl
    exact List.length_pos_of_mem (symmetric_mem.mpr ⟨one,sym⟩)
  | succ k ih =>
    have pe := exponent_eq k
    have pn := exponent_eq (k+1)
    rw [Nat.pow_succ 7 (k+1)] at pn
    let t := exponent (k+1) - exponent k
    have exp : exponent (k+1) = exponent k + t := by unfold t; omega
    have big : 6*t+1 ≤ 2*(7*side k-3)-1 := by
      rw [← side_succ]
      unfold side t
      omega
    rw [exp,Nat.pow_add,side_succ]
    exact Nat.le_trans (Nat.mul_le_mul_right _ ih) (rotation_growth _ _ big)

/-- Exponential lower bound for OEIS A309746. -/
theorem exponential (k : Nat) :
    2^((7^(k+1)-7-6*k)/36) ≤ A ((7^k+1)/2) :=
  Nat.le_trans (lower_symmetric k) (S_le_A _)

theorem side25 : 512 ≤ S 25 := lower_symmetric 2

#print axioms expand_legal
#print axioms doubling
#print axioms infinitely_many
#print axioms mirror_choices
#print axioms rotation_growth
#print axioms exponential
#print axioms side25

end HexQueens
