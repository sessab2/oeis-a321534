import Std

/-!
Counting self-avoiding lattice walks by their bounding boxes.

Paths are stored in reverse order. The last entry is the start, so each
extension is a single cons. Directions are displacements of the next square
relative to the current square. Coordinates on an n by n board run from 0 to n−1.
-/
namespace Walks

abbrev Pt := Int × Int
abbrev Path := List Pt

def add (u v : Pt) : Pt := (u.1 + v.1, u.2 + v.2)
def origin : Pt := (0, 0)

def extend (dirs : List Pt) (p : Path) : List Path :=
  let q := p.headD origin
  (dirs.filter fun d => !(p.contains (add q d))).map fun d => add q d :: p

/-- A path with zero moves has one square. -/
def shapes (dirs : List Pt) : Nat → List Path
  | 0 => [[origin]]
  | k+1 => (shapes dirs k).flatMap (extend dirs)

/-- Extremes include the origin, which belongs to every shape. -/
def lo (f : Pt → Int) : Path → Int
  | [] => 0
  | x :: p => min (f x) (lo f p)

def hi (f : Pt → Int) : Path → Int
  | [] => 0
  | x :: p => max (f x) (hi f p)

def span (f : Pt → Int) (p : Path) := (hi f p - lo f p).toNat
def width (p : Path) : Nat := span Prod.fst p
def height (p : Path) : Nat := span Prod.snd p
def weight (n : Nat) (p : Path) : Nat := (n - width p) * (n - height p)
def count (dirs : List Pt) (steps n : Nat) : Nat :=
  ((shapes dirs steps).map (weight n)).sum

/-- The direct rule for legal paths, with a prescribed starting square.
Every move must belong to the direction list and land on a new square. -/
inductive Walk (dirs : List Pt) (start : Pt) : Nat → Path → Prop where
  | single : Walk dirs start 0 [start]
  | step {k p d} : Walk dirs start k p → d ∈ dirs →
      add (p.headD origin) d ∉ p →
      Walk dirs start (k+1) (add (p.headD origin) d :: p)

variable {ds : List Pt} {k n : Nat} {p q : Path} {a b : Pt}

theorem Walk.last (h : Walk ds a k p) : p.getLast? = some a := by
  induction h with
  | single => rfl
  | step _ _ _ ih => rw [List.getLast?_cons, ih]; rfl

theorem Walk.nodup (h : Walk ds a k p) : p.Nodup := by
  induction h with
  | single => simp
  | step _ _ fresh ih => exact List.nodup_cons.mpr ⟨fresh, ih⟩

theorem Walk.length (h : Walk ds a k p) : p.length = k+1 := by
  induction h with
  | single => rfl
  | step _ _ _ ih => simp [ih]

theorem mem_extend : q ∈ extend ds p ↔
    ∃ d ∈ ds, add (p.headD origin) d ∉ p ∧ add (p.headD origin) d :: p = q := by
  simp [extend, List.mem_map, List.mem_filter, and_assoc]

theorem mem_shapes : p ∈ shapes ds k ↔ Walk ds origin k p := by
  constructor
  · induction k generalizing p with
    | zero =>
      intro h
      have hp : p = [origin] := by simpa [shapes] using h
      subst p
      exact .single
    | succ k ih =>
      rw [shapes, List.mem_flatMap]
      rintro ⟨q, hq, he⟩
      obtain ⟨d, hd, fresh, rfl⟩ := mem_extend.mp he
      exact .step (ih hq) hd fresh
  · intro h
    induction h with
    | single => simp [shapes]
    | @step k q d _ hd fresh ih =>
      rw [shapes, List.mem_flatMap]
      exact ⟨q, ih, mem_extend.mpr ⟨d, hd, fresh, rfl⟩⟩

private theorem map_unique {α β : Type} {xs : List α} (h : xs.Nodup)
    (f : α → β) (inj : ∀ x y, f x = f y → x = y) : (xs.map f).Nodup := by
  apply List.pairwise_map.mpr
  exact List.Pairwise.imp (fun ne eq => ne (inj _ _ eq)) h

private theorem bind_unique {α β : Type} {xs : List α} (h : xs.Nodup)
    (f : α → List β) (each : ∀ x ∈ xs, (f x).Nodup)
    (inj : ∀ x ∈ xs, ∀ y ∈ xs, ∀ z ∈ f x, z ∈ f y → x = y) :
    (xs.flatMap f).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨each, List.Pairwise.imp_of_mem ?_ h⟩
  intro x y hx hy ne z hz w hw eq
  subst w
  exact ne (inj x hx y hy z hz hw)

theorem shapes_unique (h : ds.Nodup) : (shapes ds k).Nodup := by
  induction k with
  | zero => simp [shapes]
  | succ k ih =>
    rw [shapes]
    apply bind_unique ih
    · intro p _
      apply map_unique (List.Pairwise.filter _ h)
      intro x y e
      simp [add, Prod.ext_iff] at e ⊢
      omega
    · intro x _ y _ z hx hy
      obtain ⟨_, _, _, rfl⟩ := mem_extend.mp hx
      obtain ⟨_, _, _, eq⟩ := mem_extend.mp hy
      exact (List.cons.inj eq).2.symm

def shift (a : Pt) (p : Path) : Path := p.map (add a)
def neg (a : Pt) : Pt := (-a.1, -a.2)

@[simp] theorem add_origin (a : Pt) : add a origin = a := by simp [add, origin]
@[simp] theorem inverse_left (a : Pt) : add (neg a) a = origin := by simp [neg, add, origin]; omega

@[simp] theorem unshift (a : Pt) (p : Path) : shift (neg a) (shift a p) = p := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    simp only [shift, List.map_cons] at *
    rw [ih]
    simp [add, neg, Prod.ext_iff]
    omega

@[simp] theorem reshift (a : Pt) (p : Path) : shift a (shift (neg a) p) = p := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    simp only [shift, List.map_cons] at *
    rw [ih]
    simp [add, neg, Prod.ext_iff]
    omega

theorem Walk.translate (h : Walk ds a k p) (b : Pt) :
    Walk ds (add b a) k (shift b p) := by
  induction h with
  | single => exact .single
  | @step k p d h hd fresh ih =>
    have head : (shift b p).headD origin = add b (p.headD origin) := by
      cases p with
      | nil => have := h.last; contradiction
      | cons => rfl
    have eq : add b (add (p.headD origin) d) =
        add ((shift b p).headD origin) d := by
      rw [head]
      simp [add, Int.add_assoc]
    change Walk _ _ _ (add b (add (p.headD origin) d) :: shift b p)
    rw [eq]
    apply Walk.step ih hd
    rw [← eq]
    intro hm
    obtain ⟨x, hx, he⟩ := List.mem_map.mp hm
    have e : x = add (p.headD origin) d := by
      simp [add, Prod.ext_iff] at he ⊢
      omega
    exact fresh (e ▸ hx)

/-- The two one-dimensional inequalities on a translation. -/
private theorem extremes (f : Pt → Int) (p : Path) (t : Int) (n : Nat) :
    (0 ≤ t + lo f p ∧ t + hi f p < n) ↔
    ((0 ≤ t ∧ t < n) ∧ ∀ x ∈ p, 0 ≤ t + f x ∧ t + f x < n) := by
  induction p with
  | nil => simp [lo, hi]
  | cons x p ih =>
    rw [lo, hi, List.forall_mem_cons]
    have h : (0 ≤ t + min (f x) (lo f p) ∧ t + max (f x) (hi f p) < n) ↔
        (0 ≤ t + lo f p ∧ t + hi f p < n) ∧ (0 ≤ t + f x ∧ t + f x < n) := by omega
    rw [h, ih]
    exact ⟨fun ⟨⟨a,b⟩,c⟩ => ⟨a,c,b⟩, fun ⟨a,c,b⟩ => ⟨⟨a,b⟩,c⟩⟩

theorem surround (f : Pt → Int) (p : Path) :
    lo f p ≤ 0 ∧ 0 ≤ hi f p ∧ lo f p ≤ f (p.headD origin) ∧
      f (p.headD origin) ≤ hi f p ∨ p = [] := by
  induction p with
  | nil => exact .inr rfl
  | cons x p ih =>
    left
    rw [lo, hi, List.headD_cons]
    rcases ih with h | rfl
    · omega
    · simp only [lo, hi]; omega

theorem bounds (f : Pt → Int) (p : Path) : lo f p ≤ 0 ∧ 0 ≤ hi f p := by
  rcases surround f p with h | rfl
  · exact ⟨h.1, h.2.1⟩
  · exact ⟨Int.le_refl _, Int.le_refl _⟩

theorem extent_bound (hd : ∀ d ∈ ds, -2 ≤ d.1 ∧ d.1 ≤ 2 ∧ -2 ≤ d.2 ∧ d.2 ≤ 2)
    (hp : p ∈ shapes ds k) : width p ≤ 2*k ∧ height p ≤ 2*k := by
  have h := mem_shapes.mp hp
  clear hp
  induction h with
  | single => decide
  | @step k p d h hm _ ih =>
    have hx := surround Prod.fst p
    have hy := surround Prod.snd p
    have ne : p ≠ [] := by intro e; have := h.last; rw [e] at this; contradiction
    have x := hx.resolve_right ne
    have y := hy.resolve_right ne
    have dd := hd d hm
    simp only [width, height, span, hi, lo, add] at ih ⊢
    constructor <;> omega

def inside (n : Nat) (x : Pt) : Prop :=
  0 ≤ x.1 ∧ x.1 < n ∧ 0 ≤ x.2 ∧ x.2 < n

def axis (n : Nat) (f : Pt → Int) (p : Path) : List Int :=
  (List.range (n - span f p)).map fun (i : Nat) => (i : Int) - lo f p

theorem mem_axis {f : Pt → Int} {t : Int} :
    t ∈ axis n f p ↔ ((0 ≤ t ∧ t < n) ∧ ∀ x ∈ p, 0 ≤ t + f x ∧ t + f x < n) := by
  rw [← extremes, axis, List.mem_map]
  have h := bounds f p
  unfold span
  constructor
  · rintro ⟨j,hj,he⟩
    rw [List.mem_range] at hj
    omega
  · intro ht
    exact ⟨(t + lo f p).toNat, List.mem_range.mpr (by omega), by omega⟩

theorem axis_unique (n : Nat) (f : Pt → Int) (p : Path) : (axis n f p).Nodup := by
  apply map_unique List.nodup_range
  intro i j e
  omega

/-- All possible absolute starts for a shape. -/
def starts (n : Nat) (p : Path) : List Pt :=
  (axis n Prod.fst p).flatMap fun x => (axis n Prod.snd p).map fun y => (x, y)

theorem mem_starts : a ∈ starts n p ↔ inside n a ∧ ∀ x ∈ shift a p, inside n x := by
  obtain ⟨i,j⟩ := a
  simp only [starts, List.mem_flatMap, List.mem_map, Prod.mk.injEq, mem_axis]
  constructor
  · rintro ⟨_, ⟨⟨a,b⟩,hx⟩, _, ⟨⟨c,d⟩,hy⟩, rfl, rfl⟩
    refine ⟨⟨a,b,c,d⟩, ?_⟩
    intro x hm
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hm
    exact ⟨(hx q hq).1,(hx q hq).2,hy q hq⟩
  · rintro ⟨⟨a,b,c,d⟩,h⟩
    refine ⟨i, ⟨⟨a,b⟩, ?_⟩, j, ⟨⟨c,d⟩, ?_⟩, rfl, rfl⟩
    · intro q hq
      have hh := h _ (List.mem_map_of_mem hq)
      exact ⟨hh.1, hh.2.1⟩
    · intro q hq
      exact (h _ (List.mem_map_of_mem hq)).2.2

theorem starts_unique (n : Nat) (p : Path) : (starts n p).Nodup := by
  apply bind_unique (axis_unique _ _ _)
  · intro x _
    apply map_unique (axis_unique _ _ _)
    intro y z e
    exact (Prod.mk.inj e).2
  · intro i _ j _ a hi hj
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hi
    obtain ⟨z,_,e⟩ := List.mem_map.mp hj
    exact (Prod.mk.inj e).1.symm

private theorem sum_const {α : Type} (l : List α) (k : Nat) :
    (l.map (fun _ => k)).sum = l.length * k := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, Nat.add_mul, Nat.add_comm]

/-- Each shape contributes precisely the product of the two available spans. -/
theorem starts_length (n : Nat) (p : Path) : (starts n p).length = weight n p := by
  simp only [starts, List.length_flatMap, List.length_map, sum_const, axis,
    List.length_range, weight, width, height]

/-- A legal ordered board path of exactly k moves, starting anywhere. -/
def Legal (ds : List Pt) (k n : Nat) (p : Path) : Prop :=
  (∃ a, Walk ds a k p) ∧ ∀ x ∈ p, inside n x

/-- First enumerate translation classes, then place each at all allowed starts. -/
def boards (ds : List Pt) (k n : Nat) : List Path :=
  (shapes ds k).flatMap fun p => (starts n p).map fun a => shift a p

theorem mem_boards : p ∈ boards ds k n ↔ Legal ds k n p := by
  simp only [boards, List.mem_flatMap, List.mem_map, mem_shapes, mem_starts]
  constructor
  · rintro ⟨q, h, a, ⟨_, fit⟩, rfl⟩
    exact ⟨⟨_, h.translate a⟩, fit⟩
  · rintro ⟨⟨a,h⟩,fit⟩
    refine ⟨shift (neg a) p, ?_, a, ⟨fit a (List.mem_of_getLast? h.last), ?_⟩, reshift a p⟩
    · simpa using h.translate (neg a)
    · rw [reshift]; exact fit

/-- The last square in a reversed path recovers the absolute start. -/
theorem shift_last (h : p ∈ shapes ds k) (a : Pt) :
    (shift a p).getLast? = some a := by
  simp [shift, List.getLast?_map, (mem_shapes.mp h).last]

theorem boards_unique (hd : ds.Nodup) (k n : Nat) : (boards ds k n).Nodup := by
  apply bind_unique (shapes_unique hd)
  · intro p hp
    apply map_unique (starts_unique _ _)
    intro a b eq
    have h := congrArg List.getLast? eq
    rwa [shift_last hp, shift_last hp, Option.some.injEq] at h
  · intro p hp q hq r hx hy
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,_,e⟩ := List.mem_map.mp hy
    have h := congrArg List.getLast? e
    rw [shift_last hq, shift_last hp, Option.some.injEq] at h
    subst b
    simpa using congrArg (shift (neg a)) e.symm

theorem boards_length (ds : List Pt) (k n : Nat) : (boards ds k n).length = count ds k n := by
  simp only [boards, List.length_flatMap, List.length_map, starts_length, count]

/-- The formula counts *all* legal walks on the board exactly once. -/
theorem count_exact (hd : ds.Nodup) (k n : Nat) :
    ∃ paths : List Path, paths.Nodup ∧ (∀ p, p ∈ paths ↔ Legal ds k n p) ∧
      paths.length = count ds k n :=
  ⟨boards ds k n, boards_unique hd k n, fun _ => mem_boards, boards_length ds k n⟩

#print axioms Walk.length
#print axioms Walk.nodup
#print axioms extent_bound
#print axioms mem_shapes
#print axioms shapes_unique
#print axioms mem_starts
#print axioms starts_length
#print axioms mem_boards
#print axioms boards_unique
#print axioms count_exact

end Walks
