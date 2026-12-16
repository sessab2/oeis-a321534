import HexQueens

/-!
# Twelve growing progressions for hexagonal queens

A row of a certificate specifies a starting point and its change when the
side grows by 60. Each of the twelve rows then gains ten queens. The proof
below checks six projections for whole progressions at once.
-/
namespace HexQueens.Strips

/-- A segment starts at (x,y), changes its start by (dx,dy) each round,
and initially contains b queens. -/
structure Segment where
  x : Int
  y : Int
  dx : Int
  dy : Int
  b : Nat
  deriving Repr

def point (s : Segment) (t i : Nat) : Cell :=
  let x := s.x + s.dx*t + i
  let y := s.y + s.dy*t + 2*i
  ⟨x,y,-x-y⟩

def row (t : Nat) (s : Segment) : List Cell :=
  (List.range (s.b + 10*t)).map (point s t)

/-- Orient all six projections so that their step along a row is positive. -/
def key (a : Axis) (x y : Int) : Int :=
  match a with
  | .x => x
  | .y => y
  | .z => x+y
  | .xy => y-x
  | .yz => x+2*y
  | .zx => 2*x+y

def inc (a : Axis) : Int := key a 1 2

def proj (a : Axis) (s : Segment) (t i : Nat) : Int :=
  key a s.x s.y + key a s.dx s.dy*t + inc a*i

theorem proj_eq {a : Axis} {s w : Segment} {t i j : Nat}
    (h : line a (point s t i) = line a (point w t j)) :
    proj a s t i = proj a w t j := by
  cases a <;> simp only [line, point, proj, inc, key, Int.add_mul,
    Int.sub_mul, Int.mul_assoc] at * <;> omega

theorem positive (a : Axis) : 0 < inc a := by cases a <;> decide

def bounded (n : Nat) (s : Segment) (a : Axis) : Bool :=
  decide (1-(n:Int) ≤ key a s.x s.y ∧
    key a s.x s.y + inc a * ((s.b:Int)-1) < n ∧
    -60 ≤ key a s.dx s.dy ∧ key a s.dx s.dy + inc a * 10 ≤ 60)

theorem last_le {s : Segment} {a : Axis} {t i : Nat} (hi : i < s.b + 10*t) :
    inc a * i ≤ inc a * ((s.b:Int)-1) + inc a * 10 * t := by
  rw [Int.mul_assoc, ← Int.mul_add]
  exact Int.mul_le_mul_of_nonneg_left (by omega) (Int.le_of_lt (positive a))

theorem range_bound {n : Nat} {s : Segment} {a : Axis} {t i : Nat}
    (h : bounded n s a = true) (hi : i < s.b + 10*t) :
    1 - ((n:Int) + 60*t) ≤ proj a s t i ∧ proj a s t i < (n:Int) + 60*t := by
  simp only [bounded,decide_eq_true_eq] at h
  obtain ⟨h1,h2,h3,h4⟩ := h
  have lo := Int.mul_le_mul_of_nonneg_right h3 (Int.natCast_nonneg t)
  have up := Int.mul_le_mul_of_nonneg_right h4 (Int.natCast_nonneg t)
  rw [Int.add_mul] at up
  have nn := Int.mul_nonneg (Int.le_of_lt (positive a)) (Int.natCast_nonneg i)
  have last := last_le (a:=a) hi
  unfold proj
  omega

def fits (n : Nat) (s : Segment) : Bool :=
  bounded n s .x && bounded n s .y && bounded n s .z

theorem on_board {n : Nat} {s : Segment} {t : Nat} {p : Cell}
    (h : fits n s = true) (hp : p ∈ row t s) : inside (n+60*t) p := by
  simp only [row,List.mem_map,List.mem_range] at hp
  obtain ⟨i,hi,rfl⟩ := hp
  simp only [fits,Bool.and_eq_true] at h
  have hx := range_bound h.1.1 hi
  have hy := range_bound h.1.2 hi
  have hz := range_bound h.2 hi
  simp only [proj, inc, key, Int.add_mul, point, inside] at hx hy hz ⊢
  omega

def before (a : Axis) (s w : Segment) : Bool :=
  decide (key a s.x s.y + inc a*((s.b:Int)-1) < key a w.x w.y ∧
          key a s.dx s.dy + inc a*10 ≤ key a w.dx w.dy)

theorem before_lt {a : Axis} {s w : Segment} {t i : Nat} (j : Nat)
    (h : before a s w = true) (hi : i < s.b + 10*t) :
    proj a s t i < proj a w t j := by
  simp only [before,decide_eq_true_eq] at h
  have h' := Int.mul_le_mul_of_nonneg_right h.2 (Int.natCast_nonneg t)
  rw [Int.add_mul] at h'
  have h1 := last_le (a:=a) hi
  have h2 := Int.mul_nonneg (Int.le_of_lt (positive a)) (Int.natCast_nonneg j)
  unfold proj
  omega

def apart (s w : Segment) (a : Axis) : Bool :=
  before a s w || before a w s ||
    decide (key a s.dx s.dy % inc a = 0 ∧ key a w.dx w.dy % inc a = 0 ∧
            key a s.x s.y % inc a ≠ key a w.x w.y % inc a)

theorem residue {s : Segment} {a : Axis} (t i : Nat)
    (h : key a s.dx s.dy % inc a = 0) :
    proj a s t i % inc a = key a s.x s.y % inc a := by
  obtain ⟨u,hu⟩ := Int.dvd_of_emod_eq_zero h
  unfold proj
  rw [Int.add_mul_emod_self_left, hu, Int.mul_assoc, Int.add_mul_emod_self_left]

theorem separate {s w : Segment} {a : Axis} {t i j : Nat}
    (h : apart s w a = true) (hi : i < s.b + 10*t) (hj : j < w.b + 10*t) :
    line a (point s t i) ≠ line a (point w t j) := by
  intro e
  have eq := proj_eq e
  simp only [apart,Bool.or_eq_true,decide_eq_true_eq] at h
  rcases h with (h|h)|⟨h1,h2,h3⟩
  · exact (Int.ne_of_lt (before_lt j h hi)) eq
  · exact (Int.ne_of_lt (before_lt i h hj)) eq.symm
  · exact h3 (by rw [← residue t i h1, ← residue t j h2, eq])

def nonattacking (p q : Cell) : Prop := ∀ a : Axis, line a p ≠ line a q

def checkPairs : List Segment → Bool
  | [] => true
  | s :: ss => ss.all (fun w => [Axis.x,.y,.z,.xy,.yz,.zx].all (apart s w)) && checkPairs ss

theorem safe (t : Nat) (ss : List Segment) (h : checkPairs ss = true) :
    (ss.flatMap (row t)).Pairwise nonattacking := by
  induction ss with
  | nil => simp
  | cons s ss ih =>
    rw [checkPairs, Bool.and_eq_true,List.all_eq_true] at h
    rw [List.flatMap_cons,List.pairwise_append]
    refine ⟨?_,ih h.2,?_⟩
    · rw [row,List.pairwise_map]
      apply List.pairwise_lt_range.imp
      intro i j lt a eq
      have e := proj_eq eq
      have diff := Int.mul_lt_mul_of_pos_left (show (i:Int) < j by omega) (positive a)
      unfold proj at e
      omega
    · intro p hp q hq a
      obtain ⟨w,hw,hq⟩ := List.mem_flatMap.mp hq
      simp only [row,List.mem_map,List.mem_range] at hp hq
      obtain ⟨i,hi,rfl⟩ := hp
      obtain ⟨j,hj,rfl⟩ := hq
      apply separate _ hi hj
      exact List.all_eq_true.mp (h.1 w hw) a (by cases a <;> simp)

def baseCount : List Segment → Nat
  | [] => 0
  | s :: ss => s.b + baseCount ss

theorem size (t : Nat) (ss : List Segment) :
    (ss.flatMap (row t)).length = baseCount ss + ss.length * (10*t) := by
  induction ss with
  | nil => simp [baseCount]
  | cons s ss ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons,baseCount,Nat.add_mul]
    simp only [row, List.length_map, List.length_range, Nat.one_mul]
    omega

def verify (n d : Nat) (ss : List Segment) : Bool :=
  decide (ss.length = 12 ∧ 2*n-1 ≤ baseCount ss + d) && ss.all (fits n) && checkPairs ss

theorem certified {n d : Nat} {ss : List Segment} (h : verify n d ss = true) (t : Nat) :
    ∃ ps : List Cell, (∀ p ∈ ps, inside (n+60*t) p) ∧ ps.Pairwise nonattacking ∧
    2*(n+60*t)-1 ≤ ps.length + d := by
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨count,bound⟩,fit⟩,pairs⟩ := h
  refine ⟨ss.flatMap (row t), ?_, safe t ss pairs, ?_⟩
  · intro p hp
    obtain ⟨s,hs,hp'⟩ := List.mem_flatMap.mp hp
    exact on_board (fit s hs) hp'
  · rw [size,count]
    omega

#print axioms certified

end HexQueens.Strips
