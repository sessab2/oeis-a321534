import RookCounts

/-!
# Symmetry classes of optimal rook placements

The corner classification gives one placement for each assignment of one of
eight patterns to each corner. We verify the geometric action of the eight
symmetries, count orbit representatives and tabulate placements by piece count.
-/
namespace RookMoves.Orbits

abbrev Digit := Fin 8

def quad (a b c d : Digit) : Choices :=
  fun u v => if u then (if v then d else c) else (if v then b else a)

def key (w : Choices) : Nat :=
  (w false false).val + 8*(w false true).val + 64*(w true false).val + 512*(w true true).val

theorem key_inj : Function.Injective key := by
  intro u v h
  unfold key at h
  funext x y
  cases x <;> cases y <;> apply Fin.ext <;> omega

def flip (x : Digit) : Digit := if x=3 then 4 else if x=4 then 3 else x

theorem flip_involution (x : Digit) : flip (flip x) = x := by
  have h : ∀ a : Digit, flip (flip a) = a := by decide +kernel
  exact h x

theorem flip_pattern (x : Digit) (i j : Nat) (hi : i ≤ 2) (hj : j ≤ 2) :
    draw (pattern (flip x)) i j = draw (pattern x) j i := by
  have h : ∀ a : Digit, ∀ i j : Fin 3,
      draw (pattern (flip a)) i.val j.val = draw (pattern a) j.val i.val := by
    decide +kernel
  exact h x ⟨i,by omega⟩ ⟨j,by omega⟩

/-- Swap the axes if s is true, then optionally reverse each input coordinate. -/
def act (s a b : Bool) (w : Choices) : Choices :=
  fun i j => if s then flip (w (a ^^ j) (b ^^ i)) else w (a ^^ i) (b ^^ j)

def signs : List Bool := [false,true]

def images (w : Choices) : List Choices :=
  signs.flatMap fun s => signs.flatMap fun a => signs.map fun b => act s a b w

def leader (w : Choices) : Bool :=
  (images w).all fun v => decide (key w ≤ key v)

def digits := List.finRange 8


def words : List Choices :=
  digits.flatMap fun a => digits.flatMap fun b =>
    digits.flatMap fun c => digits.map fun d => quad a b c d

theorem mem_digits (a : Digit) : a ∈ digits := by
  have h : ∀ x : Digit, x ∈ digits := by decide +kernel
  exact h a

theorem words_all (w : Choices) : w ∈ words := by
  apply List.mem_flatMap.mpr
  refine ⟨w false false, mem_digits _, List.mem_flatMap.mpr
    ⟨w false true, mem_digits _, List.mem_flatMap.mpr
      ⟨w true false, mem_digits _, List.mem_map.mpr
        ⟨w true true, mem_digits _, ?_⟩⟩⟩⟩
  funext i j
  cases i <;> cases j <;> rfl

theorem words_unique : words.Nodup := by
  have hd : digits.Nodup := by decide +kernel
  apply List.pairwise_flatMap.mpr
  constructor
  · intro a _
    apply List.pairwise_flatMap.mpr
    constructor
    · intro b _
      apply List.pairwise_flatMap.mpr
      constructor
      · intro c _
        apply List.pairwise_map.mpr
        apply List.Pairwise.imp _ hd
        intro d e ne eq
        exact ne (congrFun (congrFun eq true) true)
      · apply List.Pairwise.imp _ hd
        intro c c' ne w hw v hv e
        obtain ⟨d,_,rfl⟩ := List.mem_map.mp hw
        obtain ⟨d',_,rfl⟩ := List.mem_map.mp hv
        exact ne (congrFun (congrFun e true) false)
    · apply List.Pairwise.imp _ hd
      intro b b' ne w hw v hv e
      obtain ⟨c,_,hc⟩ := List.mem_flatMap.mp hw
      obtain ⟨d,_,rfl⟩ := List.mem_map.mp hc
      obtain ⟨c',_,hc'⟩ := List.mem_flatMap.mp hv
      obtain ⟨d',_,rfl⟩ := List.mem_map.mp hc'
      exact ne (congrFun (congrFun e false) true)
  · apply List.Pairwise.imp _ hd
    intro a a' ne w hw v hv e
    obtain ⟨b,_,hb⟩ := List.mem_flatMap.mp hw
    obtain ⟨c,_,hc⟩ := List.mem_flatMap.mp hb
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp hc
    obtain ⟨b',_,hb'⟩ := List.mem_flatMap.mp hv
    obtain ⟨c',_,hc'⟩ := List.mem_flatMap.mp hb'
    obtain ⟨d',_,rfl⟩ := List.mem_map.mp hc'
    exact ne (congrFun (congrFun e false) false)

def leaders := words.filter leader


theorem image_spec {w v : Choices} :
    v ∈ images w ↔ ∃ s a b, act s a b w = v := by
  have hh : ∀ i, i ∈ signs := by decide +kernel
  simp only [images, List.mem_flatMap, List.mem_map, hh, true_and]

theorem act_id (w : Choices) : act false false false w = w := by
  funext i j
  simp [act]

theorem act_comp (s a b t c d : Bool) (w : Choices) :
    act t c d (act s a b w) =
      act (s ^^ t) (a ^^ (if s then d else c)) (b ^^ (if s then c else d)) w := by
  funext i j
  cases s <;> cases t <;> simp [act, flip_involution]

theorem image_refl (w : Choices) : w ∈ images w :=
  image_spec.mpr ⟨false,false,false,act_id w⟩

theorem image_symm {w v : Choices} (h : v ∈ images w) : w ∈ images v := by
  obtain ⟨s,a,b,rfl⟩ := image_spec.mp h
  refine image_spec.mpr ⟨s, if s then b else a, if s then a else b, ?_⟩
  rw [act_comp]
  cases s <;> simp [act_id]

theorem image_trans {w v u : Choices} (h : v ∈ images w) (e : u ∈ images v) :
    u ∈ images w := by
  obtain ⟨s,a,b,rfl⟩ := image_spec.mp h
  obtain ⟨t,c,d,rfl⟩ := image_spec.mp e
  exact image_spec.mpr ⟨_,_,_,(act_comp s a b t c d w).symm⟩

theorem chosen {w : Choices} :
    w ∈ leaders ↔ ∀ t, t ∈ images w → key w ≤ key t := by
  simp only [leaders, List.mem_filter, words_all, true_and,
    leader, List.all_eq_true, decide_eq_true_eq]

theorem leaders_cover (w : Choices) : ∃ v, v ∈ leaders ∧ v ∈ images w := by
  have hz : key w ∈ (images w).map key := List.mem_map.mpr ⟨w,image_refl _,rfl⟩
  cases e : ((images w).map key).min? with
  | none =>
    rw [List.min?_eq_none_iff.mp e] at hz
    exact False.elim (List.not_mem_nil hz)
  | some k =>
    obtain ⟨hk, hmin⟩ := List.min?_eq_some_iff.mp e
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hk
    refine ⟨v, chosen.mpr ?_, hv⟩
    intro u hu
    exact hmin _ (List.mem_map.mpr ⟨u,image_trans hv hu,rfl⟩)

theorem leaders_separate {w v : Choices} (hw : w ∈ leaders)
    (hv : v ∈ leaders) (h : v ∈ images w) : w = v :=
  key_inj (Nat.le_antisymm ((chosen.mp hw) _ h) ((chosen.mp hv) _ (image_symm h)))


/-! ## The action on actual squares -/

theorem central_coord {N i : Nat} (a : Bool) :
    central N (coord N a i) ↔ central N i := by
  cases a <;> simp [central, coord] <;> omega

theorem ends_coord {N i : Nat} (hi : i ≤ N+1) (a : Bool) :
    (coord N a i = 0 ∨ coord N a i = N+1) ↔ (i = 0 ∨ i = N+1) := by
  cases a <;> simp [coord] <;> omega

theorem nearer {N i : Nat} (hn : 6 ≤ N) (hi : i ≤ N+1) (h : ¬central N i)
    (a : Bool) : far (coord N a i) = (a ^^ far i) ∧
      offset N (coord N a i) = offset N i := by
  have he : coord N a i = coord N (a ^^ far i) (offset N i) := by
    have x := (interior_coord hi h).2
    cases a <;> cases f : far i <;> simp [coord, offset, f] <;> omega
  rw [he]
  have hc := outer_coord hn (a ^^ far i) (interior_coord hi h).1
  exact ⟨hc.2.1,hc.2.2.1⟩

theorem reflect_build {N i j : Nat} (hn : 6 ≤ N) (hi : i ≤ N+1) (hj : j ≤ N+1)
    (a b : Bool) (w : Choices) :
    build N (act false a b w) i j = build N w (coord N a i) (coord N b j) := by
  unfold build
  simp only [central_coord, ends_coord hi, ends_coord hj]
  by_cases xi : central N i
  · simp [xi]
  by_cases xj : central N j
  · simp [xi,xj]
  obtain ⟨f,g⟩ := nearer hn hi xi a
  obtain ⟨h,k⟩ := nearer hn hj xj b
  simp [act,xi,xj,f,g,h,k]

theorem transpose_build {N i j : Nat} (hi : i ≤ N+1) (hj : j ≤ N+1) (w : Choices) :
    build N (act true false false w) i j = build N w j i := by
  by_cases xi : central N i
  · by_cases xj : central N j
    · have e : ¬(i=0 ∨ i=N+1) := by unfold central at xi; omega
      have d : ¬(j=0 ∨ j=N+1) := by unfold central at xj; omega
      simp [build,xi,xj,e,d]
    simp [build,xi,xj]
  by_cases xj : central N j
  · simp [build,xi,xj]
  simp only [build,xi,xj,if_false,act,if_true,Bool.false_xor]
  exact flip_pattern _ _ _ (interior_coord hi xi).1 (interior_coord hj xj).1

def reverseAt {n : Nat} (a : Bool) (i : Fin n) : Fin n :=
  ⟨if a then n-1-i.val else i.val, by split <;> omega⟩

/-- These eight operations are the square symmetries. Coordinates are optionally
reversed, with an optional exchange of the two axes. -/
def symmetry {n : Nat} (s a b : Bool) (B : Board n) : Board n :=
  fun i j => if s then B (reverseAt a j) (reverseAt b i)
             else B (reverseAt a i) (reverseAt b j)

def SameOrbit {n : Nat} (B C : Board n) : Prop := ∃ s a b, symmetry s a b B = C

def layout (n : Nat) (w : Choices) : Board n := arrangement n (encode w)

theorem layout_inj {n : Nat} (hn : 8 ≤ n) : Function.Injective (layout n) := by
  intro u v h
  have e : encode u = encode v := arrangement_inj n hn h
  rw [← decode_encode u, ← decode_encode v, e]

theorem layout_spec (n : Nat) (w : Choices) (i j : Fin n) :
    layout n w i j = build (n-2) w i.val j.val := by
  simp [layout,arrangement,decode_encode]

theorem layout_optimal {n : Nat} (hn : 8 ≤ n) (w : Choices) :
    score (layout n w) = 4*(n-2)^2+8 :=
  arrangement_optimal n hn _

theorem layout_exists {n : Nat} (hn : 8 ≤ n) (B : Board n)
    (h : score B = 4*(n-2)^2+8) : ∃ w, layout n w = B := by
  obtain ⟨z,rfl⟩ := ((exactly_4096 n hn).2 B).mp h
  exact ⟨decode z, by rw [layout, encode_decode]⟩

theorem layout_act {n : Nat} (hn : 8 ≤ n) (w : Choices) (s a b : Bool) :
    layout n (act s a b w) = symmetry s a b (layout n w) := by
  have f : ∀ (t : Bool) (x : Fin n), (reverseAt t x).val = coord (n-2) t x.val := by
    intro t x
    simp [reverseAt, coord, show n-2+1=n-1 by omega]
  funext i j
  cases s
  · simp only [symmetry,Bool.false_eq_true,if_false,layout_spec,f]
    exact reflect_build (by omega) (by omega) (by omega) _ _ _
  · have e : act true a b w = act true false false (act false a b w) := by
      funext x y
      simp [act]
    rw [e]
    simp only [symmetry, if_true,layout_spec,f]
    rw [transpose_build (by omega) (by omega)]
    exact reflect_build (by omega) (by omega) (by omega) _ _ _

theorem layout_orbit {n : Nat} (hn : 8 ≤ n) (u v : Choices) :
    SameOrbit (layout n u) (layout n v) ↔ v ∈ images u := by
  rw [image_spec]
  constructor
  · rintro ⟨s,a,b,h⟩
    exact ⟨s,a,b,layout_inj hn ((layout_act hn _ s a b).trans h)⟩
  · rintro ⟨s,a,b,rfl⟩
    exact ⟨s,a,b,(layout_act hn u s a b).symm⟩


set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem six_ten : leaders.length = 610 := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem profile :
    [0,1,2,3,4].map (fun j => (words.filter fun w => decide (extra w = j)).length)
      = [1296,1728,864,192,16] := by decide +kernel


def representatives (n : Nat) := leaders.map (layout n)

/-- One member of every symmetry class of optimal boards, with no duplicate
boards and no two different members related by a symmetry. -/
theorem exactly_610 (n : Nat) (hn : 8 ≤ n) :
    (representatives n).length = 610 ∧
    (representatives n).Nodup ∧
    (∀ B, B ∈ representatives n → score B = 4*(n-2)^2+8) ∧
    (∀ B, score B = 4*(n-2)^2+8 → ∃ C, C ∈ representatives n ∧ SameOrbit B C) ∧
    (∀ B C, B ∈ representatives n → C ∈ representatives n → SameOrbit B C → B = C) := by
  refine ⟨by rw [representatives,List.length_map,six_ten], ?_, ?_, ?_, ?_⟩
  · exact (words_unique.filter leader).map (layout n) (fun _ _ e h => e (layout_inj hn h))
  · intro B h
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp h
    exact layout_optimal hn w
  · intro B h
    obtain ⟨w,rfl⟩ := layout_exists hn B h
    obtain ⟨v,hv,h⟩ := leaders_cover w
    exact ⟨layout n v,List.mem_map.mpr ⟨v,hv,rfl⟩,(layout_orbit hn w v).mpr h⟩
  · intro B C hB hC hBC
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hB
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hC
    exact congrArg (layout n) (leaders_separate hu hv ((layout_orbit hn u v).mp hBC))

def winners (n : Nat) := words.map (layout n)

theorem winners_spec (n : Nat) (hn : 8 ≤ n) :
    (winners n).Nodup ∧ (∀ B, B ∈ winners n ↔ score B = 4*(n-2)^2+8) := by
  refine ⟨words_unique.map _ (fun _ _ e h => e (layout_inj hn h)),?_⟩
  intro B
  constructor
  · intro h
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp h
    exact layout_optimal hn w
  · intro h
    obtain ⟨w,rfl⟩ := layout_exists hn B h
    exact List.mem_map.mpr ⟨w,words_all w,rfl⟩

def withCount (n j : Nat) :=
  (winners n).filter fun B => decide (count B = 4*n-12+j)

theorem layout_size {n : Nat} (hn : 8 ≤ n) (w : Choices) :
    count (layout n w) = 4*n-12 + extra w := by
  rw [layout, arrangement_count n hn, decode_encode]

theorem bucket_length {n : Nat} (hn : 8 ≤ n) (j : Nat) :
    (withCount n j).length = (words.filter fun w => decide (extra w = j)).length := by
  rw [withCount,winners,List.filter_map,List.length_map]
  apply congrArg List.length
  apply List.filter_congr
  intro w _
  simp [layout_size hn]

/-- All coefficients in the rook-count polynomial.
The five buckets at 4*n-12 through 4*n-8 have lengths 1296, 1728, 864, 192, 16,
the coefficients of (6 + 2 z)^4. No other piece counts occur. -/
theorem piece_counts (n : Nat) (hn : 8 ≤ n) :
    ([0,1,2,3,4].map fun j => (withCount n j).length) = [1296,1728,864,192,16] ∧
    (∀ j, (withCount n j).Nodup) ∧
    (∀ j B, B ∈ withCount n j ↔ score B = 4*(n-2)^2+8 ∧ count B = 4*n-12+j) ∧
    (∀ B : Board n, score B = 4*(n-2)^2+8 → 4*n-12 ≤ count B ∧ count B ≤ 4*n-8) := by
  refine ⟨?_,fun j => (winners_spec n hn).1.filter _, ?_, ?_⟩
  · simp only [bucket_length hn]
    exact profile
  · intro j B
    simp only [withCount,List.mem_filter, (winners_spec n hn).2,decide_eq_true_eq]
  · intro B h
    obtain ⟨w,rfl⟩ := layout_exists hn B h
    have h1 : ∀ t : Digit, bulky t ≤ 1 := by decide +kernel
    have := h1 (w false false)
    have := h1 (w false true)
    have := h1 (w true false)
    have := h1 (w true true)
    rw [layout_size hn,extra]
    omega

#print axioms exactly_610
#print axioms piece_counts
end RookMoves.Orbits
