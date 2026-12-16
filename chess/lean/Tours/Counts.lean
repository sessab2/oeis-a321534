import Walks
import Polynomial

/-!
# Short self-avoiding tours of leapers

The index is the board side length. A tour with k visited squares has k−1 moves.
The coefficients in the quadratic tails are the number of shapes, the sum
of their two spans, and the sum of their span products.
-/
namespace Walks

def leftDirs : List Pt := [(1,2),(-2,1),(-1,-2),(2,-1)]

def allDirs : List Pt :=
  [(1,2),(-2,1),(-1,-2),(2,-1),(2,1),(1,-2),(-2,-1),(-1,2),
   (-1,-1),(-1,0),(-1,1),(0,-1),(0,1),(1,-1),(1,0),(1,1)]

theorem left_nodup : leftDirs.Nodup := by decide +kernel
theorem all_nodup : allDirs.Nodup := by decide +kernel

def closed (pre : List Nat) (B a b c n : Nat) : Nat :=
  if n < B then pre[n]?.getD 0 else a*n*n + c - b*n

def f187173 := closed [0, 0, 0, 0] 4 12 64 80
def f187174 := closed [0, 0, 0, 0, 8, 48] 6 36 260 440
def f187175 := closed [0, 0, 0, 0, 0, 16, 136, 456] 8 100 920 1984
def f187176 := closed [0, 0, 0, 0, 0, 0, 88, 496, 1440, 3064] 10 284 3100 7944
def f187177 := closed [0, 0, 0, 0, 0, 0, 16, 368, 1600, 4284, 8760, 15104] 12 780 9880 29384
def f187851 := closed [0, 0, 24, 304] 4 240 904 832
def f187852 := closed [0, 0, 24, 1400, 7620, 20952] 6 3504 17748 21996
def f187853 := closed [0, 0, 0, 5328, 49776, 177040, 408048, 744696] 8 50128 312688 476944
def f187854 := closed [0, 0, 0, 16032, 292776, 1400168, 3807828, 7700944, 13082348, 19910456] 10 706880 5180252 9274644


def boxes (dirs : List Pt) (steps : Nat) : List (Nat × Nat) :=
  (shapes dirs steps).map (fun p => (width p, height p))

theorem count_eq (dirs : List Pt) (steps n : Nat) :
    count dirs steps n = Knight.placements (boxes dirs steps) n := by
  simp only [count, Knight.placements, boxes, List.map_map]
  rfl

/-- A tail-recursive sum prevents stack overflow when checking long lists of shapes. -/
def sumAlong (xs : List (Nat × Nat)) (f : Nat × Nat → Nat) (start : Nat := 0) : Nat :=
  xs.foldl (fun acc d => acc + f d) start

theorem sumAlong_eq (xs : List (Nat × Nat)) (f : Nat × Nat → Nat) (start : Nat) :
    sumAlong xs f start = start + (xs.map f).sum := by
  unfold sumAlong
  induction xs generalizing start with
  | nil => simp
  | cons d xs ih => simp [ih, Nat.add_assoc]

/-- A finite certificate checks every short side and the three quadratic coefficients.
The bound is checked on the actual generated shapes. -/
def verify (xs : List (Nat × Nat)) (pre : List Nat) (B a b c : Nat) : Bool :=
  Knight.bounded xs B && decide (xs.length = a) &&
  decide (sumAlong xs (fun d => d.1 + d.2) = b) &&
  decide (sumAlong xs (fun d => d.1 * d.2) = c) &&
  decide (pre.length = B) &&
  (List.range B).all (fun n =>
    decide (sumAlong xs (fun d => (n - d.1) * (n - d.2)) = pre[n]?.getD 0))

theorem verified {dirs : List Pt} {steps : Nat} {pre : List Nat} {B a b c : Nat}
    (v : verify (boxes dirs steps) pre B a b c = true) (n : Nat) :
    count dirs steps n = closed pre B a b c n ∧
    (B ≤ n → (closed pre B a b c n : Int) = (a : Int)*n*n - b*n + c) := by
  simp only [verify, sumAlong_eq, Nat.zero_add, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at v
  obtain ⟨⟨⟨⟨⟨bd,len⟩,lin⟩,con⟩,_⟩,small⟩ := v
  change Knight.linear (boxes dirs steps) = b at lin
  change Knight.constant (boxes dirs steps) = c at con
  change ∀ (n : Nat), n < B → Knight.placements (boxes dirs steps) n = pre[n]?.getD 0 at small
  rw [count_eq]
  by_cases h : n < B
  · exact ⟨by rw [closed, if_pos h, small n h], fun t => False.elim (Nat.not_le.mpr h t)⟩
  have P := Knight.polynomial bd (Nat.le_of_not_lt h)
  rw [len,lin,con] at P
  have E : Knight.placements (boxes dirs steps) n = closed pre B a b c n := by
    rw [closed, if_neg h]
    simp only [← Int.natCast_mul] at P
    omega
  exact ⟨E,fun _ => by rw [← E,P]⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
theorem check187173 : verify (boxes leftDirs 2) [0, 0, 0, 0] 4 12 64 80 = true := by
  decide +kernel

theorem A187173 (n : Nat) : count leftDirs 2 n = f187173 n :=
  (verified check187173 n).1

theorem tail187173 (n : Nat) (h : 4 ≤ n) :
    (f187173 n : Int) = (12 : Int)*n*n - 64*n + 80 :=
  (verified check187173 n).2 h

#print axioms A187173
#print axioms tail187173

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
theorem check187174 : verify (boxes leftDirs 3) [0, 0, 0, 0, 8, 48] 6 36 260 440 = true := by
  decide +kernel

theorem A187174 (n : Nat) : count leftDirs 3 n = f187174 n :=
  (verified check187174 n).1

theorem tail187174 (n : Nat) (h : 6 ≤ n) :
    (f187174 n : Int) = (36 : Int)*n*n - 260*n + 440 :=
  (verified check187174 n).2 h

#print axioms A187174
#print axioms tail187174

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
theorem check187175 : verify (boxes leftDirs 4) [0, 0, 0, 0, 0, 16, 136, 456] 8 100 920 1984 = true := by
  decide +kernel

theorem A187175 (n : Nat) : count leftDirs 4 n = f187175 n :=
  (verified check187175 n).1

theorem tail187175 (n : Nat) (h : 8 ≤ n) :
    (f187175 n : Int) = (100 : Int)*n*n - 920*n + 1984 :=
  (verified check187175 n).2 h

#print axioms A187175
#print axioms tail187175

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
theorem check187176 : verify (boxes leftDirs 5) [0, 0, 0, 0, 0, 0, 88, 496, 1440, 3064] 10 284 3100 7944 = true := by
  decide +kernel

theorem A187176 (n : Nat) : count leftDirs 5 n = f187176 n :=
  (verified check187176 n).1

theorem tail187176 (n : Nat) (h : 10 ≤ n) :
    (f187176 n : Int) = (284 : Int)*n*n - 3100*n + 7944 :=
  (verified check187176 n).2 h

#print axioms A187176
#print axioms tail187176

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
theorem check187177 : verify (boxes leftDirs 6) [0, 0, 0, 0, 0, 0, 16, 368, 1600, 4284, 8760, 15104] 12 780 9880 29384 = true := by
  decide +kernel

theorem A187177 (n : Nat) : count leftDirs 6 n = f187177 n :=
  (verified check187177 n).1

theorem tail187177 (n : Nat) (h : 12 ≤ n) :
    (f187177 n : Int) = (780 : Int)*n*n - 9880*n + 29384 :=
  (verified check187177 n).2 h

#print axioms A187177
#print axioms tail187177

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
theorem check187851 : verify (boxes allDirs 2) [0, 0, 24, 304] 4 240 904 832 = true := by
  decide +kernel

theorem A187851 (n : Nat) : count allDirs 2 n = f187851 n :=
  (verified check187851 n).1

theorem tail187851 (n : Nat) (h : 4 ≤ n) :
    (f187851 n : Int) = (240 : Int)*n*n - 904*n + 832 :=
  (verified check187851 n).2 h

#print axioms A187851
#print axioms tail187851

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
theorem check187852 : verify (boxes allDirs 3) [0, 0, 24, 1400, 7620, 20952] 6 3504 17748 21996 = true := by
  native_decide

theorem A187852 (n : Nat) : count allDirs 3 n = f187852 n :=
  (verified check187852 n).1

theorem tail187852 (n : Nat) (h : 6 ≤ n) :
    (f187852 n : Int) = (3504 : Int)*n*n - 17748*n + 21996 :=
  (verified check187852 n).2 h

#print axioms A187852
#print axioms tail187852

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
theorem check187853 : verify (boxes allDirs 4) [0, 0, 0, 5328, 49776, 177040, 408048, 744696] 8 50128 312688 476944 = true := by
  native_decide

theorem A187853 (n : Nat) : count allDirs 4 n = f187853 n :=
  (verified check187853 n).1

theorem tail187853 (n : Nat) (h : 8 ≤ n) :
    (f187853 n : Int) = (50128 : Int)*n*n - 312688*n + 476944 :=
  (verified check187853 n).2 h

#print axioms A187853
#print axioms tail187853

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
theorem check187854 : verify (boxes allDirs 5) [0, 0, 0, 16032, 292776, 1400168, 3807828, 7700944, 13082348, 19910456] 10 706880 5180252 9274644 = true := by
  native_decide

theorem A187854 (n : Nat) : count allDirs 5 n = f187854 n :=
  (verified check187854 n).1

theorem tail187854 (n : Nat) (h : 10 ≤ n) :
    (f187854 n : Int) = (706880 : Int)*n*n - 5180252*n + 9274644 :=
  (verified check187854 n).2 h

#print axioms A187854
#print axioms tail187854

end Walks
