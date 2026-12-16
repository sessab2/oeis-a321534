import HexQueens

/-!
# A witness checker for hexagonal queens

Given y coordinates in increasing x order, recover z from x+y+z=0.
Use verify_placement to conclude that the actual A309746 count is positive.
-/
namespace HexQueens

def cellsFrom : Int → List Int → List Cell
  | _, [] => []
  | x, y :: ys => ⟨x,y,-x-y⟩ :: cellsFrom (x+1) ys

def cells (n : Nat) (ys : List Int) : List Cell := cellsFrom (1-(n:Int)) ys

private def allowed (n : Nat) (p : Cell) : Bool :=
  decide (p.x + p.y + p.z = 0 ∧
    1-(n : Int) ≤ p.x ∧ p.x < n ∧ 1-(n : Int) ≤ p.y ∧ p.y < n ∧
    1-(n : Int) ≤ p.z ∧ p.z < n)

private def separate (p q : Cell) : Bool :=
  decide (p.x ≠ q.x ∧ p.y ≠ q.y ∧ p.z ≠ q.z ∧
    p.x-p.y ≠ q.x-q.y ∧ p.y-p.z ≠ q.y-q.z ∧ p.z-p.x ≠ q.z-q.x)

private def allSeparate : List Cell → Bool
  | [] => true
  | p :: ps => ps.all (separate p) && allSeparate ps

def checkPlacement (n : Nat) (ys : List Int) : Bool :=
  let l := cells n ys
  decide (l.length = 2*n-1) && l.all (allowed n) && allSeparate l

private theorem separate_line {p q : Cell} (s : separate p q = true) (a : Axis) :
    line a p ≠ line a q := by
  simp only [separate,decide_eq_true_eq] at s
  cases a with
  | x => exact s.1
  | y => exact s.2.1
  | z => exact s.2.2.1
  | xy => exact s.2.2.2.1
  | yz => exact s.2.2.2.2.1
  | zx => exact s.2.2.2.2.2

private theorem list_safe (l : List Cell) (hs : allSeparate l = true) :
    l.Nodup ∧ ∀ a p q, p ∈ l → q ∈ l → line a p = line a q → p = q := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [allSeparate,Bool.and_eq_true,List.all_eq_true] at hs
    have ⟨nd,ok⟩ := ih hs.2
    constructor
    · exact List.nodup_cons.mpr ⟨fun hp => separate_line (hs.1 p hp) .x rfl,nd⟩
    · intro a x y hx hy eq
      rcases List.mem_cons.mp hx with rfl|hx' <;> rcases List.mem_cons.mp hy with rfl|hy'
      · rfl
      · exact False.elim (separate_line (hs.1 _ hy') a eq)
      · exact False.elim (separate_line (hs.1 _ hx') a eq.symm)
      · exact ok a x y hx' hy' eq

theorem witness_legal (n : Nat) (ys : List Int) (h : checkPlacement n ys = true) :
    Legal n (fun p => p ∈ cells n ys) := by
  simp only [checkPlacement,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  have ⟨nd,ok⟩ := list_safe _ h.2
  refine ⟨?_,ok,cells n ys,nd,h.1.1,fun _ => Iff.rfl⟩
  intro p hp
  simpa only [allowed,decide_eq_true_eq,inside] using h.1.2 p hp

theorem verify_placement (n : Nat) (ys : List Int) (h : checkPlacement n ys = true) :
    0 < A n := A_pos.mpr ⟨_,witness_legal n ys h⟩

#print axioms verify_placement

end HexQueens
