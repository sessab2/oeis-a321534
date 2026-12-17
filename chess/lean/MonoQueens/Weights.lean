import Std

namespace MonoQueens

def mag (x : Int) : Int := max x (-x)

/-- A slope change at distance k/14 from the center in units of n. -/
def hinge (n k x : Int) : Int := max 0 (14 * mag x - k * n)

/-- Weight of a row or column at doubled centered coordinate x. -/
def F (n x : Int) : Int :=
  hinge n 4 x + hinge n 6 x + hinge n 8 x + hinge n 10 x + hinge n 12 x

/-- Weight of a diagonal at centered coordinate x. -/
def G (n x : Int) : Int :=
  44*n - 2*hinge n 1 x - 2*hinge n 3 x - 2*hinge n 8 x
    - 2*hinge n 10 x + 8*hinge n 11 x

/- The axis weight dominates all six lines. Each diagonal weight need only
dominate one of five lines, depending on the distance to the center. -/
private def Axis (n t f : Int) : Prop :=
  0 ≤ t ∧ t ≤ 14*n ∧ 0 ≤ f ∧ t - 4*n ≤ f ∧ 2*t - 10*n ≤ f ∧ 3*t - 18*n ≤ f ∧
    4*t - 28*n ≤ f ∧ 5*t - 40*n ≤ f

private def Diag (n t g : Int) : Prop :=
  44*n ≤ g ∨ 46*n - 2*t ≤ g ∨ 52*n - 4*t ≤ g ∨ 68*n - 6*t ≤ g ∨ 88*n - 8*t ≤ g

private theorem axis (n x : Int) (hx : -n < x ∧ x < n) : Axis n (14 * mag x) (F n x) := by
  have hx' : 0 ≤ mag x ∧ mag x ≤ n := by unfold mag; omega
  unfold Axis F hinge
  omega

private theorem diag (n x : Int) (hn : 0 ≤ n) : Diag n (14 * mag x) (G n x) := by
  unfold Diag G hinge
  omega

/-- The larger absolute axis coordinate is d+e, the smaller is |d-e|.
For each pair of diagonal slopes, two linear bounds on the axes suffice. -/
private theorem cover {n x y d e a b p q : Int}
    (hxy : x = d + e) (hy : y = d - e ∨ y = e - d)
    (ha : Axis n x a) (hb : Axis n y b) (hp : Diag n d p) (hq : Diag n e q) :
    76*n ≤ a + b + p + q := by
  unfold Axis at ha hb
  unfold Diag at hp hq
  omega

/-- Each queen meets four lines of combined weight at least 76n. -/
theorem point (n x y d e : Int) (hn : 0 ≤ n)
    (hx : -n < x ∧ x < n) (hy : -n < y ∧ y < n)
    (hd : 2*d = x+y) (he : 2*e = x-y) :
    76*n ≤ F n x + F n y + G n d + G n e := by
  have h :
      (mag x = mag d + mag e ∧ (mag y = mag d - mag e ∨ mag y = mag e - mag d)) ∨
      (mag y = mag d + mag e ∧ (mag x = mag d - mag e ∨ mag x = mag e - mag d)) := by
    unfold mag
    omega
  have hp := diag n d hn
  have hq := diag n e hn
  rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact cover (by omega) (by omega)
      (axis n x hx) (axis n y hy) hp hq
  · rw [Int.add_comm (F n x) (F n y)]
    exact cover (by omega) (by omega)
      (axis n y hy) (axis n x hx) hp hq

#print axioms point

end MonoQueens
