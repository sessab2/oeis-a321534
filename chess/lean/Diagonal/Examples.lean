import Diagonals

open Diagonal

/-- Compare the explicit board with the divisor count at each radius. -/
def checkStars (n : Nat) : Bool :=
  let R := radii n
  R.all fun x =>
    let c := one x
    let actual := (directions n (board n c)).length
    actual == score R c && actual + collisions R x == n/2

#eval (List.range' 4 26).map fun n => (n, prediction (radii n))
#eval (List.range' 4 26).all checkStars
#eval (List.range 9).map (board 9 (one 2))
#eval directions 9 (board 9 (one 2))
