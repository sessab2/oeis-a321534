import Swaps

open Diagonal

/-- Direct enumerations of all transpositions and three-cycles. -/
def checkSmallSupport (n : Nat) : Bool :=
  let is := List.range n
  let target := answer n
  let scores := is.flatMap fun u => (is.filter (u < ·)).map fun v => swapScore n u v
  scores.min? == some target &&
    is.all fun u => (is.filter (u < ·)).all fun v => (is.filter (v < ·)).all fun w =>
      let p := fun i => if i = u then v else if i = v then w else if i = w then u else i
      let q := fun i => if i = u then w else if i = v then u else if i = w then v else i
      decide (swapScore n u w ≤ (directions n p).length) &&
      decide (swapScore n u w ≤ (directions n q).length)

#eval (List.range' 4 26).map fun n => (n, answer n)
#eval (List.range' 4 12).all checkSmallSupport
#eval (List.range 8).map (swap 2 6)
#eval directions 8 (swap 2 6)
