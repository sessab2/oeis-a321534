import Semibishops
open Semibishops

-- The paper's selected squares on the 3 by 3 board, one symbol lower.
def instructions (i : Nat) : Nat :=
  if i = 2 then 0 else if i = 4 then 2 else if i = 5 then 1 else i

#eval squares 3 instructions
#eval (List.range 7).map (run instructions 7)
#eval (List.range 6).map (fun k => lookup (row 5 7) k)
#eval (List.range 100).map (fun i => evalA187235 (i+1))
