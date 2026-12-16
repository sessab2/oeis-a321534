import KingsComplete
open Kings

/-- List the columns occupied in each row. -/
def showColumns {n : Nat} (b : Board n) : List (List Nat) :=
  (List.finRange n).map fun i => (columnsInRow b i).map Fin.val

#eval showColumns (boundaryBoard 2)
#eval showColumns (oddBoard 9 2)
#eval showColumns (extendedBoard 9 2)
