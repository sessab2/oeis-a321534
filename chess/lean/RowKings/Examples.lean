import RowKings
open RowKings

-- The original board enumeration for small inputs.
#eval (List.range 5).map (fun i => U (i+1) 1)
#eval U 4 2
-- The narrow formula.
#eval (List.range 8).map (fun i => binom (2*(i+1)) (i+1))
-- The six balanced words at k=2 and the total.
#eval (words 4 2).map (fun w => ((List.range 4).map w, fastWeight 2 w))
#eval (List.range 4).map (fun i => fast (i+1))
