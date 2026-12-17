import Sharp

/-!
# Exact counts from symmetric witnesses

Each list gives one representative per noncentral orbit. Build the whole
placement first, then check every square and pair. The upper bound applies
to all placements, including those without rotational symmetry.
-/
namespace MonoQueens

/-- There is a placement of size m, and every placement has at most m queens. -/
def Exact (n c m : Nat) : Prop :=
  (∃ ps, Legal n c ps ∧ ps.length = m) ∧ ∀ qs, Legal n c qs → qs.length ≤ m

private def rotate (n : Nat) (p : Cell) : Cell := (p.2,n-1-p.1)

private def half (n : Nat) (ps : List Cell) :=
  ps ++ ps.map (fun p => (n-1-p.1, n-1-p.2))

private def quarter (n : Nat) (ps : List Cell) :=
  half n (ps ++ ps.map (rotate n))

private theorem hit {n c m : Nat} (ps : List Cell) (hn : 25 ≤ n)
    (hm : 15*n/19 = m) (len : ps.length = m) (legal : Legal n c ps) : Exact n c m :=
  ⟨⟨ps,legal,len⟩,fun _ h => by rw [← hm]; exact queen_floor hn h⟩

def board65 : List Cell :=
  (32,32) :: half 65
    [(0,16), (1,49), (2,44), (3,17), (4,30), (5,25), (6,42), (7,37),
     (8,52), (9,19), (10,14), (11,51), (12,62), (13,1), (14,8), (15,61),
     (16,54), (17,9), (18,0), (19,53), (20,18), (27,59), (28,4), (29,7),
     (30,58)]

theorem black65 : Exact 65 0 51 := by
  apply hit board65 (by decide) (by decide) (by decide +kernel)
  constructor <;> decide +kernel

#print axioms black65

def board73 : List Cell :=
  (36,36) :: quarter 73
    [(11,5), (14,4), (15,7), (16,12), (17,3), (20,18), (21,9), (22,2),
     (25,1), (26,10), (28,6), (31,13), (32,0), (34,8)]

theorem black73 : Exact 73 0 57 := by
  apply hit board73 (by decide) (by decide) (by decide +kernel)
  constructor <;> decide +kernel

#print axioms black73

def board83 : List Cell :=
  (41,41) :: quarter 83
    [(12,8), (14,4), (17,11), (19,5), (20,18), (21,13), (22,0), (24,6),
     (25,1), (28,16), (29,3), (30,10), (31,15), (34,2), (35,7), (39,9)]

theorem black83 : Exact 83 0 65 := by
  apply hit board83 (by decide) (by decide) (by decide +kernel)
  constructor <;> decide +kernel

#print axioms black83

def board93 : List Cell :=
  (46,46) :: quarter 93
    [(14,6), (15,11), (19,17), (21,1), (22,16), (23,5), (24,0), (25,9),
     (26,4), (27,13), (28,18), (29,3), (32,20), (37,7), (38,10), (40,2),
     (42,8), (44,12)]

theorem black93 : Exact 93 0 73 := by
  apply hit board93 (by decide) (by decide) (by decide +kernel)
  constructor <;> decide +kernel

#print axioms black93

def board119 : List Cell :=
  (59,59) :: quarter 119
    [(20,8), (22,18), (23,15), (24,2), (25,9), (26,16), (27,21), (28,4),
     (30,0), (31,29), (32,14), (33,19), (35,1), (38,6), (41,13), (43,7),
     (50,12), (51,5), (53,11), (55,3), (56,36), (57,17), (58,10)]

theorem black119 : Exact 119 0 93 := by
  apply hit board119 (by decide) (by decide) (by decide +kernel)
  constructor <;> decide +kernel

#print axioms black119

def board129 : List Cell :=
  (64,64) :: quarter 129
    [(19,17), (22,18), (25,1), (26,6), (27,15), (29,21), (30,0), (31,3),
     (32,14), (33,23), (34,20), (35,9), (36,2), (40,24), (42,10), (43,37),
     (44,4), (49,11), (50,28), (51,7), (52,16), (54,12), (57,5), (59,13),
     (62,8)]

theorem black129 : Exact 129 0 101 := by
  apply hit board129 (by decide) (by decide) (by decide +kernel)
  constructor <;> decide +kernel

#print axioms black129

def board139 : List Cell :=
  (69,69) :: quarter 139
    [(23,17), (24,20), (25,7), (27,15), (29,21), (30,0), (31,3), (33,19),
     (34,2), (35,11), (37,1), (38,28), (40,18), (41,39), (42,26), (44,4),
     (46,8), (47,13), (48,22), (50,6), (52,32), (55,9), (57,5), (58,16),
     (60,12), (64,14), (66,10)]

theorem black139 : Exact 139 0 109 := by
  apply hit board139 (by decide) (by decide) (by decide +kernel)
  constructor <;> decide +kernel

#print axioms black139

def board97 : List Cell :=
  quarter 97
    [(17,10), (18,13), (19,0), (20,3), (21,8), (22,11), (23,14), (24,1),
     (26,25), (27,12), (30,5), (31,28), (35,6), (36,9), (37,16), (40,7),
     (41,2), (45,4), (46,15)]

theorem white97 : Exact 97 1 76 := by
  apply hit board97 (by decide) (by decide) (by decide +kernel)
  constructor <;> decide +kernel

#print axioms white97

def board143 : List Cell :=
  quarter 143
    [(16,15), (25,18), (26,23), (28,11), (29,24), (30,3), (31,6), (32,19),
     (35,0), (36,5), (38,9), (40,17), (41,22), (42,27), (44,1), (46,37),
     (48,7), (49,12), (50,39), (53,20), (54,33), (55,4), (57,8), (58,13),
     (60,21), (61,14), (65,2), (67,10)]

theorem white143 : Exact 143 1 112 := by
  apply hit board143 (by decide) (by decide) (by decide +kernel)
  constructor <;> decide +kernel

#print axioms white143

def board153 : List Cell :=
  quarter 153
    [(22,19), (25,24), (27,12), (28,3), (30,13), (33,4), (34,1), (35,16),
     (36,23), (37,10), (39,32), (40,17), (41,20), (42,31), (43,2), (44,9),
     (47,38), (49,6), (50,45), (51,14), (55,8), (56,11), (57,26), (64,5),
     (66,15), (68,29), (70,21), (71,18), (72,7), (75,0)]

theorem white153 : Exact 153 1 120 := by
  apply hit board153 (by decide) (by decide) (by decide +kernel)
  constructor <;> decide +kernel

#print axioms white153

def board163 : List Cell :=
  quarter 163
    [(24,17), (25,14), (27,4), (32,3), (33,12), (34,15), (36,19), (37,6),
     (38,35), (39,30), (41,26), (42,5), (43,10), (44,31), (45,40), (47,46),
     (48,13), (49,22), (50,1), (52,7), (53,28), (54,11), (55,8), (57,0),
     (64,23), (67,16), (68,29), (70,9), (73,18), (74,21), (75,2), (79,20)]

theorem white163 : Exact 163 1 128 := by
  apply hit board163 (by decide) (by decide) (by decide +kernel)
  constructor <;> decide +kernel

#print axioms white163

end MonoQueens
