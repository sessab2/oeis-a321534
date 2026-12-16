import RookBounds

/-!
# Elementary substitute for a prime interval theorem

For m ≥ 125⋅3872, divide by 125⋅53^k to get x in [3872,205216).
A certified table gives a prime p between x and (129/128)x, open on the
left. The integer q = p⋅53^k satisfies the interval condition and has
totient at least 49q/50. There is no need to assume a prime gap theorem.
-/

namespace RookIntervals
open RookBounds

/-- No divisor in [2,500]. -/
def trial (p : Nat) : Bool :=
  (List.range 501).all fun d => decide (2 ≤ d → ¬ d ∣ p)

theorem trial_sound {p : Nat} (small : p ≤ 250000) (passed : trial p = true)
    (a : Nat) (ha : 0 < a) (hap : a < p) : Nat.gcd a p = 1 := by
  have noFactor (d : Nat) (hd : 2 ≤ d) (hm : d ≤ 500) : ¬ d ∣ p := by
    have hit := List.all_eq_true.mp passed d (List.mem_range.mpr (by omega))
    exact (of_decide_eq_true hit) hd
  let g := Nat.gcd a p
  have gp : 0 < g := Nat.gcd_pos_of_pos_left p ha
  have ga : g ≤ a := Nat.gcd_le_left p ha
  have gd : g ∣ p := Nat.gcd_dvd_right a p
  change g = 1
  by_cases h : g = 1
  · exact h
  have hg : 500 < g := by
    by_cases hsmall : g ≤ 500
    · exact False.elim (noFactor g (by omega) hsmall gd)
    · omega
  obtain ⟨k, he⟩ := gd
  have hk : 2 ≤ k := by
    by_cases hk0 : k = 0
    · rw [hk0, Nat.mul_zero] at he
      omega
    by_cases hk1 : k = 1
    · rw [hk1, Nat.mul_one] at he
      omega
    omega
  have hk' : k ≤ 500 := by
    have hprod := Nat.mul_le_mul_right k (show 501 ≤ g by omega)
    omega
  exact False.elim (noFactor k hk hk' ⟨g, he.trans (Nat.mul_comm _ _)⟩)

/-- Each p certifies the complete half-open block [x,p) in one step. -/
def chain : Nat → List Nat → Bool
  | x, [] => decide (205216 ≤ x)
  | x, p :: ps =>
      decide (x < p ∧ 128*p ≤ 129*x ∧ p ≤ 250000) &&
      (trial p && chain p ps)

theorem chain_sound (ps : List Nat) (x y : Nat) (hy : x ≤ y)
    (hy' : y < 205216) (ok : chain x ps = true) :
    ∃ p, y < p ∧ 128*p ≤ 129*y ∧
      ∀ a : Nat, 0 < a → a < p → Nat.gcd a p = 1 := by
  induction ps generalizing x with
  | nil =>
    have hx : 205216 ≤ x := of_decide_eq_true ok
    omega
  | cons p ps ih =>
    rw [chain] at ok
    obtain ⟨hb, hr⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨htrial, hnext⟩ := Bool.and_eq_true_iff.mp hr
    have bounds : x < p ∧ 128*p ≤ 129*x ∧ p ≤ 250000 := of_decide_eq_true hb
    by_cases h : p ≤ y
    · exact ih p h hnext
    · exact ⟨p, by omega, by omega, trial_sound bounds.2.2 htrial⟩

def primes : List Nat :=
  ("3889,3919,3947,3967,3989,4019,4049,4079,4099,4129,4159,4177,4201,4231,4261,4289,4297,4327,4357,4391,4423,4457,4483,4517,4549,4583,4603,4637,4673,4703,4733,4759,4793,4817,4831,4861,4889,4919,4957,4993,5023,5059,5087,5119,5153,5189,5227,5261,5297,5333,5351,5387,5419,5449,5483,5521,5563,5591,5623,5659,5701,5743,5783,5827,5869,5903,5939,5981,6011,6053,6091,6133,6173,6221,6269,6317,6361,6397,6427,6473,6521,6571,6619,6661,6709,6761,6803,6841,6883,6917,6971,7019,7069,7121,7159,7213,7253,7309,7351,7393,7433,7489,7547,7603,7649,7703,7759,7817,7877,7937,7993,8053,8111,8171,8233,8297,8353,8389,8447,8501,8563,8629,8693,8753,8821,8887,8951,9013,9067,9137,9203,9257,9323,9391,9463,9533,9601,9661,9733,9803,9871,9941,10009,10079,10151,10223,10301,10369,10433,10513,10589,10667,10739,10799,10883,10957,11027,11113,11197,11279,11353,11437,11519,11597,11681,11743,11833,11923,12011,12101,12163,12253,12347,12437,12527,12619,12713,12809,12907,13007,13103,13187,13267,13367,13469,13567,13669,13763,13859,13967,14071,14177,14281,14389,14489,14593,14699,14813,14923,15031,15139,15241,15359,15473,15583,15683,15803,15923,16033,16141,16267,16381,16493,16619,16747,16871,16993,17123,17239,17359,17491,17627,17761,17891,18013,18149,18289,18427,18553,18691,18803,18947,19087,19231,19381,19531,19681,19819,19973,20129,20269,20411,20563,20719,20879,21031,21193,21347,21503,21661,21821,21991,22159,22307,22481,22651,22817,22993,23167,23339,23509,23689,23873,24049,24229,24413,24593,24781,24971,25163,25357,25541,25733,25933,26119,26321,26513,26717,26921,27127,27337,27541,27751,27967,28183,28403,28621,28843,29063,29287,29501,29723,29947,30169,30403,30637,30871,31091,31333,31573,31817,32063,32309,32561,32803,33053,33311,33569,33829,34061,34327,34591,34849,35117,35381,35617,35879,36151,36433,36713,36997,37277,37567,37853,38119,38393,38677,38977,39251,39551,39857,40163,40471,40787,41081,41399,41719,42043,42359,42689,43019,43331,43669,43997,44293,44633,44971,45319,45673,46027,46381,46727,47087,47441,47809,48179,48541,48907,49279,49663,50047,50423,50789,51169,51563,51949,52321,52727,53129,53527,53939,54347,54767,55171,55589,56009,56443,56873,57301,57737,58171,58613,59069,59513,59971,60427,60899,61363,61837,62311,62791,63281,63773,64271,64763,65267,65761,66271,66763,67273,67789,68311,68821,69341,69877,70393,70937,71483,72031,72577,73141,73709,74279,74857,75437,76003,76579,77171,77773,78367,78979,79589,80209,80833,81463,82073,82699,83341,83987,84631,85259,85909,86579,87253,87931,88609,89293,89989,90679,91387,92083,92801,93523,94253,94961,95701,96443,97187,97943,98689,99439,100213,100987,101771,102563,103357,104161,104971,105769,106591,107377,108211,109049,109897,110753,111611,112481,113359,114229,115117,116009,116911,117811,118717,119633,120563,121501,122449,123401,124363,125329,126307,127291,128273,129263,130267,131267,132287,133319,134359,135403,136453,137519,138587,139663,140741,141833,142939,144037,145139,146249,147391,148537,149689,150847,152017,153191,154387,155593,156799,158017,159233,160453,161683,162937,164209,165479,166741,168043,169343,170647,171947,173273,174617,175979,177347,178697,180077,181459,182867,184291,185723,187171,188633,190097,191579,193073,194581,196087,197609,199151,200699,202243,203821,205399".splitOn ",").filterMap String.toNat?

theorem covered : chain 3872 primes = true := by native_decide

/-- Remove a power of 53 without rounding away either endpoint. -/
theorem reduce_scale (m : Nat) (hm : 125*3872 ≤ m) :
    ∃ k : Nat, (125*3872) * 53^k ≤ m ∧ m < (125*205216) * 53^k := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases h : m < 125*205216
    · exact ⟨0, by simpa using hm, by simpa using h⟩
    obtain ⟨k, hl, hu⟩ := ih (m/53) (by omega) (by omega)
    refine ⟨k+1, ?_, ?_⟩
    · rw [Nat.pow_succ, ← Nat.mul_assoc]
      omega
    · rw [Nat.pow_succ, ← Nat.mul_assoc]
      omega

theorem short_intervals : ShortIntervals phi := by
  intro m hm
  obtain ⟨k, hl, hu⟩ := reduce_scale m hm
  let d := 125 * 53^k
  have hd : 0 < d := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  have lower : 3872 ≤ m/d := by
    apply (Nat.le_div_iff_mul_le hd).mpr
    unfold d
    rw [Nat.mul_left_comm 3872 125, ← Nat.mul_assoc]
    exact hl
  have upper : m/d < 205216 := by
    apply (Nat.div_lt_iff_lt_mul hd).mpr
    unfold d
    rw [Nat.mul_left_comm 205216 125, ← Nat.mul_assoc]
    exact hu
  obtain ⟨p, hlt, hgap, hprime⟩ := chain_sound primes 3872 (m/d) lower upper covered
  have hq := (Nat.div_lt_iff_lt_mul hd).mp hlt
  have hprod := Nat.mul_le_mul_right d hgap
  have eq : p*d = 125 * (p * 53^k) := Nat.mul_left_comm p 125 _
  rw [Nat.mul_assoc 128 p d, Nat.mul_assoc 129 (m/d) d, eq] at hprod
  rw [eq] at hq
  have quotient := Nat.div_mul_le_self m d
  exact ⟨p * 53^k, hq, by omega, scaled_phi (by omega) hprime k⟩

#print axioms short_intervals

end RookIntervals
