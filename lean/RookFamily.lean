import RookGain

/-!
An explicit lower-bound construction. Reverse the first 2k rows and leave
the rest fixed. Each coprime pair of odd numbers of the indicated sizes
produces a different primitive direction. Only 4k ≤ n is needed here.
-/

namespace RookSwap.Family

open RookSwap RookSwap.Gain

variable {n k : Nat}

def blocks (h : 4*k ≤ n) (x : Fin n) : Fin n :=
  ⟨if x.val < 2*k then 2*k - 1 - x.val else x.val, by
    have := x.isLt
    split <;> omega⟩

theorem blocks_legal (h : 4*k ≤ n) : isPerm (blocks h) := by
  intro i j hij
  have he := congrArg Fin.val hij
  apply Fin.ext
  simp only [blocks] at he
  split at he <;> split at he <;> omega

theorem odd_primitive {i j : Nat} (hij : i < j)
    (g : Nat.gcd (2*i+1) (2*j+1) = 1) :
    Nat.gcd (i+j+1) (j-i) = 1 := by
  have left := Nat.gcd_dvd_left (i+j+1) (j-i)
  have right := Nat.gcd_dvd_right (i+j+1) (j-i)
  have h₁ := Nat.dvd_sub left right
  have h₂ := Nat.dvd_add left right
  rw [show i+j+1-(j-i) = 2*i+1 by omega] at h₁
  rw [show i+j+1+(j-i) = 2*j+1 by omega] at h₂
  have d := Nat.dvd_gcd h₁ h₂
  rw [g] at d
  exact Nat.eq_one_of_dvd_one d

def encode (p : Nat × Nat) : Direction := (p.2-p.1, p.1+p.2+1)

def good (k : Nat) (p : Nat × Nat) : Prop :=
  p.1 < k ∧ k ≤ p.2 ∧ p.2 < 3*k ∧ Nat.gcd (2*p.1+1) (2*p.2+1) = 1

theorem encode_present (h : 4*k ≤ n) {p : Nat × Nat} (hp : good k p) :
    present (blocks h) (encode p) := by
  rcases p with ⟨i,j⟩
  change i < k ∧ k ≤ j ∧ j < 3*k ∧ Nat.gcd (2*i+1) (2*j+1) = 1 at hp
  obtain ⟨hi,hj,hjk,g⟩ := hp
  let x : Fin n := ⟨k-1-i, by omega⟩
  let z : Fin n := ⟨k+j, by omega⟩
  have xval : x.val = k-1-i := rfl
  have zval : z.val = k+j := rfl
  have xz : x ≠ z := by
    intro e
    rw [e] at xval
    omega
  have bx : (blocks h x).val = k+i := by
    simp only [blocks, if_pos (show x.val < 2*k by omega)]
    omega
  have bz : (blocks h z).val = k+j := by
    simp only [blocks, if_neg (show ¬ z.val < 2*k by omega)] <;> exact zval
  have gx : gap x.val z.val = i+j+1 := by unfold gap; omega
  have gy : gap (blocks h x).val (blocks h z).val = j-i := by
    unfold gap
    omega
  refine ⟨x, z, xz, ?_⟩
  unfold dir
  rw [gx, gy]
  have a : min (i+j+1) (j-i) = j-i := by omega
  have b : max (i+j+1) (j-i) = i+j+1 := by omega
  have c := odd_primitive (i := i) (j := j) (by omega) g
  simp [encode, normalize, a, b, c]

theorem encode_injective {p q : Nat × Nat} (_hp : good k p) (hq : good k q)
    (he : encode p = encode q) : p = q := by
  unfold good at hq
  have ha : p.2-p.1 = q.2-q.1 := congrArg Prod.fst he
  have hb : p.1+p.2+1 = q.1+q.2+1 := congrArg Prod.snd he
  apply Prod.ext <;> omega

theorem encoded_unique (ps : List (Nat × Nat)) (nd : ps.Nodup)
    (ok : ∀ p ∈ ps, good k p) : (ps.map encode).Nodup := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨hp, hps⟩ := List.nodup_cons.mp nd
    have tailOk : ∀ q ∈ ps, good k q :=
      fun q h => ok q (List.mem_cons.mpr (Or.inr h))
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hps tailOk⟩
    intro mem
    obtain ⟨q, hq, heq⟩ := List.mem_map.mp mem
    have eq := encode_injective (tailOk q hq) (ok p (by simp)) heq
    exact hp (eq ▸ hq)

theorem blocks_score (h : 4*k ≤ n) (ps : List (Nat × Nat)) (nd : ps.Nodup)
    (ok : ∀ p ∈ ps, good k p) : ps.length ≤ score (blocks h) := by
  have subset : ps.map encode ⊆ directions (blocks h) := by
    intro d hd
    obtain ⟨p, hp, eq⟩ := List.mem_map.mp hd
    rw [← eq, mem_directions]
    exact encode_present h (ok p hp)
  have hl := (encoded_unique ps nd ok).length_le_of_subset subset
  rw [List.length_map] at hl
  exact hl

theorem optimum_score {π : Fin n → Fin n} (opt : optimum π) (h : 4*k ≤ n)
    (ps : List (Nat × Nat)) (nd : ps.Nodup) (ok : ∀ p ∈ ps, good k p) :
    ps.length ≤ score π :=
  Nat.le_trans (blocks_score h ps nd ok) (opt.2 _ (blocks_legal h))

end RookSwap.Family
