import Std

/-!
  A board is represented by its row at each column.  All columns and rows
  are zero based.  The symmetry convention of A321531 identifies signs,
  coordinate order and common positive integer scaling.
-/
namespace RookSwap

variable {n : Nat}

def isPerm (π : Fin n → Fin n) : Prop :=
  ∀ i j, π i = π j → i = j

def gap (x y : Nat) : Nat := (x - y) + (y - x)

def normalize (a b : Nat) : Nat × Nat :=
  (min a b / Nat.gcd a b, max a b / Nat.gcd a b)

def dir (π : Fin n → Fin n) (i j : Fin n) : Nat × Nat :=
  normalize (gap i.val j.val) (gap (π i).val (π j).val)

def present (π : Fin n → Fin n) (d : Nat × Nat) : Prop :=
  ∃ i j, i ≠ j ∧ dir π i j = d

def swap (π : Fin n → Fin n) (u v i : Fin n) : Fin n :=
  if i = u then π v else if i = v then π u else π i

end RookSwap

namespace List
variable {α : Type} {l r : List α}

theorem mem_finRange {n : Nat} (i : Fin n) : i ∈ List.finRange n := by
  refine mem_iff_getElem.mpr ⟨i.val, by simp, ?_⟩
  rw [getElem_finRange]
  rfl

theorem nodup_iff_eq_of_getElem_eq :
    l.Nodup ↔ ∀ i j (hi : i < l.length) (hj : j < l.length), l[i] = l[j] → i = j := by
  rw [nodup_iff_pairwise_ne, pairwise_iff_getElem]
  constructor
  · intro h i j hi hj e
    by_cases h1 : i < j
    · exact False.elim (h i j hi hj h1 e)
    by_cases h2 : j < i
    · exact False.elim (h j i hj hi h2 e.symm)
    omega
  · intro h i j hi hj ij e
    have := h i j hi hj e
    omega

theorem perm_ext_iff_of_nodup (hl : l.Nodup) (hr : r.Nodup) :
    l.Perm r ↔ ∀ a, a ∈ l ↔ a ∈ r := by
  classical
  constructor
  · exact fun hp _ => hp.mem_iff
  · intro h
    apply perm_iff_count.mpr
    intro a
    simp only [hl.count, hr.count, h a]

theorem Nodup.length_le_of_subset (hl : l.Nodup) (sub : l ⊆ r) : l.length ≤ r.length := by
  classical
  induction l generalizing r with
  | nil => simp
  | cons a t ih =>
    obtain ⟨ha, ht⟩ := nodup_cons.mp hl
    obtain ⟨hm, hs⟩ := cons_subset.mp sub
    have ss : t ⊆ r.erase a := by
      intro b hb
      exact (mem_erase_of_ne (by rintro rfl; exact ha hb)).mpr (hs hb)
    have len := ih ht ss
    rw [length_erase_of_mem hm] at len
    obtain ⟨_,h,_⟩ := mem_iff_getElem.mp hm
    rw [length_cons]
    omega
end List
