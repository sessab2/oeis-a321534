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

/-! Finite lists serve as sets throughout. These lemmas keep the counting
arguments independent of the element type and of the order of enumeration. -/

theorem nodup_finRange (n : Nat) : (finRange n).Nodup := by
  apply nodup_iff_eq_of_getElem_eq.mpr
  intro i j hi hj e
  simpa using congrArg Fin.val e

theorem Nodup.filter (h : l.Nodup) (f : α → Bool) : (l.filter f).Nodup :=
  h.sublist filter_sublist

theorem Nodup.map_injOn {β : Type} {f : α → β} (h : l.Nodup)
    (inj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) : (l.map f).Nodup :=
  pairwise_map.mpr (Pairwise.imp_of_mem (fun ha hb ne e => ne (inj _ ha _ hb e)) h)

theorem Nodup.append_of_disjoint (hl : l.Nodup) (hr : r.Nodup)
    (sep : ∀ a ∈ l, a ∉ r) : (l ++ r).Nodup := by
  refine nodup_append.mpr ⟨hl, hr, ?_⟩
  rintro a ha _ hb rfl
  exact sep a ha hb

/-- Retain the last occurrence of each direction or winning placement. -/
def keepLast [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs => if x ∈ xs then keepLast xs else x :: keepLast xs

theorem keepLast_spec [DecidableEq α] (xs : List α) :
    xs.keepLast.Nodup ∧ ∀ a, a ∈ xs.keepLast ↔ a ∈ xs := by
  induction xs with
  | nil => simp [keepLast]
  | cons x xs ih =>
    obtain ⟨nd, mem⟩ := ih
    rw [keepLast]
    split
    · rename_i h
      exact ⟨nd, fun a => by rw [mem, mem_cons]; exact ⟨Or.inr, fun e => e.elim (· ▸ h) id⟩⟩
    · simp only [nodup_cons, nd, mem, mem_cons]
      simp_all

/-- Lexicographic representatives and closest moved columns both minimize
a key on a nonempty list. -/
theorem exists_least_by {β : Type} [LE β] [Std.IsLinearOrder β]
    (f : α → β) (x : α) (xs : List α) :
    ∃ y ∈ x :: xs, ∀ z ∈ x :: xs, f y ≤ f z := by
  induction xs generalizing x with
  | nil => exact ⟨x, by simp, by simp [Std.le_refl]⟩
  | cons a xs ih =>
    obtain ⟨y, mem, least⟩ := ih a
    rcases Std.le_total (a := f x) (b := f y) with h | h
    · exact ⟨x, mem_cons_self, forall_mem_cons.mpr
        ⟨Std.le_refl _, fun z hz => Std.le_trans h (least z hz)⟩⟩
    · exact ⟨y, mem_cons.mpr (Or.inr mem), forall_mem_cons.mpr ⟨h, least⟩⟩

end List
