import RookWinners
import RookImageClosure

/-!
The exact counting identity. The second count in the triple enumerates
all optima and the third count selects the lexicographically least
optimum in each orbit. Concatenating the orbits of those representatives
recovers the full list of optima up to permutation.
-/
namespace RookSwap.Count

open RookSmall RookSwap.Images

private def selected (p : List Nat) : Bool :=
  (images p).all (fun z => decide (p ≤ z))

private theorem is_selected (p : List Nat) :
    selected p = true ↔ ∀ z ∈ images p, p ≤ z := by
  simp only [selected, List.all_eq_true, decide_eq_true_eq]

private theorem self_image (p : List Nat) : p ∈ images p := by
  exact List.mem_cons.mpr (Or.inl rfl)

private theorem smallest (p : List Nat) (xs : List (List Nat)) :
    ∃ q ∈ p :: xs, ∀ z ∈ p :: xs, q ≤ z := by
  induction xs generalizing p with
  | nil => exact ⟨p, by simp, by simp [List.le_refl]⟩
  | cons x xs ih =>
    obtain ⟨q, hq, least⟩ := ih x
    rcases List.le_total p q with h | h
    · refine ⟨p, List.mem_cons.mpr (Or.inl rfl), ?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with e | e
      · subst z
        exact List.le_refl _
      · exact List.le_trans h (least z e)
    · refine ⟨q, List.mem_cons.mpr (Or.inr hq), ?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with e | e
      · rw [e]
        exact h
      · exact least z e

variable {n : Nat}

private theorem select_image {p : List Nat} (hp : Optimal n p) :
    ∃ q, Optimal n q ∧ selected q = true ∧ p ∈ images q := by
  have first : ∃ q ∈ images p, ∀ z ∈ images p, q ≤ z := by
    unfold images
    exact smallest p _
  obtain ⟨q, hq, best⟩ := first
  obtain ⟨opt, eq⟩ := images_closed hp hq
  exact ⟨q, opt, (is_selected q).mpr (fun z h => best z ((eq z).mp h)),
    (eq p).mpr (self_image p)⟩

private theorem same_rep {p q z : List Nat}
    (hp : Optimal n p) (hq : Optimal n q) (sp : selected p = true)
    (sq : selected q = true) (zp : z ∈ images p) (zq : z ∈ images q) : p = q := by
  have ep := (images_closed hp zp).2
  have eq := (images_closed hq zq).2
  have pq := (is_selected p).mp sp q ((ep q).mp ((eq q).mpr (self_image q)))
  have qp := (is_selected q).mp sq p ((eq p).mp ((ep p).mpr (self_image p)))
  exact List.le_antisymm pq qp

private theorem unique_images (asymm : AsymmetricOptima n) (rs : List (List Nat))
    (nd : rs.Nodup) (rep : ∀ p ∈ rs, Optimal n p ∧ selected p = true) :
    (rs.flatMap images).Nodup := by
  induction rs with
  | nil => simp
  | cons p rs ih =>
    obtain ⟨out, nt⟩ := List.nodup_cons.mp nd
    obtain ⟨opt, sp⟩ := rep p (List.mem_cons.mpr (Or.inl rfl))
    have tailRep : ∀ q ∈ rs, Optimal n q ∧ selected q = true :=
      fun q h => rep q (List.mem_cons.mpr (Or.inr h))
    rw [List.flatMap_cons]
    refine List.nodup_append.mpr ⟨asymm p opt, ih nt tailRep, ?_⟩
    intro z hz y hy e
    subst y
    obtain ⟨q, hq, h⟩ := List.mem_flatMap.mp hy
    have eq := same_rep opt (tailRep q hq).1 sp (tailRep q hq).2 hz h
    exact out (eq.symm ▸ hq)

private theorem eight (rs : List (List Nat)) :
    (rs.flatMap images).length = 8 * rs.length := by
  induction rs with
  | nil => rfl
  | cons p rs ih =>
    have k : (images p).length = 8 := rfl
    rw [List.flatMap_cons, List.length_append, k, ih, List.length_cons]
    omega

/-- For every order satisfying pointwise asymmetry, A321532 = 8·A321534. -/
theorem counts_eq (n : Nat) (asymm : AsymmetricOptima n) :
    (counts n).2.1 = 8 * (counts n).2.2 := by
  obtain ⟨xs, nd, ok, allEq, repEq⟩ := winners_eq n
  let rs := xs.filter selected
  have nd' : rs.Nodup := List.Nodup.sublist List.filter_sublist nd
  have rep : ∀ p ∈ rs, Optimal n p ∧ selected p = true := by
    intro p h
    obtain ⟨mem, s⟩ := List.mem_filter.mp h
    exact ⟨(ok p).mp mem, s⟩
  have pm : xs.Perm (rs.flatMap images) := by
    apply (List.perm_ext_iff_of_nodup nd (unique_images asymm rs nd' rep)).mpr
    intro p
    rw [ok p, List.mem_flatMap]
    constructor
    · intro hp
      obtain ⟨q, opt, s, mem⟩ := select_image hp
      exact ⟨q, List.mem_filter.mpr ⟨(ok q).mpr opt, s⟩, mem⟩
    · rintro ⟨q, hq, mem⟩
      exact (images_closed (rep q hq).1 mem).1
  rw [allEq, repEq]
  exact pm.length_eq.trans (eight rs)

end RookSwap.Count
