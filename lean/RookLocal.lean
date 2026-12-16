import RookCaps
import RookRows

/-!
Swap inequalities (1) and (2) for optimal symmetric boards. In (2), the
leftmost off-axis column is taken on the side with the shorter fixed
margin. The proof retains the support condition as an explicit hypothesis.
-/
namespace RookSwap.Local

open RookSwap RookSwap.Exchange RookSwap.Caps RookBounds

variable {n : Nat}

def moved (g : Fin n → Fin n) :=
  (List.finRange n).filter (fun v => decide (g v ≠ v))

private def partners (g : Fin n → Fin n) (u : Fin n) :=
  (List.finRange n).filter (fun v => decide (g v ≠ v ∧ g u ≠ v ∧ u ≠ v))

private theorem fin_nodup (n : Nat) : (List.finRange n).Nodup := by
  apply List.nodup_iff_eq_of_getElem_eq.mpr
  intro i j hi hj e
  simpa using congrArg Fin.val e

private theorem filter_nodup (f : Fin n → Bool) (xs : List (Fin n)) (h : xs.Nodup) :
    (xs.filter f).Nodup := List.Nodup.sublist List.filter_sublist h

private theorem mem_moved (g : Fin n → Fin n) (v : Fin n) :
    v ∈ moved g ↔ g v ≠ v := by
  simp [moved, List.mem_finRange]

private theorem mem_partners (g : Fin n → Fin n) (u v : Fin n) :
    v ∈ partners g u ↔ g v ≠ v ∧ g u ≠ v ∧ u ≠ v := by
  simp [partners, List.mem_finRange]

private theorem partner_bound (g : Fin n → Fin n) (u : Fin n)
    (inv : ∀ i, g (g i) = i) (hu : g u ≠ u) :
    (partners g u).length + 2 ≤ (moved g).length := by
  have nd : (u :: g u :: partners g u).Nodup := by
    rw [List.nodup_cons, List.nodup_cons]
    have h1 : u ∉ partners g u := fun h => ((mem_partners g u u).mp h).2.2 rfl
    have h2 : g u ∉ partners g u := fun h => ((mem_partners g u _).mp h).2.1 rfl
    exact ⟨by simp [Ne.symm hu, h1], h2,
      filter_nodup (fun v => decide (g v ≠ v ∧ g u ≠ v ∧ u ≠ v)) _ (fin_nodup n)⟩
  have sub : u :: g u :: partners g u ⊆ moved g := by
    intro v hv
    apply (mem_moved g v).mpr
    rw [List.mem_cons, List.mem_cons] at hv
    rcases hv with h | h | h
    · rw [h]
      exact hu
    · rw [h, inv u]
      exact Ne.symm hu
    · exact ((mem_partners g u v).mp h).1
  exact nd.length_le_of_subset sub

theorem half_swap {π : Fin n → Fin n} (opt : Gain.optimum π)
    (hn : 54 ≤ n) (symm : ∀ i, π (turn i) = turn (π i)) :
    half phi n ≤ 3*(n-1) := by
  let u : Fin n := ⟨0, by omega⟩
  have hu : turn u ≠ u := by
    intro e
    have h := congrArg Fin.val e
    simp only [turn, u] at h
    omega
  let vs := partners turn u
  have hv : ∀ v ∈ vs, turn v ≠ v ∧ turn u ≠ v := by
    intro v h
    have e := (mem_partners turn u v).mp h
    exact ⟨e.1,e.2.1⟩
  have len : vs.length ≤ n-1 := by
    have a : vs.length + 2 ≤ (moved (n:=n) turn).length :=
      partner_bound turn u turn_twice hu
    have b : (moved (n:=n) turn).length ≤ n := by
      unfold moved
      simpa only [List.length_finRange] using
        (List.length_filter_le (fun v : Fin n => decide (turn v ≠ v)) (List.finRange n))
    omega
  refine half_necessary opt u symm hu vs hv len ?_
  intro q hq
  unfold halfTerm
  by_cases big : n ≤ 2*q
  · rw [if_pos big]
    obtain ⟨old, size, seen⟩ := half_labels opt.1 symm big
    let excluded := [(π (turn u)).val, n/2]
    have cover : ∀ y, 0 ≤ y → y < n →
        y ∈ excluded ∨ y = (π u).val ∨ ∃ v ∈ vs, y = (π v).val := by
      intro y _ hy
      obtain ⟨σ, _, right⟩ := inverse_of_legal opt.1
      let v := σ ⟨y,hy⟩
      have eq : y = (π v).val := (congrArg Fin.val (right ⟨y,hy⟩)).symm
      by_cases f : turn v = v
      · have fixed : turn (π v) = π v := (symm v).symm.trans (congrArg π f)
        have h := congrArg Fin.val fixed
        have l := (π v).isLt
        simp only [turn] at h
        have ey : y = n/2 := by omega
        exact Or.inl (by simp [excluded, ey])
      by_cases m : turn u = v
      · exact Or.inl (by simp [excluded, m, eq])
      by_cases j : u = v
      · exact Or.inr (Or.inl (by rw [j]; exact eq))
      exact Or.inr (Or.inr ⟨v, (mem_partners turn u v).mpr ⟨f,m,j⟩, eq⟩)
    let w : Fin n := ⟨q,hq⟩
    have hx : w.val = u.val + q := (Nat.zero_add q).symm
    have h := Rows.row_count π u w 0 q (by omega) hx (by omega)
      (Nat.zero_le _) vs excluded old cover seen
    have ex : excluded.length = 2 := rfl
    omega
  · rw [if_neg big]
    exact Nat.zero_le _

private theorem values_nodup (xs : List (Fin n)) (h : xs.Nodup) :
    (xs.map Fin.val).Nodup := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih ht⟩
    intro h
    obtain ⟨j,hj,he⟩ := List.mem_map.mp h
    have e : j = i := Fin.ext he
    exact hn (e ▸ hj)

private def fixedFrom (π : Fin n → Fin n) (lo : Nat) :=
  (List.finRange n).filter (fun i => decide (lo ≤ i.val ∧ π i = i))

private theorem mem_fixed (π : Fin n → Fin n) (lo : Nat) (i : Fin n) :
    i ∈ fixedFrom π lo ↔ lo ≤ i.val ∧ π i = i := by
  simp [fixedFrom, List.mem_finRange]

/-- All the moved indices lie in [lo,n), disjoint from the fixed ones. -/
private theorem support_length (π : Fin n → Fin n) (lo : Nat)
    (support : ∀ i, π i ≠ i → lo ≤ i.val) :
    (moved π).length + (fixedFrom π lo).length ≤ n-lo := by
  let xs := moved π ++ fixedFrom π lo
  have nd : xs.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨filter_nodup (fun i => decide (π i ≠ i)) _ (fin_nodup n),
      filter_nodup (fun i => decide (lo ≤ i.val ∧ π i = i)) _ (fin_nodup n), ?_⟩
    intro a ha b hb eq
    subst b
    exact ((mem_moved π a).mp ha) ((mem_fixed π lo a).mp hb).2
  have sub : xs.map Fin.val ⊆ (List.range (n-lo)).map (fun z => lo+z) := by
    intro y hy
    obtain ⟨i, hi, eq⟩ := List.mem_map.mp hy
    have ge : lo ≤ i.val := by
      rcases List.mem_append.mp hi with h | h
      · exact support i ((mem_moved π i).mp h)
      · exact ((mem_fixed π lo i).mp h).1
    have lt := i.isLt
    exact List.mem_map.mpr ⟨i.val-lo, List.mem_range.mpr (by omega), by omega⟩
  have bound := (values_nodup xs nd).length_le_of_subset sub
  simpa only [xs, List.length_map, List.length_append, List.length_range] using bound

theorem support_count (π : Fin n → Fin n) (lo : Nat)
    (support : ∀ i, π i ≠ i → lo ≤ i.val) : (moved π).length ≤ n-lo := by
  have := support_length π lo support
  omega

theorem diagonal_swap {π : Fin n → Fin n} (opt : Gain.optimum π)
    (hn : 6 ≤ n) (hinv : ∀ i, π (π i) = i) (u : Fin n) (hu : π u ≠ u)
    (support : ∀ i, π i ≠ i → u.val ≤ i.val ∧ i.val ≤ n-1-u.val) :
    diag phi (n-1-u.val) (moved π).length ≤ (moved π).length-2 := by
  let B := n-1-u.val
  let vs := partners π u
  have hv : ∀ v ∈ vs, π v ≠ v ∧ π u ≠ v := by
    intro v h
    have e := (mem_partners π u v).mp h
    exact ⟨e.1,e.2.1⟩
  have len : vs.length ≤ (moved π).length-2 := by
    have a : vs.length + 2 ≤ (moved π).length := partner_bound π u hinv hu
    omega
  have us := support u hu
  have ul := u.isLt
  refine diagonal_necessary hn opt u hinv hu B (moved π).length vs hv len ?_
  intro q hq
  unfold diagTerm
  by_cases big : B < 2*q
  · rw [if_pos big]
    have qbig : 1 < q := by unfold B at big; omega
    obtain ⟨old, size, seen⟩ := support_labels hinv (lo:=u.val) (B:=B) rfl support qbig big
    let excluded := u.val :: (fixedFrom π u.val).map Fin.val
    have cover : ∀ y, u.val ≤ y → y < n →
        y ∈ excluded ∨ y = (π u).val ∨ ∃ v ∈ vs, y = (π v).val := by
      intro y hy lt
      let t : Fin n := ⟨y,lt⟩
      by_cases f : π t = t
      · have mem : t ∈ fixedFrom π u.val := (mem_fixed π _ t).mpr ⟨hy,f⟩
        exact Or.inl (List.mem_cons.mpr (Or.inr (List.mem_map.mpr ⟨t,mem,rfl⟩)))
      by_cases e : u = t
      · have ey : y = u.val := congrArg Fin.val e.symm
        exact Or.inl (List.mem_cons.mpr (Or.inl ey))
      by_cases m : u = π t
      · have h := (congrArg π m).trans (hinv t)
        exact Or.inr (Or.inl (congrArg Fin.val h.symm))
      have diff : π (π t) ≠ π t := by rw [hinv t]; exact Ne.symm f
      have sep : π u ≠ π t := fun h => e (opt.1 u t h)
      exact Or.inr (Or.inr ⟨π t, (mem_partners π _ _).mpr ⟨diff,sep,m⟩,
        congrArg Fin.val (hinv t).symm⟩)
    have lt : u.val + q < n := by unfold B at hq; omega
    let w : Fin n := ⟨u.val+q,lt⟩
    have hs : u.val ≤ (π w).val := by
      by_cases h : π w = w
      · rw [h]
        exact Nat.le_add_right _ _
      · exact (support (π w) (by rw [hinv w]; exact Ne.symm h)).1
    have h := Rows.row_count π u w u.val q qbig rfl (Nat.le_of_lt lt)
      hs vs excluded old cover seen
    have sums := support_length π u.val (fun i hi => (support i hi).1)
    have ex : excluded.length = (fixedFrom π u.val).length + 1 := by
      simp [excluded]
    unfold cost
    have small : phi q ≤ q := by
      unfold phi
      have haux (b : Nat) : total (fun a => if Nat.gcd a q = 1 then 1 else 0) b ≤ b := by
        induction b with
        | zero => exact Nat.le_refl _
        | succ b ih =>
          rw [total_succ _ b]
          split <;> omega
      exact haux q
    have be : B = n-1-u.val := rfl
    omega
  · rw [if_neg big]
    exact Nat.zero_le _

end RookSwap.Local
