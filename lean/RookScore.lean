import RookGain
import RookBounds

/-!
Upper bound (3). Every nondiagonal direction consumes four distinct
ordered pairs of columns. The list of possible pairs has at most
r(2n-r-2) entries when r indices are moved by the involution.
-/
namespace RookScore
open RookSwap RookSwap.Gain RookBounds

variable {n : Nat}

private theorem splitAt {α : Type} (a : α) (xs : List α) (h : a ∈ xs) :
    ∃ l r, xs = l ++ a :: r := by
  induction xs with
  | nil => simp at h
  | cons b bs ih =>
    rcases List.mem_cons.mp h with e | h
    · exact ⟨[], bs, by rw [e] <;> rfl⟩
    · obtain ⟨l,r,eq⟩ := ih h
      exact ⟨b :: l,r,by rw [eq] <;> rfl⟩

private theorem cover {α : Type} {xs ys : List α} (nd : xs.Nodup)
    (mem : ∀ p ∈ xs, p ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨fresh, ns⟩ := List.nodup_cons.mp nd
    obtain ⟨l,r,eq⟩ := splitAt x ys (mem x (by simp))
    have sub : ∀ p ∈ xs, p ∈ l ++ r := by
      intro p hp
      have m := mem p (List.mem_cons.mpr (Or.inr hp))
      rw [eq, List.mem_append, List.mem_cons] at m
      apply List.mem_append.mpr
      rcases m with h | h | h
      · exact Or.inl h
      · exact False.elim (fresh (h ▸ hp))
      · exact Or.inr h
    have s := ih ns sub
    rw [eq]
    simp only [List.length_append, List.length_cons] at s ⊢
    omega

private theorem concat {α : Type} {xs ys : List α} (nx : xs.Nodup)
    (ny : ys.Nodup) (sep : ∀ p ∈ xs, p ∉ ys) : (xs ++ ys).Nodup := by
  induction xs with
  | nil => exact ny
  | cons x xs ih =>
    obtain ⟨fresh, nd⟩ := List.nodup_cons.mp nx
    apply List.nodup_cons.mpr
    exact ⟨fun h => (List.mem_append.mp h).elim fresh (sep x (by simp)),
      ih nd (fun p hp => sep p (List.mem_cons.mpr (Or.inr hp)))⟩

private theorem partition {α : Type} (xs : List α) (f : α → Bool) :
    (xs.filter f).length + (xs.filter (fun i => !(f i))).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons i ys ih =>
    cases h : f i <;> simp [h] <;> omega

private def moved (π : Fin n → Fin n) :=
  (List.finRange n).filter fun x => decide (π x ≠ x)

private def slots (π : Fin n → Fin n) (i : Fin n) :=
  if π i = i then moved π
  else (List.finRange n).filter fun j => decide (i ≠ j ∧ π i ≠ j)

private def pool (π : Fin n → Fin n) (xs : List (Fin n)) :=
  xs.flatMap fun i => (slots π i).map fun j => (i,j)

private theorem slots_length (π : Fin n → Fin n) (i : Fin n) (h : π i ≠ i) :
    (slots π i).length ≤ n-2 := by
  let f := fun j => decide (i ≠ j ∧ π i ≠ j)
  have hit : ∀ x ∈ [i,π i], x ∈ (List.finRange n).filter (fun j => !(f j)) := by
    intro x hx
    simp at hx
    rcases hx with rfl | rfl <;> simp [f, List.mem_finRange]
  have s := cover (xs:=[i,π i]) (by simp [Ne.symm h]) hit
  have t := partition (List.finRange n) f
  rw [List.length_finRange] at t
  unfold slots
  rw [if_neg h]
  change ((List.finRange n).filter f).length ≤ n-2
  change 2 ≤ _ at s
  omega

private theorem pool_size (π : Fin n → Fin n) (xs : List (Fin n)) :
    let a := (xs.filter (fun i => decide (π i ≠ i))).length
    (pool π xs).length + a * (moved π).length ≤
      a*(n-2) + xs.length*(moved π).length := by
  induction xs with
  | nil => simp [pool]
  | cons i xs ih =>
    dsimp only at ih ⊢
    have eq : (pool π (i :: xs)).length = (slots π i).length + (pool π xs).length := by
      simp [pool]
    rw [eq, List.length_cons, Nat.add_mul xs.length 1, Nat.one_mul]
    by_cases h : π i = i
    · have e : (slots π i).length = (moved π).length := by simp [slots,h]
      have eqf : ((i :: xs).filter fun x => decide (π x ≠ x)).length =
          (xs.filter fun x => decide (π x ≠ x)).length := by simp [h]
      rw [eqf, e]
      omega
    · have hl := slots_length π i h
      have e : ((i :: xs).filter fun x => decide (π x ≠ x)).length =
          (xs.filter fun x => decide (π x ≠ x)).length + 1 := by simp [h]
      rw [e, Nat.add_mul _ 1 (moved π).length, Nat.add_mul _ 1 (n-2), Nat.one_mul, Nat.one_mul]
      omega

private theorem pool_mem {π : Fin n → Fin n} (hinv : ∀ i, π (π i) = i)
    (i j : Fin n) (ne : i ≠ j) (nd : dir π i j ≠ (1,1)) :
    (i,j) ∈ pool π (List.finRange n) := by
  unfold pool
  apply List.mem_flatMap.mpr
  refine ⟨i,List.mem_finRange i,List.mem_map.mpr ⟨j,?_,rfl⟩⟩
  unfold slots
  by_cases hx : π i = i
  · have hy : π j ≠ j := by
      intro e
      apply nd
      unfold dir
      rw [hx,e]
      exact normalize_diag (gap_pos ne)
    rw [if_pos hx]
    unfold moved
    exact List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true hy⟩
  · have hxy : π i ≠ j := by
      intro e
      apply nd
      rw [← e]
      exact dir_partner π hinv i hx
    rw [if_neg hx]
    exact List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true (And.intro ne hxy)⟩

private theorem orbit {π : Fin n → Fin n} (hinv : ∀ i, π (π i) = i)
    {d : Direction} (hd : present π d) (nd : d ≠ (1,1)) :
    ∃ ps : List (Fin n × Fin n), ps.Nodup ∧ ps.length = 4 ∧
      ∀ p ∈ ps, p ∈ pool π (List.finRange n) ∧ dir π p.1 p.2 = d := by
  obtain ⟨i,j,ne,e⟩ := hd
  have n1 : π i ≠ π j := by
    intro h
    have h' := congrArg π h
    rw [hinv,hinv] at h'
    exact ne h'
  have n2 : π i ≠ j := by
    intro h
    apply nd
    have hi : π i ≠ i := fun eq => ne (eq.symm.trans h)
    rw [← e, ← h]
    exact dir_partner π hinv i hi
  have n3 : π j ≠ i := by
    intro h
    apply n2
    rw [← h,hinv]
  have n4 : ¬(i = π i ∧ j = π j) := by
    rintro ⟨h,g⟩
    apply nd
    rw [← e]
    unfold dir
    rw [← h, ← g]
    exact normalize_diag (gap_pos ne)
  have n5 : ¬(j = π j ∧ i = π i) := fun h => n4 ⟨h.2,h.1⟩
  have f : dir π (π i) (π j) = d := by
    rw [← e]
    unfold dir
    rw [hinv,hinv]
    exact normalize_comm _ _
  have mem (x y : Fin n) (h : x ≠ y) (q : dir π x y = d) :
      (x,y) ∈ pool π (List.finRange n) ∧ dir π x y = d :=
    ⟨pool_mem hinv x y h (fun he => nd (q.symm.trans he)),q⟩
  refine ⟨[(i,j),(j,i),(π i,π j),(π j,π i)],?_,rfl,?_⟩
  · simp only [List.nodup_cons, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
        List.nodup_nil]
    simp [ne,n1,n2.symm,n3.symm,n4,n5]
  · intro p hp
    simp at hp
    rcases hp with eq | eq | eq | eq <;> rw [eq]
    · exact mem i j ne e
    · exact mem j i ne.symm ((dir_comm π j i).trans e)
    · exact mem (π i) (π j) n1 f
    · exact mem (π j) (π i) n1.symm ((dir_comm π (π j) (π i)).trans f)

private theorem extract {π : Fin n → Fin n} (hinv : ∀ i, π (π i) = i)
    (ds : List Direction) (nd : ds.Nodup) (hs : ∀ d ∈ ds, present π d) :
    ∃ ps : List (Fin n × Fin n), ps.Nodup ∧
      4*ds.length ≤ ps.length + (if (1,1) ∈ ds then 4 else 0) ∧
      ∀ p ∈ ps, p ∈ pool π (List.finRange n) ∧ dir π p.1 p.2 ∈ ds := by
  induction ds with
  | nil => exact ⟨[], by simp, by simp, by simp⟩
  | cons d ds ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    obtain ⟨ps,np,sz,mem⟩ := ih rest (fun x hx => hs x (List.mem_cons.mpr (Or.inr hx)))
    by_cases hd : d = (1,1)
    · subst d
      refine ⟨ps,np,?_,fun p hp => ⟨(mem p hp).1,List.mem_cons.mpr (Or.inr (mem p hp).2)⟩⟩
      rw [if_neg fresh] at sz
      rw [if_pos (by simp), List.length_cons]
      omega
    · obtain ⟨qs,nq,ql,qm⟩ := orbit hinv (hs d (by simp)) hd
      have sep : ∀ p ∈ qs, p ∉ ps := by
        intro p hp h
        have hh := (mem p h).2
        rw [(qm p hp).2] at hh
        exact fresh hh
      refine ⟨qs ++ ps,concat nq np sep,?_,?_⟩
      · rw [List.length_cons, List.length_append, ql]
        simp only [List.mem_cons, Ne.symm hd, false_or]
        omega
      · intro p hp
        rcases List.mem_append.mp hp with h | h
        · exact ⟨(qm p h).1,List.mem_cons.mpr (Or.inl (qm p h).2)⟩
        · exact ⟨(mem p h).1,List.mem_cons.mpr (Or.inr (mem p h).2)⟩

theorem score_bound {π : Fin n → Fin n} (hn : 2 ≤ n) (hinv : ∀ i, π (π i) = i) :
    score π ≤ scoreLimit n ((List.finRange n).filter (fun i => decide (π i ≠ i))).length := by
  obtain ⟨ps,nd,sz,mem⟩ := extract hinv (directions π) (nodup_distinct (raw π))
    (fun d hd => (mem_directions π d).mp hd)
  have h := cover nd (fun p hp => (mem p hp).1)
  let r := (moved π).length
  have b := pool_size π (List.finRange n)
  change (pool π (List.finRange n)).length + r*r ≤ r*(n-2) + (List.finRange n).length*r at b
  rw [List.length_finRange, Nat.mul_comm n r, Nat.mul_sub, Nat.mul_comm r 2] at b
  have eq : r*(2*n-r-2) = 2*(r*n) - r*r - 2*r := by
    rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_left_comm r 2, Nat.mul_comm r 2]
  change (directions π).length ≤ 1+r*(2*n-r-2)/4
  rw [eq]
  have low : 2*r ≤ r*n := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left r hn
  split at sz <;> omega

end RookScore
