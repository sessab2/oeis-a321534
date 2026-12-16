import HexQueens

/-!
# Independent reflections at all parent queens

A seven-cell replacement has the same set of values on each axis after
reflection. Different parent cells can therefore choose their orientations
independently. Coordinates and counts are as in HexQueens.lean.
-/

namespace HexQueens

abbrev Orientation := Cell → Bool

def replaceAll (P : Board) (f : Orientation) : Board :=
  fun x => ∃ p i, P p ∧ join p (dot (f p) i) = x

set_option maxHeartbeats 2000000 in
private theorem same_digit (a : Axis) (u v : Bool) (i j : Fin 7)
    (e : line a (dot u i) % 7 = line a (dot v j) % 7) :
    line a (dot u i) = line a (dot v j) := by
  revert e j i v u
  cases a <;> decide +kernel

private def cluster (f : Orientation) (p : Cell) :=
  List.ofFn (fun i => join p (dot (f p) i))

private theorem cluster_nodup (f : Orientation) (p : Cell) : (cluster f p).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [cluster, List.getElem_ofFn]
  intro e
  have he := congrArg Fin.val (join_unique e).2.1
  simp only at he
  omega

private theorem pieces (f : Orientation) (l : List Cell) (d : l.Nodup) :
    (l.flatMap (cluster f)).Nodup ∧ (l.flatMap (cluster f)).length = 7*l.length := by
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨notin,nd⟩ := List.nodup_cons.mp d
    obtain ⟨hd,hl⟩ := ih nd
    rw [List.flatMap_cons, List.nodup_append, List.length_append, hl, List.length_cons]
    refine ⟨⟨cluster_nodup _ _,hd,?_⟩,?_⟩
    · intro x hx y hy e
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
      obtain ⟨q,hq,h⟩ := List.mem_flatMap.mp hy
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp h
      exact notin ((join_unique e).1.symm ▸ hq)
    · simp only [cluster, List.length_ofFn]
      omega

theorem replaceAll_legal {n : Nat} {P : Board} (h : Legal n P) (f : Orientation) :
    Legal (7*n-3) (replaceAll P f) := by
  constructor
  · rintro x ⟨p,i,hp,rfl⟩
    exact join_inside (h.onBoard p hp) _ _
  · rintro a x y ⟨p,i,hp,rfl⟩ ⟨q,j,hq,rfl⟩ e
    rw [line_join, line_join] at e
    have same := same_digit a (f p) (f q) i j (by omega)
    have pq := h.safe a p q hp hq (by omega)
    subst q
    exact (expand_legal h (f p)).safe a _ _
      ⟨p,i,hp,rfl⟩ ⟨p,j,hq,rfl⟩ (by rw [line_join, line_join, same])
  · obtain ⟨l,nd,len,mem⟩ := h.size
    obtain ⟨d,e⟩ := pieces f l nd
    refine ⟨l.flatMap (cluster f), d, ?_, ?_⟩
    · omega
    · intro p
      simp only [List.mem_flatMap, cluster, List.mem_ofFn, mem, replaceAll]
      exact ⟨fun ⟨q,hq,i,e⟩ => ⟨q,i,hq,e⟩, fun ⟨q,i,hq,e⟩ => ⟨q,hq,i,e⟩⟩


/-- Reading any noncentral digit determines the parent and that parent's choice. -/
private theorem decode_digit {P Q : Board} {f g : Orientation}
    (e : replaceAll P f = replaceAll Q g) {p : Cell} (hp : P p) :
    Q p ∧ f p = g p := by
  have hit : replaceAll Q g (join p (dot (f p) 1)) :=
    e ▸ (show replaceAll P f _ from ⟨p,1,hp,rfl⟩)
  obtain ⟨q,j,hq,h⟩ := hit
  obtain ⟨he,_,hd⟩ := join_unique h.symm
  subst q
  exact ⟨hq,hd.resolve_right (by decide)⟩

private theorem read_parent {P Q : Board} {f g : Orientation}
    (e : replaceAll P f = replaceAll Q g) : P = Q := by
  funext p
  apply propext
  exact ⟨fun hp => (decode_digit e hp).1,fun hq => (decode_digit e.symm hq).1⟩

private def Disagree (l : List Cell) (f g : Orientation) : Prop :=
  ∃ p, p ∈ l ∧ f p ≠ g p

private theorem all_choices (l : List Cell) (d : l.Nodup) :
    ∃ fs : List Orientation, fs.length = 2^l.length ∧ fs.Pairwise (Disagree l) := by
  induction l with
  | nil => exact ⟨[fun _ => false], rfl, by simp⟩
  | cons p l ih =>
    obtain ⟨notin,nd⟩ := List.nodup_cons.mp d
    obtain ⟨fs,fl,fd⟩ := ih nd
    let put := fun (b : Bool) (f : Orientation) (q : Cell) => if q = p then b else f q
    have side : ∀ b, (fs.map (put b)).Pairwise (Disagree (p :: l)) := by
      intro b
      apply List.Pairwise.map (put b) _ fd
      rintro f g ⟨q,hq,ne⟩
      have h : q ≠ p := fun e => notin (e ▸ hq)
      exact ⟨q,List.mem_cons.mpr (.inr hq),by simpa [put,h] using ne⟩
    refine ⟨fs.map (put false) ++ fs.map (put true), ?_, ?_⟩
    · rw [List.length_append,List.length_map,List.length_map,fl,List.length_cons,Nat.pow_succ]
      omega
    · refine List.pairwise_append.mpr ⟨side _,side _,?_⟩
      intro f hf g hg
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hf
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hg
      exact ⟨p,List.mem_cons_self,by simp [put]⟩

private theorem many_boards {n : Nat} (l : List Board)
    (nd : l.Nodup) (leg : ∀ P, P ∈ l → Legal n P) :
    ∃ m : List Board, m.Nodup ∧ m.length = l.length * 2^(2*n-1) ∧
      ∀ Q, Q ∈ m → ∃ P, P ∈ l ∧ ∃ f, Q = replaceAll P f := by
  induction l with
  | nil => exact ⟨[],by simp,by simp,by simp⟩
  | cons P l ih =>
    rw [List.nodup_cons] at nd
    have h := leg P List.mem_cons_self
    obtain ⟨cells,d,len,mem⟩ := h.size
    obtain ⟨fs,fl,fd⟩ := all_choices cells d
    have pd : (fs.map (replaceAll P)).Nodup := by
      rw [List.nodup_iff_pairwise_ne]
      apply List.Pairwise.map _ _ fd
      rintro f g ⟨p,hp,ne⟩ e
      exact ne (decode_digit e ((mem p).mp hp)).2
    obtain ⟨qs,qd,ql,qm⟩ := ih nd.2 (fun Q hQ => leg Q (List.mem_cons.mpr (.inr hQ)))
    refine ⟨fs.map (replaceAll P) ++ qs, ?_, ?_, ?_⟩
    · refine List.nodup_append.mpr ⟨pd,qd,?_⟩
      intro X hx Y hy e
      obtain ⟨f,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨Q,hq,g,rfl⟩ := qm Y hy
      exact nd.1 (read_parent e ▸ hq)
    · rw [List.length_append,List.length_map,fl,len,ql,List.length_cons,
          Nat.add_mul,Nat.one_mul,Nat.add_comm]
    · intro X hx
      rcases List.mem_append.mp hx with hit|hit
      · obtain ⟨f,_,rfl⟩ := List.mem_map.mp hit
        exact ⟨P,List.mem_cons_self,f,rfl⟩
      · obtain ⟨Q,hq,g,hg⟩ := qm _ hit
        exact ⟨Q,List.mem_cons.mpr (.inr hq),g,hg⟩

/-- Every occupied cell of every parent contributes an independent bit. -/
theorem independent_growth (n : Nat) : 2^(2*n-1) * A n ≤ A (7*n-3) := by
  obtain ⟨m,d,e,h⟩ := many_boards (boards n)
    (boards_nodup n) (fun _ hp => boards_mem.mp hp)
  unfold A
  rw [Nat.mul_comm,← e]
  apply le_of_inclusion d
  intro Q hQ
  obtain ⟨P,hP,f,rfl⟩ := h _ hQ
  exact boards_mem.mpr (replaceAll_legal (boards_mem.mp hP) f)

#print axioms independent_growth

end HexQueens
