import HexQueens

/-!
# Independent reflections at all parent queens

A seven-cell replacement has the same set of values on each axis after
reflection. Different parent cells can therefore choose their orientations
independently. Coordinates and counts are as in HexQueens.lean.
-/

namespace HexQueens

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

/-- Every occupied cell of every parent contributes an independent bit. -/
theorem independent_growth (n : Nat) : 2^(2*n-1) * A n ≤ A (7*n-3) := by
  rw [Nat.mul_comm]
  apply count_children (boards_nodup n) (fun P X => ∃ f, X = replaceAll P f)
  · rintro P Q _ ⟨f,rfl⟩ ⟨g,e⟩
    exact read_parent e
  · intro P hp
    have h := boards_mem.mp hp
    obtain ⟨cells,d,len,mem⟩ := h.size
    obtain ⟨fs,fl,fd⟩ := binary_choices cells d
    refine ⟨fs.map (replaceAll P), ?_, by rw [List.length_map, fl, len], ?_⟩
    · rw [List.nodup_iff_pairwise_ne]
      apply List.Pairwise.map _ _ fd
      rintro f g ⟨p,hp,ne⟩ e
      exact ne (decode_digit e ((mem p).mp hp)).2
    · intro X hx
      obtain ⟨f,_,rfl⟩ := List.mem_map.mp hx
      exact ⟨boards_mem.mpr (replaceAll_legal h f), f, rfl⟩

#print axioms independent_growth

end HexQueens
