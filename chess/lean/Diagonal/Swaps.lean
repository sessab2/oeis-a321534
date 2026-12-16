import Diagonals

/-!
# The exact minimum over single interchanges

Here the divisor optimum is proved unconditionally for the family obtained by
swapping two rows of the identity board, for every order at least four.
The proof only uses the star formula and geometry from Diagonals.lean.
-/
namespace Diagonal

def swap (u v : Nat) : Board := fun i =>
  if i = u then v else if i = v then u else i

def swapScore (n u v : Nat) := (directions n (swap u v)).length
def answer (n : Nat) := min (prediction (radii n)) (prediction (radii (n+1)))

variable {u v i j n k x : Nat} {l : Label}

theorem swap_valid (uv : u < v) (vn : v < n) :
    (∀ i, i < n → swap u v i < n) ∧
    (∀ i, i < n → ∀ j, j < n → swap u v i = swap u v j → i = j) := by
  unfold swap
  constructor
  · intro i hi; split <;> try split <;> omega
    omega
  · intro i hi j hj e; repeat
      first | split at e | omega

private theorem dist_comm (i j : Nat) : dist i j = dist j i := by
  unfold dist; omega

private theorem diag_dist (ne : i ≠ j) : ratio (dist i j) (dist i j) = axis := by
  unfold axis
  rw [ratio_sorted (Nat.le_refl _), reduce_eq (by unfold dist; omega) (by decide)]
  simp

private theorem swap_u (u v : Nat) : swap u v u = v := by simp [swap]
private theorem swap_v (h : u < v) : swap u v v = u := by simp [swap, Nat.ne_of_gt h]
private theorem fixed (a : i ≠ u) (b : i ≠ v) : swap u v i = i := by simp [swap,a,b]

def fromFixed (u v i : Nat) := ratio (dist i u) (dist i v)

private theorem labels (uv : u < v) (vn : v < n) :
    l ∈ directions n (swap u v) ↔
    l = axis ∨ ∃ i, i < n ∧ i ≠ u ∧ i ≠ v ∧ fromFixed u v i = l := by
  rw [mem_directions]
  constructor
  · rintro ⟨i,hi,j,hj,ne,rfl⟩
    unfold between
    by_cases a : i = u
    · subst i
      rw [swap_u]
      by_cases d : j = v
      · subst j
        rw [swap_v uv,dist_comm v u]
        exact .inl (diag_dist (by omega))
      rw [fixed ne d,dist_comm u j,dist_comm v j]
      exact .inr ⟨_,hj,ne,d,rfl⟩
    by_cases b : i = v
    · subst i
      rw [swap_v uv]
      by_cases c : j = u
      · subst j
        rw [swap_u,dist_comm u v]
        exact .inl (diag_dist (by omega))
      rw [fixed c ne,dist_comm v j,dist_comm u j,ratio_symm]
      exact .inr ⟨_,hj,c,ne,rfl⟩
    rw [fixed a b]
    by_cases c : j = u
    · subst j; rw [swap_u]
      exact .inr ⟨_,hi,a,b,rfl⟩
    by_cases d : j = v
    · subst j; rw [swap_v uv,ratio_symm]
      exact .inr ⟨_,hi,a,b,rfl⟩
    rw [fixed c d]
    exact .inl (diag_dist (by omega))
  · rintro (rfl|⟨i,hi,a,b,rfl⟩)
    · refine ⟨u,by omega,v,vn,by omega,?_⟩
      unfold between; rw [swap_u,swap_v uv,dist_comm v u]; exact diag_dist (by omega)
    · refine ⟨i,hi,u,by omega,Ne.symm a,?_⟩
      unfold between; rw [fixed a b,swap_u]; rfl

theorem center_compare (uv : u < v) (vn : v < n) (fit : u+v+k < n)
    {m : Nat} (center : u+k+(v+k)+1 = m) :
    swapScore m (u+k) (v+k) ≤ swapScore n u v := by
  apply subset_size (unique_nodup _)
  intro l hl
  rw [labels uv vn]
  change l ∈ directions m (swap (u+k) (v+k)) at hl
  rw [labels (show u+k < v+k by omega) (by omega)] at hl
  rcases hl with a|⟨i,hi,a,b,rfl⟩
  · exact .inl a
  right
  by_cases h : i < k
  · refine ⟨u+v+k-i,by omega,by omega,by omega,?_⟩
    unfold fromFixed; rw [ratio_symm]
    congr 1 <;> unfold dist <;> omega
  · refine ⟨i-k,by omega,by omega,by omega,?_⟩
    unfold fromFixed
    congr 1 <;> unfold dist <;> omega

theorem reversed_compare (uv : u < v) (vn : v < n) :
    swapScore n (n-1-v) (n-1-u) ≤ swapScore n u v := by
  apply subset_size (unique_nodup _)
  intro l hl
  rw [labels uv vn]
  change l ∈ directions n (swap (n-1-v) (n-1-u)) at hl
  rw [labels (show n-1-v < n-1-u by omega) (by omega)] at hl
  rcases hl with a|⟨i,hi,a,b,rfl⟩
  · exact .inl a
  right
  refine ⟨n-1-i,by omega,by omega,by omega,?_⟩
  unfold fromFixed; rw [ratio_symm]
  congr 1 <;> unfold dist <;> omega


/-- Swapping opposite columns is exactly a one-radius board. -/
theorem centered (uv : u < v) (center : u+v+1 = n) :
    ∀ i, i < n → swap u v i = board n (one (radius n u)) i := by
  have hu : u < n := by omega
  have hv : v < n := by omega
  have e : mirror n u = v := by unfold mirror; omega
  have f : mirror n v = u := by unfold mirror; omega
  intro i hi
  by_cases a : i = u
  · subst i; simp [swap_u,board,one,e]
  by_cases b : i = v
  · subst i
    have rr : radius n v = radius n u := by rw [← e,radius_mirror hu]
    simp [swap_v uv,board,one,f,rr]
  have ne : radius n i ≠ radius n u := by
    intro t
    rcases radius_equal hi hu t with eq|eq
    · contradiction
    · exact b (eq.trans e)
  simp [board, one, ne, fixed a b]

theorem centered_formula (uv : u < v) (center : u+v+1 = n) :
    swapScore n u v + collisions (radii n) (radius n u) = n/2 := by
  have hu : u < n := by omega
  have hv : u ≠ mirror n u := by unfold mirror; omega
  have mem := radius_mem hu hv
  have h := star_formula (radii_nd n) (fun _ ha => (mem_radii.mp ha).1) mem
  unfold swapScore
  rw [directions_congr (centered uv center), geometric_score (by omega), score_one mem]
  exact h.trans (radii_len n)

theorem centered_lower (uv : u < v) (center : u+v+1 = n) :
    prediction (radii n) ≤ swapScore n u v := by
  have hu : u < n := by omega
  have hv : u ≠ mirror n u := by unfold mirror; omega
  obtain ⟨_,_,_,upper⟩ := exists_best (R := radii n) (by rw [radii_len]; omega)
  have := upper _ (radius_mem hu hv)
  have := centered_formula uv center
  unfold prediction; rw [radii_len]; omega

private theorem left_lower (uv : u < v) (vn : v < n) (h : u+v < n) :
    answer n ≤ swapScore n u v := by
  let k := (n-u-v)/2
  unfold answer
  by_cases t : u+k+(v+k)+1 = n
  · have b := center_compare uv vn (by unfold k; omega) t
    have s := centered_lower (show u+k < v+k by omega) t
    omega
  · have w : u+k+(v+k)+1 = n+1 := by unfold k at *; omega
    have b := center_compare uv vn (by unfold k at *; omega) w
    have s := centered_lower (show u+k < v+k by omega) w
    omega

/-- Every single transposition scores at least the smaller divisor prediction. -/
theorem lower (uv : u < v) (vn : v < n) :
    answer n ≤ swapScore n u v := by
  by_cases l : u+v < n
  · exact left_lower uv vn l
  · exact Nat.le_trans (left_lower (by omega) (by omega) (by omega))
      (reversed_compare uv vn)


/-- The outermost radius has no collisions. If it is optimal, 1 is optimal too. -/
private theorem inner_best (hn : 4 ≤ n) :
    ∃ x ∈ radii n, x < top n ∧ collisions (radii n) x = best (radii n) := by
  obtain ⟨x,hx,e,h⟩ := exists_best (R := radii n) (by rw [radii_len]; omega)
  by_cases inner : x < top n
  · exact ⟨x,hx,inner,e⟩
  have empty : (radii n).filter (paired (radii n) x) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro a ha
    obtain ⟨_,pa⟩ := List.mem_filter.mp ha
    obtain ⟨l,b,hb,eq⟩ := paired_iff.mp pa
    have := paired_larger (mem_radii.mp hx).1 l eq
    have := (mem_radii.mp hb).2.1
    omega
  have zero : collisions (radii n) x = 0 := by simp [collisions,empty]
  have on : 1 ∈ radii n := by rw [mem_radii]; unfold top; split <;> omega
  have one := h 1 on
  exact ⟨1,on,by unfold top; split <;> omega,by omega⟩

/-- We may attain the centered optimum while leaving both endpoints fixed. -/
private theorem centered_attains (hn : 4 ≤ n) :
    ∃ u v, 0 < u ∧ u < v ∧ u+v+1 = n ∧ swapScore n u v = prediction (radii n) := by
  obtain ⟨x,hx,inner,e⟩ := inner_best hn
  have bounds : 0 < sample n x ∧ sample n x < mirror n (sample n x) := by
    have h := mem_radii.mp hx
    unfold sample mirror left
    unfold top at inner
    split <;> split at inner <;> omega
  obtain ⟨pos,uv⟩ := bounds
  have center : sample n x + mirror n (sample n x) + 1 = n := by
    have := (sample_spec hx).1; unfold mirror; omega
  refine ⟨_,_,pos,uv,center,?_⟩
  have b := centered_formula uv center
  rw [(sample_spec hx).2,e] at b
  unfold prediction
  rw [radii_len]; omega

private theorem restrict_le (uv : u < v) (vn : v < n) :
    swapScore n u v ≤ swapScore (n+1) u v := by
  apply subset_size (unique_nodup _)
  intro l h
  change l ∈ directions n (swap u v) at h
  rw [labels uv vn] at h
  rw [labels uv (show v < n+1 by omega)]
  rcases h with e|⟨i,hi,a,b,r⟩
  · exact .inl e
  · exact .inr ⟨i,by omega,a,b,r⟩

/-- Exact optimum among ALL transpositions of the identity permutation. -/
theorem swap_minimum (hn : 4 ≤ n) :
    (∃ u v, u < v ∧ v < n ∧ swapScore n u v = answer n) ∧
    ∀ u v, u < v → v < n → answer n ≤ swapScore n u v := by
  refine ⟨?_, fun _ _ uv vn => lower uv vn⟩
  by_cases h : prediction (radii n) ≤ prediction (radii (n+1))
  · obtain ⟨u,v,_,uv,center,e⟩ := centered_attains hn
    exact ⟨u,v,uv,by omega,by unfold answer; omega⟩
  · obtain ⟨u,v,pos,uv,center,e⟩ := centered_attains (show 4 ≤ n+1 by omega)
    have vn : v < n := by omega
    have h₁ := restrict_le uv vn
    have h₂ := lower uv vn
    exact ⟨u,v,uv,vn,by unfold answer at *; omega⟩

#print axioms swap_minimum


theorem swap_mixed (hn : 4 ≤ n) (uv : u < v) (vn : v < n) : Mixed n (swap u v) := by
  refine ⟨⟨u,by omega,by rw [swap_u]; omega⟩,?_⟩
  by_cases e : u + v + 1 = n
  · by_cases a : u = 0
    · refine ⟨1,by omega,?_⟩
      rw [fixed (by omega) (by omega)]; unfold mirror; omega
    · refine ⟨0,by omega,?_⟩
      rw [fixed (by omega) (by omega)]; unfold mirror; omega
  · refine ⟨u,by omega,?_⟩
    rw [swap_u]; unfold mirror; omega

/-- A witness for the upper bound without any diagonal restriction. -/
theorem unrestricted_upper (hn : 4 ≤ n) :
    ∃ p : Board, (∀ i, i < n → p i < n) ∧
      (∀ i, i < n → ∀ j, j < n → p i = p j → i = j) ∧
      Mixed n p ∧ (directions n p).length = answer n := by
  obtain ⟨u,v,uv,vn,e⟩ := (swap_minimum hn).1
  obtain ⟨bounds,inj⟩ := swap_valid uv vn
  exact ⟨swap u v,bounds,inj,swap_mixed hn uv vn,e⟩

#print axioms unrestricted_upper


variable {p : Board} {w : Nat}

/-- All positions outside three specified columns are fixed. -/
def Supported (n u v w : Nat) (p : Board) : Prop :=
  ∀ i, i < n → i ≠ u → i ≠ v → i ≠ w → p i = i

private theorem spare (a b c d : Nat) :
    ∃ i, i < 5 ∧ i ≠ a ∧ i ≠ b ∧ i ≠ c ∧ i ≠ d := by
  by_cases z : 0 ≠ a ∧ 0 ≠ b ∧ 0 ≠ c ∧ 0 ≠ d
  · exact ⟨0,by decide,z⟩
  by_cases o : 1 ≠ a ∧ 1 ≠ b ∧ 1 ≠ c ∧ 1 ≠ d
  · exact ⟨1,by decide,o⟩
  by_cases t : 2 ≠ a ∧ 2 ≠ b ∧ 2 ≠ c ∧ 2 ≠ d
  · exact ⟨2,by decide,t⟩
  by_cases r : 3 ≠ a ∧ 3 ≠ b ∧ 3 ≠ c ∧ 3 ≠ d
  · exact ⟨3,by decide,r⟩
  exact ⟨4,by omega⟩

private theorem axis_four (uv : u < v) (vw : v < w) (wn : w < 4)
    (supp : Supported 4 u v w p)
    (cycle : (p u = w ∧ p v = u ∧ p w = v) ∨ (p u = v ∧ p v = w ∧ p w = u)) :
    axis ∈ directions 4 p := by
  have near : dist (p 0) (p 1) = 1 ∨ dist (p 1) (p 2) = 1 ∨ dist (p 2) (p 3) = 1 := by
    have h0 := supp 0 (by decide)
    have h1 := supp 1 (by decide)
    have h2 := supp 2 (by decide)
    have h3 := supp 3 (by decide)
    have opts : (u = 0 ∧ v = 1 ∧ w = 2) ∨ (u = 0 ∧ v = 1 ∧ w = 3) ∨
        (u = 0 ∧ v = 2 ∧ w = 3) ∨ (u = 1 ∧ v = 2 ∧ w = 3) := by omega
    rcases opts with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
      simp [dist] at h0 h1 h2 h3 ⊢ <;> omega
  rw [mem_directions]
  rcases near with h|h|h
  · refine ⟨0,by decide,1,by decide,by decide,?_⟩
    unfold between; rw [h]; rfl
  · refine ⟨1,by decide,2,by decide,by decide,?_⟩
    unfold between; rw [h]; rfl
  · refine ⟨2,by decide,3,by decide,by decide,?_⟩
    unfold between; rw [h]; rfl

private theorem cycle_axis (hn : 4 ≤ n) (uv : u < v) (vw : v < w) (wn : w < n)
    (supp : Supported n u v w p)
    (cycle : (p u = w ∧ p v = u ∧ p w = v) ∨ (p u = v ∧ p v = w ∧ p w = u)) :
    axis ∈ directions n p := by
  by_cases four : n = 4
  · subst n; exact axis_four uv vw wn supp cycle
  obtain ⟨a,ha,au,av,aw,_⟩ := spare u v w 0
  obtain ⟨b,hb,bu,bv,bw,ne⟩ := spare u v w a
  rw [mem_directions]
  refine ⟨a,by omega,b,by omega,ne,?_⟩
  unfold between
  rw [supp a (by omega) au av aw,supp b (by omega) bu bv bw]
  exact diag_dist (Ne.symm ne)

/-- A three-cycle contains every direction from the transposition of its extremes.
If the middle index used to supply a label, its reflection still does. -/
theorem cycle_bound (hn : 4 ≤ n) (uv : u < v) (vw : v < w) (wn : w < n)
    (supp : Supported n u v w p)
    (cycle : (p u = w ∧ p v = u ∧ p w = v) ∨ (p u = v ∧ p v = w ∧ p w = u)) :
    swapScore n u w ≤ (directions n p).length := by
  have ax := cycle_axis hn uv vw wn supp cycle
  have live : ∀ i, i < n → i ≠ u → i ≠ v → i ≠ w →
      fromFixed u w i ∈ directions n p := by
    intro i hi a b c
    rw [mem_directions]
    have f := supp i hi a b c
    rcases cycle with ⟨e,_,_⟩|⟨_,_,e⟩
    · refine ⟨i,hi,u,by omega,Ne.symm a,?_⟩
      unfold between; rw [f,e]; rfl
    · refine ⟨i,hi,w,wn,Ne.symm c,?_⟩
      unfold between; rw [f,e,ratio_symm]; rfl
  apply subset_size (unique_nodup _)
  intro l h
  change l ∈ directions n (swap u w) at h
  rw [labels (show u < w by omega) wn] at h
  rcases h with rfl|⟨i,hi,a,b,rfl⟩
  · exact ax
  by_cases mid : i = v
  · subst i
    by_cases center : u+w-v = v
    · have eq : fromFixed u w v = axis := by
        unfold fromFixed
        rw [show dist v w = dist v u by unfold dist; omega]
        exact diag_dist a
      rwa [eq]
    · have eq : fromFixed u w v = fromFixed u w (u+w-v) := by
        unfold fromFixed
        rw [ratio_symm]
        congr 1 <;> unfold dist <;> omega
      rw [eq]; exact live _ (by omega) (by omega) center (by omega)
  exact live i hi a mid b

/-- A board with at most three moved columns has score at least the swap minimum. -/
theorem three_lower (hn : 4 ≤ n) (uv : u < v) (vw : v < w) (wn : w < n)
    (supp : Supported n u v w p)
    (bounds : ∀ i, i < n → p i < n)
    (inj : ∀ i, i < n → ∀ j, j < n → p i = p j → i = j)
    (moved : ∃ i, i < n ∧ p i ≠ i) :
    answer n ≤ (directions n p).length := by
  have stays : ∀ i, i = u ∨ i = v ∨ i = w → p i = u ∨ p i = v ∨ p i = w := by
    intro i inside
    have hi : i < n := by omega
    by_cases fixed : p i = u ∨ p i = v ∨ p i = w
    · exact fixed
    have pi := bounds i hi
    have := inj (p i) pi i hi (supp _ pi (by omega) (by omega) (by omega))
    omega
  have su := stays u (by omega)
  have sv := stays v (by omega)
  have sw := stays w (by omega)
  have duv := inj u (by omega) v (by omega)
  have dvw := inj v (by omega) w wn
  have duw := inj u (by omega) w wn
  have diff : p u ≠ u ∨ p v ≠ v ∨ p w ≠ w := by
    obtain ⟨i,hi,a⟩ := moved
    by_cases z : i = u
    · subst i; omega
    by_cases y : i = v
    · subst i; omega
    by_cases x : i = w
    · subst i; omega
    exact (a (supp i hi z y x)).elim
  have opts : (p u = v ∧ p v = u ∧ p w = w) ∨ (p u = u ∧ p v = w ∧ p w = v) ∨
      (p u = w ∧ p v = v ∧ p w = u) ∨
      (p u = w ∧ p v = u ∧ p w = v) ∨ (p u = v ∧ p v = w ∧ p w = u) := by
    have ab : p u ≠ p v := fun h => Nat.ne_of_lt uv (duv h)
    have bc : p v ≠ p w := fun h => Nat.ne_of_lt vw (dvw h)
    have ac : p u ≠ p w := fun h => Nat.ne_of_lt (Nat.lt_trans uv vw) (duw h)
    rcases su with su|su|su <;> rcases sv with sv|sv|sv <;> rcases sw with sw|sw|sw <;>
      simp [su,sv,sw] at ab bc ac diff ⊢
  clear duv dvw duw su sv sw diff
  rcases opts with h|h|h|cycle
  · have e : ∀ i, i < n → p i = swap u v i := by
      intro i hi
      unfold swap
      by_cases a : i = u
      · subst i; simp [h]
      by_cases b : i = v
      · subst i; simp [h,a]
      by_cases c : i = w
      · subst i; simp [h,a,b]
      simp [a,b,supp _ hi a b c]
    rw [directions_congr e]; exact lower uv (by omega)
  · have e : ∀ i, i < n → p i = swap v w i := by
      intro i hi
      unfold swap
      by_cases b : i = v
      · subst i; simp [h]
      by_cases c : i = w
      · subst i; simp [h,b]
      by_cases a : i = u
      · subst i; simp [h,b,c]
      simp [b,c,supp _ hi a b c]
    rw [directions_congr e]; exact lower vw wn
  · have e : ∀ i, i < n → p i = swap u w i := by
      intro i hi
      unfold swap
      by_cases a : i = u
      · subst i; simp [h]
      by_cases c : i = w
      · subst i; simp [h,a]
      by_cases b : i = v
      · subst i; simp [h,a,c]
      simp [a,c,supp _ hi a b c]
    rw [directions_congr e]; exact lower (by omega) wn
  exact Nat.le_trans (lower (by omega) wn) (cycle_bound hn uv vw wn supp cycle)

#print axioms cycle_bound
#print axioms three_lower


/-- Permutation other than the identity and its reflection, with support
contained in some three columns. The set can be padded to size three. -/
def SmallBoard (n : Nat) (p : Board) : Prop :=
  (∀ i, i < n → p i < n) ∧
  (∀ i, i < n → ∀ j, j < n → p i = p j → i = j) ∧
  Mixed n p ∧
  ∃ u v w, u < v ∧ v < w ∧ w < n ∧ Supported n u v w p

theorem swap_small (hn : 4 ≤ n) (uv : u < v) (vn : v < n) :
    SmallBoard n (swap u v) := by
  obtain ⟨bounds,inj⟩ := swap_valid uv vn
  refine ⟨bounds,inj,swap_mixed hn uv vn,?_⟩
  by_cases h : 0 < u
  · exact ⟨0,u,v,h,uv,vn,fun _ _ _ a b => fixed a b⟩
  by_cases t : 1 < v
  · exact ⟨u,1,v,by omega,t,vn,fun _ _ a _ b => fixed a b⟩
  exact ⟨u,v,2,uv,by omega,by omega,fun _ _ a b _ => fixed a b⟩

/-- Exact optimum when at most three columns differ from the identity.
An optimal board can be chosen to move just two columns. -/
theorem small_support_minimum (hn : 4 ≤ n) :
    (∃ u v, u < v ∧ v < n ∧ SmallBoard n (swap u v) ∧ swapScore n u v = answer n) ∧
    ∀ p, SmallBoard n p → answer n ≤ (directions n p).length := by
  constructor
  · obtain ⟨u,v,uv,vn,e⟩ := (swap_minimum hn).1
    exact ⟨u,v,uv,vn,swap_small hn uv vn,e⟩
  · rintro p ⟨bounds,inj,mixed,u,v,w,uv,vw,wn,supp⟩
    exact three_lower hn uv vw wn supp bounds inj mixed.1

#print axioms small_support_minimum

end Diagonal
