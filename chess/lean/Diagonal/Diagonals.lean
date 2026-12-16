import Std

/-!
# Minimum folded directions on two diagonals

The vertices are the positive radii of the rooks, each colored by a choice of
diagonal. An edge between different colors contributes the ratio of the two
radii, folded into (0,1). The ordinary diagonal itself contributes one.

This file uses Lean 4.24.0 with its standard library. The only external
mathematical input to the final general statement is exposed as a hypothesis.
-/
namespace Diagonal

section Counting
variable {α β : Type} [DecidableEq β]

def unique : List β → List β
  | [] => []
  | b :: bs => if b ∈ bs then unique bs else b :: unique bs

@[simp] theorem mem_unique {b : β} {bs : List β} : b ∈ unique bs ↔ b ∈ bs := by
  induction bs with
  | nil => simp [unique]
  | cons x xs ih =>
    rw [unique]
    split <;> simp only [List.mem_cons, ih]
    · rename_i h; exact ⟨.inr, fun e => e.elim (fun q => q.symm ▸ h) id⟩

theorem unique_nodup (bs : List β) : (unique bs).Nodup := by
  induction bs with
  | nil => simp [unique]
  | cons x xs ih =>
    rw [unique]; split
    · exact ih
    · simp_all

theorem subset_size {bs cs : List β} (d : bs.Nodup)
    (s : ∀ x ∈ bs, x ∈ cs) : bs.length ≤ cs.length := by
  induction bs generalizing cs with
  | nil => simp
  | cons x xs ih =>
    have hx := s x (.head _)
    have h := ih (List.nodup_cons.mp d).2 (cs := cs.erase x) (by
      intro y hy
      have neq : y ≠ x := fun e => (List.nodup_cons.mp d).1 (e ▸ hy)
      exact (List.mem_erase_of_ne neq).mpr (s _ (.tail _ hy)))
    rw [List.length_erase_of_mem hx] at h
    have : 0 < cs.length := List.length_pos_of_mem hx
    simp only [List.length_cons]; omega

theorem mapped_bound {u v : α → β} {xs : List α}
    (inj : ∀ x ∈ xs, ∀ y ∈ xs, v x = v y → u x = u y) :
    (unique (xs.map u)).length ≤ (unique (xs.map v)).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    specialize ih (fun y hy z hz => inj y (.tail _ hy) z (.tail _ hz))
    have h : v x ∈ xs.map v → u x ∈ xs.map u := by
      intro h
      obtain ⟨y, hy, e⟩ := List.mem_map.mp h
      exact List.mem_map.mpr ⟨y, hy, inj y (.tail _ hy) x (.head _) e⟩
    simp only [List.map_cons, unique]
    split <;> split <;> simp_all <;> omega

omit [DecidableEq β] in
theorem nodup_mapped {u : α → β} {xs : List α} (d : xs.Nodup)
    (inj : ∀ x ∈ xs, ∀ y ∈ xs, u x = u y → x = y) : (xs.map u).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih (List.nodup_cons.mp d).2
      (fun y hy z hz => inj y (.tail _ hy) z (.tail _ hz))⟩
    intro h
    obtain ⟨y, hy, e⟩ := List.mem_map.mp h
    have eq := inj y (.tail _ hy) x (.head _) e
    exact (List.nodup_cons.mp d).1 (eq ▸ hy)

end Counting

abbrev Label := Nat × Nat
abbrev Color := Nat → Bool
abbrev Edge := Nat → Nat → Label

def star (f : Edge) (R : List Nat) (x : Nat) :=
  unique ((R.filter fun y => y != x).map (f x))

def cut (f : Edge) (R : List Nat) (c : Color) :=
  unique (R.flatMap fun x => (R.filter fun y => c y != c x).map (f x))

def UniqueEdges (f : Edge) (R : List Nat) (p : Nat) : Prop :=
  ∀ x ∈ R, x ≠ p → ∀ u ∈ R, ∀ v ∈ R, u ≠ v → f p x = f u v →
    (p = u ∧ x = v) ∨ (p = v ∧ x = u)

def Split (R : List Nat) (c : Color) : Prop :=
  ∃ x ∈ R, ∃ y ∈ R, c x ≠ c y

def Isolated (R : List Nat) (c : Color) : Prop :=
  ∃ x ∈ R, ∀ y ∈ R, c x = c y → x = y

variable {R : List Nat} {f : Edge} {c : Color} {p q x y : Nat}

@[simp] theorem mem_star {l : Label} :
    l ∈ star f R x ↔ ∃ y ∈ R, y ≠ x ∧ f x y = l := by
  simp [star, and_assoc]

@[simp] theorem mem_cut {l : Label} :
    l ∈ cut f R c ↔ ∃ x ∈ R, ∃ y ∈ R, c y ≠ c x ∧ f x y = l := by
  simp [cut, and_assoc]

theorem split_at (hs : Split R c) (v : Nat) : ∃ u ∈ R, c u ≠ c v := by
  obtain ⟨i, hi, j, hj, e⟩ := hs
  by_cases h : c i = c v
  · exact ⟨j,hj, fun q => e (h.trans q.symm)⟩
  · exact ⟨i,hi,h⟩

def redirected (f : Edge) (c : Color) (p x y : Nat) : Label :=
  if c y = c x then f p y else f x y

private theorem redirect_le (hp : p ∈ R) (hx : x ∈ R) (h : c x ≠ c p)
    (up : UniqueEdges f R p) :
    (star f R x).length ≤
    (unique ((R.filter fun y => y != x).map (redirected f c p x))).length := by
  apply mapped_bound
  intro y hy z hz eq
  simp only [List.mem_filter, bne_iff_ne] at hy hz
  unfold redirected at eq
  split at eq <;> split at eq
  · rename_i ey ez
    have ep : y ≠ p := fun b => h (ey.symm.trans (congrArg c b))
    rcases up y hy.1 ep p hp z hz.1 (fun b => h (ez.symm.trans (congrArg c b.symm))) eq
        with ⟨_,e⟩|⟨_,e⟩
    · rw [e]
    · contradiction
  · rename_i ey _
    have ep : y ≠ p := fun b => h (ey.symm.trans (congrArg c b))
    rcases up y hy.1 ep x hx z hz.1 (Ne.symm hz.2) eq with ⟨e,_⟩|⟨_,e⟩
    · exact (h (congrArg c e.symm)).elim
    · exact (hy.2 e).elim
  · rename_i _ ez
    have ep : z ≠ p := fun b => h (ez.symm.trans (congrArg c b))
    rcases up z hz.1 ep x hx y hy.1 (Ne.symm hy.2) eq.symm with ⟨e,_⟩|⟨_,e⟩
    · exact (h (congrArg c e.symm)).elim
    · exact (hz.2 e).elim
  · exact eq

private theorem redirect_into (hp : p ∈ R) (hx : x ∈ R) (h : c x ≠ c p)
    (f : Edge) (l : Label)
    (hl : l ∈ unique ((R.filter fun y => y != x).map (redirected f c p x))) :
    l ∈ cut f R c := by
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (mem_unique.mp hl)
  have hy' := (List.mem_filter.mp hy).1
  unfold redirected
  split
  · rename_i e; exact mem_cut.mpr ⟨_, hp, _, hy', (e ▸ h : c y ≠ c p), rfl⟩
  · rename_i e; exact mem_cut.mpr ⟨_, hx, _, hy', e, rfl⟩

theorem unique_vertex_bound (hs : Split R c) (hp : p ∈ R) (up : UniqueEdges f R p) :
    ∃ x ∈ R, (star f R x).length ≤ (cut f R c).length := by
  obtain ⟨x, hx, h⟩ := split_at hs p
  exact ⟨x,hx,Nat.le_trans (redirect_le hp hx h up)
    (subset_size (unique_nodup _) (redirect_into hp hx h f))⟩

private theorem strict_aux (hp : p ∈ R) (hx : x ∈ R) (h : c x ≠ c p)
    (up : UniqueEdges f R p) {l : Label} (lc : l ∈ cut f R c)
    (no : ∀ y ∈ R, y ≠ x → redirected f c p x y ≠ l) :
    (star f R x).length < (cut f R c).length := by
  have b := redirect_le hp hx h up
  have nd : (l :: unique ((R.filter fun y => y != x).map (redirected f c p x))).Nodup := by
    rw [List.nodup_cons]
    refine ⟨?_, unique_nodup _⟩
    simp only [mem_unique, List.mem_map, List.mem_filter, bne_iff_ne]
    rintro ⟨y,⟨hy,ne⟩,e⟩
    exact no y hy ne e
  have d := subset_size (cs := cut f R c) nd (by
    intro z hz
    rcases List.mem_cons.mp hz with rfl|t
    · exact lc
    · exact redirect_into hp hx h f z t)
  rw [List.length_cons] at d
  omega

theorem companion (hn : ¬ Isolated R c) (hx : x ∈ R) :
    ∃ y ∈ R, c y = c x ∧ y ≠ x := by
  apply Classical.byContradiction
  intro h
  exact hn ⟨x,hx, fun y hy e => Classical.byContradiction (fun ne =>
    h ⟨y,hy,e.symm,Ne.symm ne⟩)⟩

/-- A complete graph with two vertices whose incident labels are globally
unique has no minimum nontrivial two-color cut with ≥2 vertices on each side.
Redirect the monochromatic edges through one distinguished vertex. A second
distinguished vertex provides a fresh crossing label. -/
theorem strict_star (hs : Split R c) (hn : ¬ Isolated R c)
    (hp : p ∈ R) (hq : q ∈ R) (pq : p ≠ q)
    (up : UniqueEdges f R p) (uq : UniqueEdges f R q) :
    ∃ x ∈ R, (star f R x).length < (cut f R c).length := by
  by_cases same : c q = c p
  · obtain ⟨x, hx, h⟩ := split_at hs p
    obtain ⟨y, hy, cy, yx⟩ := companion hn hx
    have neq : c y ≠ c q := by rw [cy, same]; exact h
    have xq : x ≠ q := fun e => h ((congrArg c e).trans same)
    refine ⟨x,hx,strict_aux hp hx h up (l := f q y)
      (mem_cut.mpr ⟨_,hq,_,hy,neq,rfl⟩) ?_⟩
    intro z hz zx eq
    unfold redirected at eq
    split at eq
    · have zp : z ≠ p := by intro e; subst z; exact h (by symm; assumption)
      rcases uq y hy (fun e => neq (congrArg c e)) p hp z hz (Ne.symm zp) eq.symm
        with ⟨e,_⟩|⟨_,e⟩
      · exact pq e.symm
      · exact h (cy.symm.trans (congrArg c e))
    · rcases uq y hy (fun e => neq (congrArg c e)) x hx z hz (Ne.symm zx) eq.symm
        with ⟨e,_⟩|⟨_,e⟩
      · exact xq e.symm
      · exact yx e
  · obtain ⟨u, hu, cu, un⟩ := companion hn hp
    obtain ⟨v, hv, cv, vn⟩ := companion hn hq
    have vu : c v ≠ c u := by rw [cu, cv]; exact same
    have uv : u ≠ v := fun e => vu (congrArg c e.symm)
    refine ⟨q,hq,strict_aux hp hq same up (l := f u v)
      (mem_cut.mpr ⟨_,hu,_,hv,vu,rfl⟩) ?_⟩
    intro z hz zq eq
    unfold redirected at eq
    split at eq
    · have zp : z ≠ p := by intro e; subst z; exact same (by symm; assumption)
      rcases up z hz zp u hu v hv uv eq with ⟨e,_⟩|⟨e,_⟩
      · exact un e.symm
      · exact same (cv.symm.trans (congrArg c e.symm))
    · rcases uq z hz zq u hu v hv uv eq with ⟨e,_⟩|⟨e,_⟩
      · exact same ((congrArg c e).trans cu)
      · exact vn e.symm

/-- The representative of an ordered fraction after division by its gcd. -/
def reduce (a b : Nat) : Label := (a / a.gcd b, b / a.gcd b)

/-- Fold the reciprocal pair so the smaller radius comes first. -/
def ratio (x y : Nat) : Label := reduce (min x y) (max x y)

theorem ratio_symm (x y : Nat) : ratio x y = ratio y x := by
  unfold ratio
  rw [Nat.min_comm, Nat.max_comm]

private theorem normalized_eq {a b u v : Nat} (hb : 0 < b) (hv : 0 < v)
    (h₁ : a.Coprime b) (h₂ : u.Coprime v) (e : a*v = u*b) : (a,b) = (u,v) := by
  have h : b = v := Nat.dvd_antisymm
    (h₁.symm.dvd_of_dvd_mul_left (by rw [e]; exact Nat.dvd_mul_left ..))
    (h₂.symm.dvd_of_dvd_mul_left (by rw [← e]; exact Nat.dvd_mul_left ..))
  subst v
  exact Prod.ext (Nat.mul_right_cancel hb e) rfl

theorem reduce_eq {a b u v : Nat} (hb : 0 < b) (hv : 0 < v) :
    reduce a b = reduce u v ↔ a*v = u*b := by
  let g := a.gcd b
  let h := u.gcd v
  have pg : 0 < g := Nat.gcd_pos_of_pos_right a hb
  have ph : 0 < h := Nat.gcd_pos_of_pos_right u hv
  have ga : g*(a/g) = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have gb : g*(b/g) = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have hu : h*(u/h) = u := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have hq : h*(v/h) = v := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have la : g*h*((a/g)*(v/h)) = a*v := by
    rw [Nat.mul_mul_mul_comm, ga, hq]
  have lb : g*h*((u/h)*(b/g)) = u*b := by
    rw [Nat.mul_comm g h, Nat.mul_mul_mul_comm, hu, gb]
  change (a/g,b/g) = (u/h,v/h) ↔ _
  constructor
  · intro eq
    have ea : a/g = u/h := congrArg Prod.fst eq
    have eb : b/g = v/h := congrArg Prod.snd eq
    rw [← la, ← lb, ea, eb]
  · intro eq
    rw [← la, ← lb] at eq
    exact normalized_eq (Nat.div_pos (Nat.le_of_dvd hb (Nat.gcd_dvd_right ..)) pg)
      (Nat.div_pos (Nat.le_of_dvd hv (Nat.gcd_dvd_right ..)) ph)
      (Nat.coprime_div_gcd_div_gcd pg) (Nat.coprime_div_gcd_div_gcd ph)
      (Nat.mul_left_cancel (Nat.mul_pos pg ph) eq)

theorem ratio_sorted {a b : Nat} (h : a ≤ b) : ratio a b = reduce a b := by
  simp [ratio, Nat.min_eq_left h, Nat.max_eq_right h]

/-- For ordered radii the primitive direction (b-a,b+a) has exactly
the same equality classes as the reduced fraction a/b. -/
theorem gap_classes {a b u v : Nat} (hab : a < b) (huv : u < v) :
    reduce (b-a) (b+a) = reduce (v-u) (v+u) ↔ ratio a b = ratio u v := by
  rw [ratio_sorted (Nat.le_of_lt hab), ratio_sorted (Nat.le_of_lt huv),
      reduce_eq (by omega) (by omega), reduce_eq (by omega) (by omega)]
  have e : (b-a)*(v+u) + a*(v+u) = b*(v+u) := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hab)]
  have d : (v-u)*(b+a) + u*(b+a) = v*(b+a) := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt huv)]
  rw [Nat.mul_add a, Nat.mul_add b] at e
  rw [Nat.mul_add u, Nat.mul_add v, Nat.mul_comm u a, Nat.mul_comm v b,
    Nat.mul_comm v a, Nat.mul_comm u b] at d
  rw [Nat.mul_comm u b]
  omega

/-- Equal labels into one fixed vertex correspond to a geometric progression. -/
theorem collision {a r b : Nat} (ha : 0 < a) (hr : 0 < r) (ab : a < b)
    :
    ratio r a = ratio r b ↔ a < r ∧ r < b ∧ a*b = r*r := by
  by_cases l : a < r
  · rw [ratio_symm r a, ratio_sorted (Nat.le_of_lt l)]
    by_cases t : r < b
    · rw [ratio_sorted (Nat.le_of_lt t), reduce_eq hr (by omega)]
      simp [l, t]
    · rw [ratio_symm r b, ratio_sorted (by omega), reduce_eq hr hr]
      constructor
      · intro e; have := Nat.mul_right_cancel hr e; omega
      · intro e; omega
  · rw [ratio_sorted (by omega), ratio_sorted (show r ≤ b by omega),
      reduce_eq ha (by omega)]
    constructor
    · intro e; have := Nat.mul_left_cancel hr e; omega
    · intro e; omega

/-- Elementary divisor definition of primality, independent of mathlib. -/
def IsPrime (p : Nat) : Prop := 1 < p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

private theorem only_multiple {t : Nat} (ht : 0 < t) (h : t < 2*p) (dv : p ∣ t) :
    t = p := by
  obtain ⟨k, e⟩ := dv
  have small : k < 2 := Nat.lt_of_mul_lt_mul_left (by
    rw [← e, Nat.mul_comm p 2]; exact h)
  have : k ≠ 0 := by intro hk; rw [hk,Nat.mul_zero] at e; omega
  have : k = 1 := by omega
  rw [this, Nat.mul_one] at e; exact e

private theorem prime_pair {a b u : Nat} (hp : IsPrime p)
    (ha : 0 < a) (la : a < 2*p) (an : a ≠ p)
    (hu : 0 < u) (lu : u < 2*p) (e : p*b = u*a) : p = u ∧ a = b := by
  have co : p.Coprime a := by
    rcases hp.2 _ (Nat.gcd_dvd_left p a) with h|h
    · exact h
    · have dv := Nat.gcd_dvd_right p a
      rw [h] at dv
      exact (an (only_multiple ha la dv)).elim
  have d : p ∣ u := co.dvd_of_dvd_mul_right (by rw [← e]; exact Nat.dvd_mul_right ..)
  have q := only_multiple hu lu d
  subst u
  exact ⟨rfl,(Nat.mul_left_cancel (by have := hp.1; omega) e).symm⟩

theorem large_prime_unique (prime : IsPrime p)
    (bounds : ∀ a ∈ R, 0 < a ∧ a < 2*p) :
    UniqueEdges ratio R p := by
  intro x hx xn u hu v hv _ eq
  have px := bounds x hx
  have pu := bounds u hu
  have pv := bounds v hv
  have pp := prime.1
  by_cases h : p ≤ x
  · rw [ratio_sorted h] at eq
    by_cases t : u ≤ v
    · rw [ratio_sorted t, reduce_eq px.1 pv.1] at eq
      exact .inl (prime_pair prime px.1 px.2 xn pu.1 pu.2 eq)
    · rw [ratio_symm u v, ratio_sorted (by omega), reduce_eq px.1 pu.1] at eq
      exact .inr (prime_pair prime px.1 px.2 xn pv.1 pv.2 eq)
  · rw [ratio_symm p x, ratio_sorted (by omega)] at eq
    by_cases t : u ≤ v
    · rw [ratio_sorted t, reduce_eq (by omega) pv.1] at eq
      rw [Nat.mul_comm x v, Nat.mul_comm u p] at eq
      exact .inr (prime_pair prime px.1 px.2 xn pv.1 pv.2 eq.symm)
    · rw [ratio_symm u v, ratio_sorted (by omega), reduce_eq (by omega) pu.1] at eq
      rw [Nat.mul_comm x u, Nat.mul_comm v p] at eq
      exact .inl (prime_pair prime px.1 px.2 xn pu.1 pu.2 eq.symm)

/-- A smaller radius whose reciprocal partner about r is also available. -/
def paired (R : List Nat) (r a : Nat) : Bool :=
  decide (a < r) && R.any (fun b => a*b == r*r)

def collisions (R : List Nat) (r : Nat) := (R.filter (paired R r)).length

theorem paired_iff {r a : Nat} :
    paired R r a = true ↔ a < r ∧ ∃ b ∈ R, a*b = r*r := by
  simp [paired]

theorem paired_larger {r a b : Nat} (hr : 0 < r) (lt : a < r)
    (eq : a*b = r*r) : r < b := by
  have p : a*r < a*b := by rw [eq]; exact Nat.mul_lt_mul_of_pos_right lt hr
  exact Nat.lt_of_mul_lt_mul_left p

/-- The paper's divisor count, with an exact-divisibility condition. -/
theorem divisor_test {r a : Nat} (ha : 0 < a) :
    paired R r a = true ↔ a < r ∧ a ∣ r*r ∧ r*r / a ∈ R := by
  rw [paired_iff]
  constructor
  · rintro ⟨l,b,hb,e⟩
    exact ⟨l,⟨b,e.symm⟩,by rw [← e, Nat.mul_div_cancel_left _ ha]; exact hb⟩
  · rintro ⟨l,d,h⟩
    exact ⟨l,_,h,Nat.mul_div_cancel' d⟩

/-- The star score is one for the ordinary diagonal plus one for each distinct
ratio. Each pair of coincident edges subtracts precisely one. -/
theorem star_formula (d : R.Nodup) (pos : ∀ a ∈ R, 0 < a) (hx : x ∈ R) :
    1 + (star ratio R x).length + collisions R x = R.length := by
  let L := R.erase x
  let K := L.filter fun y => !(paired R x y)
  let M := K.map (ratio x)
  have ml (a : Nat) : a ∈ L ↔ a ≠ x ∧ a ∈ R := d.mem_erase_iff
  have mk (a : Nat) : a ∈ K ↔ (a ≠ x ∧ a ∈ R) ∧ paired R x a ≠ true := by
    simp [K, ml]
  have nok (a b : Nat) (ha : a ∈ K) (hb : b ∈ K) (ab : a < b)
      (eq : ratio x a = ratio x b) : False := by
    obtain ⟨⟨_,ar⟩,no⟩ := (mk a).mp ha
    have e := (collision (pos a ar) (pos x hx) ab).mp eq
    exact no (paired_iff.mpr ⟨e.1,b,((mk b).mp hb).1.2,e.2.2⟩)
  have nd : M.Nodup := by
    apply nodup_mapped (List.Nodup.sublist List.filter_sublist (d.erase x))
    intro a ha b hb eq
    by_cases l : a < b
    · exact (nok a b ha hb l eq).elim
    by_cases g : b < a
    · exact (nok b a hb ha g eq.symm).elim
    omega
  have sub : M.length ≤ (star ratio R x).length := by
    refine subset_size nd ?_
    intro z hz
    obtain ⟨a, ha,rfl⟩ := List.mem_map.mp hz
    exact mem_star.mpr ⟨a,((mk a).mp ha).1.2,((mk a).mp ha).1.1,rfl⟩
  have rev : (star ratio R x).length ≤ M.length := by
    refine subset_size (unique_nodup _) ?_
    intro z hz
    obtain ⟨a, ar, ax, rfl⟩ := mem_star.mp hz
    apply List.mem_map.mpr
    by_cases s : paired R x a = true
    · obtain ⟨l,b,br,e⟩ := paired_iff.mp s
      have h := paired_larger (pos x hx) l e
      refine ⟨b,(mk b).mpr ⟨⟨by omega,br⟩,fun e => ?_⟩,?_⟩
      · have := (paired_iff.mp e).1; omega
      · exact ((collision (pos a ar) (pos x hx) (show a < b by omega)).mpr ⟨l,h,e⟩).symm
    · exact ⟨a,(mk a).mpr ⟨⟨ax,ar⟩,s⟩,rfl⟩
  have dp : (L.filter (paired R x)).Nodup := (d.erase x).sublist List.filter_sublist
  have dc : (R.filter (paired R x)).Nodup := d.sublist List.filter_sublist
  have sc : (L.filter (paired R x)).length ≤ collisions R x := by
    refine subset_size dp ?_
    intro z hz
    obtain ⟨hl,hz⟩ := List.mem_filter.mp hz
    exact List.mem_filter.mpr ⟨((ml z).mp hl).2,hz⟩
  have rc : collisions R x ≤ (L.filter (paired R x)).length := by
    refine subset_size dc ?_
    intro z hz
    obtain ⟨hr,hz⟩ := List.mem_filter.mp hz
    exact List.mem_filter.mpr ⟨(ml z).mpr ⟨Nat.ne_of_lt (paired_iff.mp hz).1,hr⟩,hz⟩
  have len : (L.filter (paired R x)).length + K.length = L.length := by
    simpa [K] using (List.filter_append_perm (paired R x) L).length_eq
  have ml' : M.length = K.length := List.length_map _
  have ll : L.length = R.length - 1 := List.length_erase_of_mem hx
  have := List.length_pos_of_mem hx
  omega

def score (R : List Nat) (c : Color) : Nat := 1 + (cut ratio R c).length
def one (x : Nat) : Color := fun y => y == x
def best (R : List Nat) := ((R.map (collisions R)).max?).getD 0
def prediction (R : List Nat) : Nat := R.length - best R
def Minimizes (R : List Nat) (c : Color) : Prop :=
  Split R c ∧ ∀ f, Split R f → score R c ≤ score R f

def Strict (R : List Nat) : Prop :=
  ∀ c, Split R c → ¬ Isolated R c → ∃ x ∈ R, (star ratio R x).length < (cut ratio R c).length

theorem isolated_eq (hx : x ∈ R) (iso : ∀ y ∈ R, c x = c y → x = y) :
    score R c = 1 + (star ratio R x).length := by
  have diff (y : Nat) (hy : y ∈ R) (ne : y ≠ x) : c y ≠ c x :=
    fun e => ne (iso y hy e.symm).symm
  have a : (star ratio R x).length ≤ (cut ratio R c).length := by
    apply subset_size (unique_nodup _)
    intro l hl
    obtain ⟨y,hy,ne,rfl⟩ := mem_star.mp hl
    exact mem_cut.mpr ⟨_,hx,_,hy,diff y hy ne,rfl⟩
  have b : (cut ratio R c).length ≤ (star ratio R x).length := by
    apply subset_size (unique_nodup _)
    intro l hl
    obtain ⟨u,hu,v,hv,ne,rfl⟩ := mem_cut.mp hl
    apply mem_star.mpr
    by_cases e : u = x
    · subst u; exact ⟨v,hv,fun q => ne (congrArg c q),rfl⟩
    by_cases t : v = x
    · subst v; exact ⟨u,hu,e,ratio_symm ..⟩
    exact (ne ((Bool.eq_not_of_ne (diff v hv t)).trans
      (Bool.eq_not_of_ne (diff u hu e)).symm)).elim
  unfold score; omega

theorem score_one (hx : x ∈ R) : score R (one x) = 1 + (star ratio R x).length := by
  exact isolated_eq hx (fun y _ e => by simp [one] at e; exact e.symm)

theorem exists_best (nonempty : 0 < R.length) :
    ∃ x ∈ R, collisions R x = best R ∧ ∀ y ∈ R, collisions R y ≤ best R := by
  have ne : R.map (collisions R) ≠ [] := List.length_pos_iff.mp (by simpa)
  have h : ∃ v, (R.map (collisions R)).max? = some v := by
    cases eq : (R.map (collisions R)).max? with
    | none => exact (ne (List.max?_eq_none_iff.mp eq)).elim
    | some v => exact ⟨v,rfl⟩
  obtain ⟨_,h⟩ := h
  obtain ⟨mem,mx⟩ := List.max?_eq_some_iff.mp h
  obtain ⟨x,hx,e⟩ := List.mem_map.mp mem
  unfold best
  rw [h]
  exact ⟨x,hx,e,fun y hy => mx _ (List.mem_map.mpr ⟨y,hy,rfl⟩)⟩

theorem split_one (d : R.Nodup) (size : 2 ≤ R.length) (hx : x ∈ R) :
    Split R (one x) := by
  have pos : 0 < (R.erase x).length := by rw [List.length_erase_of_mem hx]; omega
  obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp pos)
  obtain ⟨ne,hy⟩ := d.mem_erase_iff.mp hy
  exact ⟨x,hx,y,hy,by simp [one,ne]⟩

theorem cut_theorem (d : R.Nodup) (pos : ∀ a ∈ R, 0 < a)
    (size : 2 ≤ R.length) (s : Strict R) :
    (∃ x ∈ R, Split R (one x) ∧ score R (one x) = prediction R) ∧
    (∀ c, Split R c → prediction R ≤ score R c) ∧
    (∀ c, Minimizes R c → Isolated R c) := by
  obtain ⟨x,hx,eq,mx⟩ := exists_best (R := R) (by omega)
  have exact_x : score R (one x) = prediction R := by
    have t := star_formula d pos hx
    rw [score_one hx]
    unfold prediction
    omega
  have least (y : Nat) (hy : y ∈ R) : prediction R ≤ 1 + (star ratio R y).length := by
    have t := star_formula d pos hy
    have := mx y hy
    unfold prediction
    omega
  refine ⟨⟨x,hx,split_one d size hx,exact_x⟩,?_,?_⟩
  · intro c hs
    by_cases t : Isolated R c
    · obtain ⟨y,hy,e⟩ := t
      rw [isolated_eq hy e]; exact least y hy
    obtain ⟨y,hy,lt⟩ := s c hs t
    have := least y hy
    unfold score; omega
  · intro c m
    apply Classical.byContradiction
    intro t
    obtain ⟨y,hy,lt⟩ := s c m.1 t
    have b := m.2 (one y) (split_one d size hy)
    rw [score_one hy] at b
    unfold score at b
    omega

/-- The positive distances from the central coordinate, doubled at even orders. -/
def radii (n : Nat) : List Nat :=
  List.range' 1 (n/2) (if n%2 = 0 then 2 else 1)

def top (n : Nat) := if n%2 = 0 then n-1 else n/2

theorem radii_len (n : Nat) : (radii n).length = n/2 := List.length_range'

theorem radii_nd (n : Nat) : (radii n).Nodup :=
  List.nodup_range' _ (by split <;> decide)

theorem mem_radii {a n : Nat} :
    a ∈ radii n ↔ 0 < a ∧ a ≤ top n ∧ (n%2 = 0 → a%2 = 1) := by
  unfold radii top
  split <;> rw [List.mem_range']
  · constructor
    · rintro ⟨i, hi, rfl⟩; omega
    · intro h; exact ⟨a/2,by omega,by omega⟩
  · constructor
    · rintro ⟨i, hi, rfl⟩; omega
    · intro h; exact ⟨a-1,by omega,by omega⟩

def PrimePair (N : Nat) : Prop :=
  ∃ p q, p ≠ q ∧ IsPrime p ∧ IsPrime q ∧ p ≤ N ∧ q ≤ N ∧ N < 2*p ∧ N < 2*q

/-- The single number-theoretic premise used at unbounded orders. In prose,
every interval (N/2,N] with N ≥ 11 contains two different primes. -/
def Ramanujan : Prop := ∀ N : Nat, 11 ≤ N → PrimePair N

private theorem prime_mem {a n : Nat} (h : IsPrime a) (ha : a ≤ top n)
    (ub : top n < 2*a) (bound : 11 ≤ top n) : a ∈ radii n := by
  refine mem_radii.mpr ⟨by omega,ha,fun _ => ?_⟩
  by_cases e : a%2 = 0
  · have := h.2 2 (Nat.dvd_of_mod_eq_zero e); omega
  · omega

theorem prime_case {n : Nat} (h : PrimePair (top n)) (bound : 11 ≤ top n) :
    Strict (radii n) := by
  obtain ⟨p,q,pq,pp,qp,lp,lq,up,uq⟩ := h
  have pc := prime_mem pp lp up bound
  have qc := prime_mem qp lq uq bound
  intro c hs hn
  apply strict_star hs hn pc qc pq
  · apply large_prime_unique pp
    intro a ha
    have := mem_radii.mp ha; omega
  · apply large_prime_unique qp
    intro a ha
    have := mem_radii.mp ha; omega

/- The small orders are decided by a complete binary tree of colorings. -/
def choices : List Nat → List Color
  | [] => [fun _ => false]
  | x::xs => (choices xs).flatMap fun a =>
      [fun y => if y == x then false else a y, fun y => if y == x then true else a y]

theorem choices_cover (R : List Nat) (c : Color) :
    ∃ a ∈ choices R, ∀ y ∈ R, a y = c y := by
  induction R with
  | nil => exact ⟨_, List.mem_singleton.mpr rfl, by simp⟩
  | cons x xs ih =>
    obtain ⟨a,ha,e⟩ := ih
    refine ⟨fun y => if y == x then c x else a y, ?_, ?_⟩
    · apply List.mem_flatMap.mpr
      refine ⟨a,ha,?_⟩
      cases c x <;> simp
    · intro y hy
      by_cases h : y = x
      · subst y; simp
      · have mem := (List.mem_cons.mp hy).resolve_left h
        simp [h, e y mem]

def checkColor (R : List Nat) (c : Color) : Bool :=
  !(R.any fun i => R.any fun j => c i != c j) ||
  (R.any fun i => R.all fun j => c i != c j || i == j) ||
  (R.any fun i => decide ((star ratio R i).length < (cut ratio R c).length))

def test (n : Nat) := (choices (radii n)).all (checkColor (radii n))

private theorem cut_size_agrees {a : Color} (e : ∀ x ∈ R, a x = c x) :
    (cut ratio R a).length = (cut ratio R c).length := by
  apply Nat.le_antisymm
  · apply subset_size (unique_nodup _)
    intro l h
    obtain ⟨x,hx,y,hy,ne,rfl⟩ := mem_cut.mp h
    rw [e _ hy, e _ hx] at ne
    exact mem_cut.mpr ⟨_,hx,_,hy,ne,rfl⟩
  · apply subset_size (unique_nodup _)
    intro l h
    obtain ⟨x,hx,y,hy,ne,rfl⟩ := mem_cut.mp h
    exact mem_cut.mpr ⟨_,hx,_,hy,by rw [e _ hy, e _ hx]; exact ne,rfl⟩

theorem test_sound {n : Nat} (pass : test n = true) : Strict (radii n) := by
  intro c hs hn
  obtain ⟨a,ha,e⟩ := choices_cover (radii n) c
  have t := List.all_eq_true.mp pass a ha
  simp only [checkColor, Bool.or_eq_true, Bool.not_eq_true',
    List.any_eq_true, List.all_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq] at t
  rcases t with (no|iso)|ok
  · obtain ⟨i,hi,j,hj,ne⟩ := hs
    have v : (radii n).any (fun i => (radii n).any fun j => a i != a j) = true := by
      simp only [List.any_eq_true,bne_iff_ne]
      exact ⟨_,hi,_,hj,by rw [e _ hi,e _ hj]; exact ne⟩
    rw [v] at no; contradiction
  · obtain ⟨i,hi,h⟩ := iso
    exfalso
    apply hn
    refine ⟨i,hi,fun j hj eq => ?_⟩
    have := h j hj
    rw [e _ hi, e _ hj, eq] at this
    exact this.resolve_left (by simp)
  · rw [← cut_size_agrees e]; exact ok

/-- The exhaustive small-order check uses compiler evaluation. -/
theorem small : ∀ n : Fin 22, test n.val = true := by native_decide

theorem strict_radii (h : Ramanujan) (n : Nat) : Strict (radii n) := by
  by_cases big : 11 ≤ top n
  · exact prime_case (h _ big) big
  · unfold top at big
    exact test_sound (small ⟨n,by split at big <;> omega⟩)

theorem minimum {n : Nat} (h : Strict (radii n)) (hn : 4 ≤ n) :
    (∃ x ∈ radii n, Split (radii n) (one x) ∧ score (radii n) (one x) = n/2 - best (radii n)) ∧
    (∀ c, Split (radii n) c → n/2 - best (radii n) ≤ score (radii n) c) ∧
    (∀ c, Minimizes (radii n) c → Isolated (radii n) c) := by
  simpa only [prediction, radii_len] using cut_theorem (radii_nd n)
    (fun _ a => (mem_radii.mp a).1) (by rw [radii_len]; omega) h

/-! ## The geometric board and its color encoding -/

def dist (a b : Nat) := (a-b)+(b-a)
def gap (a b : Nat) : Label := reduce (dist a b) (a+b)
def mirror (n x : Nat) := n-1-x
def radius (n x : Nat) : Nat :=
  if n%2 = 0 then dist x (mirror n x) else dist x (n/2)

abbrev Board := Nat → Nat

def DiagonalBoard (n : Nat) (p : Board) : Prop :=
  (∀ i, i < n → p i = i ∨ p i = mirror n i) ∧
  (∀ i, i < n → ∀ j, j < n → p i = p j → i = j)

/-- True means use the descending diagonal. False means use the identity. -/
def board (n : Nat) (c : Color) : Board :=
  fun i => if c (radius n i) then mirror n i else i

/-- Noncollinearity within this family means that both off-center
diagonal choices occur. -/
def Mixed (n : Nat) (p : Board) : Prop :=
  (∃ i, i < n ∧ p i ≠ i) ∧ (∃ j, j < n ∧ p j ≠ mirror n j)

def between (p : Board) (i j : Nat) : Label :=
  ratio (dist i j) (dist (p i) (p j))

def directions (n : Nat) (p : Board) :=
  unique ((List.range n).flatMap fun i =>
    (((List.range n).filter fun j => j != i).map (between p i)))

variable {n i j a b u v : Nat} {p : Board} {c : Color} {R : List Nat}

theorem mem_directions {l : Label} :
    l ∈ directions n p ↔ ∃ i, i < n ∧ ∃ j, j < n ∧ j ≠ i ∧ between p i j = l := by
  simp [directions, and_assoc]

theorem gap_comm (a b : Nat) : gap a b = gap b a := by
  simp [gap, dist, Nat.add_comm]

theorem gap_sorted (h : a < b) :
    gap a b = reduce (b-a) (b+a) := by
  have : a-b=0 := by omega
  simp [gap,dist,this,Nat.add_comm]

theorem classes (ab : a ≠ b) (uv : u ≠ v) :
    gap a b = gap u v ↔ ratio a b = ratio u v := by
  by_cases l : a < b <;> by_cases h : u < v
  · rw [gap_sorted l,gap_sorted h,gap_classes l h]
  · have k : v < u := by omega
    rw [gap_comm u v,ratio_symm u v,gap_sorted l,gap_sorted k,gap_classes l k]
  · have k : b < a := by omega
    rw [gap_comm a b,ratio_symm a b,gap_sorted k,gap_sorted h,gap_classes k h]
  · have k : b < a := by omega
    have t : v < u := by omega
    rw [gap_comm a b,ratio_symm a b,gap_comm u v,ratio_symm u v,
      gap_sorted k,gap_sorted t,gap_classes k t]

def pairs (R : List Nat) (c : Color) :=
  R.flatMap fun x => (R.filter fun y => c y != c x).map (Prod.mk x)

private theorem pair_neq {z : Nat × Nat} (h : z ∈ pairs R c) : z.1 ≠ z.2 := by
  obtain ⟨x,_,m⟩ := List.mem_flatMap.mp h
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp m
  have neq := (List.mem_filter.mp hy).2
  exact fun e => (bne_iff_ne.mp neq) (congrArg c (Eq.symm e))

private theorem cut_eq_map (f : Edge) (R : List Nat) (c : Color) :
    cut f R c = unique ((pairs R c).map fun z => f z.1 z.2) := by
  simp [cut,pairs,List.map_flatMap,Function.comp_def]

theorem score_gap (R : List Nat) (c : Color) :
    (cut gap R c).length = (cut ratio R c).length := by
  rw [cut_eq_map,cut_eq_map]
  apply Nat.le_antisymm
  · exact mapped_bound fun _ hx _ hy => (classes (pair_neq hx) (pair_neq hy)).mpr
  · exact mapped_bound fun _ hx _ hy => (classes (pair_neq hx) (pair_neq hy)).mp

theorem radius_mirror (hi : i < n) : radius n (mirror n i) = radius n i := by
  unfold radius dist mirror
  split <;> omega

theorem mirror_twice (hi : i < n) : mirror n (mirror n i) = i := by
  unfold mirror; omega

theorem radius_equal (hi : i < n) (hj : j < n) (eq : radius n i = radius n j) :
    i = j ∨ i = mirror n j := by
  unfold radius dist mirror at *
  split at eq <;> omega

theorem radius_zero (hi : i < n) : radius n i = 0 ↔ i = mirror n i := by
  unfold radius dist mirror
  split <;> omega

theorem radius_mem (hi : i < n) (h : i ≠ mirror n i) : radius n i ∈ radii n := by
  rw [mem_radii]
  unfold radius dist mirror top at *
  split <;> omega

def left (n a : Nat) := (n-1-a)/2
def sample (n a : Nat) := if n%2 = 0 then left n a else n/2-a

theorem sample_spec (ha : a ∈ radii n) :
    sample n a < n ∧ radius n (sample n a) = a := by
  rw [mem_radii] at ha
  unfold radius sample dist mirror left top at *
  split <;> split at ha <;> omega

theorem board_valid (n : Nat) (c : Color) : DiagonalBoard n (board n c) := by
  constructor
  · intro i hi; unfold board; split <;> simp
  intro i hi j hj eq
  unfold board at eq
  split at eq <;> split at eq
  · unfold mirror at eq; omega
  · subst j; rw [radius_mirror hi] at *; contradiction
  · subst i; rw [radius_mirror hj] at *; contradiction
  · exact eq

/-- Every nonattacking board supported on both long diagonals admits a
consistent coloring of the radii. The center's color is immaterial. -/
theorem board_complete (valid : DiagonalBoard n p) :
    ∃ c, ∀ i, i < n → p i = board n c i := by
  let c : Color := fun a => p (sample n a) != sample n a
  have same : ∀ i, i < n → ∀ j, j < n → radius n i = radius n j → p i = i → p j = j := by
    intro i hi j hj eq pi
    rcases valid.1 j hj with d|d
    · exact d
    rcases radius_equal hi hj eq with e|e
    · exact e ▸ pi
    have ij := valid.2 i hi j hj (pi.trans (e.trans d.symm))
    exact ij ▸ pi
  refine ⟨c, fun i hi => ?_⟩
  by_cases h : i = mirror n i
  · unfold board
    rcases valid.1 i hi with d|d <;> split <;> omega
  have t := sample_spec (radius_mem hi h)
  unfold board
  by_cases e : p i = i
  · have k := same i hi _ t.1 t.2.symm e
    simp [c,k,e]
  · have q : p (sample n (radius n i)) ≠ sample n (radius n i) :=
      fun k => e (same _ t.1 i hi t.2 k)
    simp [c,q,(valid.1 i hi).resolve_left e]

theorem mixed_split (n : Nat) (c : Color) :
    Mixed n (board n c) ↔ Split (radii n) c := by
  constructor
  · rintro ⟨⟨i,hi,e⟩,j,hj,d⟩
    unfold board at e d
    split at e <;> split at d <;> try contradiction
    exact ⟨_,radius_mem hi (Ne.symm e),_,radius_mem hj d,by simp_all⟩
  · rintro ⟨a,ha,b,hb,ne⟩
    obtain ⟨i,ri⟩ := sample_spec ha
    obtain ⟨j,rj⟩ := sample_spec hb
    have ni : sample n a ≠ mirror n (sample n a) :=
      fun e => by have := (radius_zero i).mpr e; have := (mem_radii.mp ha).1; omega
    have nj : sample n b ≠ mirror n (sample n b) :=
      fun e => by have := (radius_zero j).mpr e; have := (mem_radii.mp hb).1; omega
    by_cases e : c a = true
    · have k : c b = false := by cases h : c b <;> simp_all
      exact ⟨⟨_,i,by simp [board,ri,e,Ne.symm ni]⟩,_,j,by simp [board,rj,k,nj]⟩
    · have k : c b = true := by cases h : c b <;> simp_all
      exact ⟨⟨_,j,by simp [board,rj,k,Ne.symm nj]⟩,_,i,by simp [board,ri,e,ni]⟩

private theorem dist_mirror (hi : i < n) (hj : j < n) :
    dist (mirror n i) (mirror n j) = dist i j := by unfold dist mirror; omega

private theorem dist_flip (hi : i < n) (hj : j < n) :
    dist (mirror n i) j = dist i (mirror n j) := by unfold dist mirror; omega

private theorem twice_fraction (a b : Nat) (hb : 0 < b) :
    reduce (2*a) (2*b) = reduce a b := by
  apply (reduce_eq (by omega) hb).mpr
  rw [Nat.mul_comm 2 a, Nat.mul_assoc]

private theorem twice_radius (hi : i < n) :
    dist i (mirror n i) = if n % 2 = 0 then radius n i else 2*radius n i := by
  unfold radius dist mirror
  split <;> omega

set_option maxHeartbeats 1000000 in
private theorem folded_distances (hi : i < n) (hj : j < n) :
    2 * min (dist i j) (dist i (mirror n j)) =
      dist (dist i (mirror n i)) (dist j (mirror n j)) ∧
    2 * max (dist i j) (dist i (mirror n j)) =
      dist i (mirror n i) + dist j (mirror n j) := by
  unfold dist mirror; omega

theorem off_axis (hi : i < n) (hj : j < n) (ne : i ≠ j)
    (diff : c (radius n i) ≠ c (radius n j)) :
    between (board n c) i j = gap (radius n i) (radius n j) := by
  have h : dist (board n c i) (board n c j) = dist i (mirror n j) := by
    unfold board
    split <;> split
    · exact (diff (by simp_all)).elim
    · exact dist_flip hi hj
    · rfl
    · exact (diff (by simp_all)).elim
  have pos : 0 < max (dist i j) (dist i (mirror n j)) := by unfold dist; omega
  obtain ⟨e,t⟩ := folded_distances hi hj
  rw [twice_radius hi,twice_radius hj] at e t
  unfold between ratio
  rw [h, ← twice_fraction _ _ pos,e,t]
  split
  · rfl
  · have z : dist (2*radius n i) (2*radius n j) = 2*dist (radius n i) (radius n j) := by
      unfold dist; omega
    have u : radius n i ≠ radius n j := fun e => diff (congrArg c e)
    rw [z, ← Nat.mul_add, twice_fraction _ _ (by omega)]
    rfl

variable {n i j a b : Nat} {p : Board} {c : Color}

def axis : Label := reduce 1 1

theorem gap_nonaxis (ha : 0 < a) (hb : 0 < b) : gap a b ≠ axis := by
  unfold gap axis dist
  rw [Ne,reduce_eq (by omega) (by omega), Nat.mul_one, Nat.one_mul]
  omega

private theorem gap_zero_right (ha : 0 < a) : gap a 0 = axis := by
  unfold gap axis dist
  rw [reduce_eq (by omega) (by omega), Nat.mul_one, Nat.one_mul]
  omega

theorem on_axis (hi : i < n) (hj : j < n) (ne : i ≠ j)
    (eq : c (radius n i) = c (radius n j)) : between (board n c) i j = axis := by
  have h : dist (board n c i) (board n c j) = dist i j := by
    unfold board
    rw [eq]
    split
    · unfold mirror dist; omega
    · rfl
  have pos : 0 < dist i j := by unfold dist; omega
  unfold between axis
  rw [h,ratio_sorted (Nat.le_refl _),reduce_eq pos (by omega),Nat.mul_one,Nat.one_mul]

theorem axis_mem (hn : 2 ≤ n) (c : Color) : axis ∈ directions n (board n c) := by
  have h : 0 < n := by omega
  have k : mirror n 0 < n := by unfold mirror; omega
  have ne : mirror n 0 ≠ 0 := by unfold mirror; omega
  exact mem_directions.mpr ⟨_,k,_,h,Ne.symm ne,
    on_axis k h ne (congrArg c (radius_mirror h))⟩

theorem directions_representation (hn : 2 ≤ n) (c : Color) (l : Label) :
    l ∈ directions n (board n c) ↔ l ∈ axis :: cut gap (radii n) c := by
  rw [List.mem_cons]
  constructor
  · intro hl
    obtain ⟨i,hi,j,hj,ne,rfl⟩ := mem_directions.mp hl
    by_cases eq : c (radius n i) = c (radius n j)
    · exact .inl (on_axis hi hj (Ne.symm ne) eq)
    rw [off_axis hi hj (Ne.symm ne) eq]
    have d : radius n i ≠ radius n j := fun q => eq (congrArg c q)
    by_cases a : i = mirror n i
    · have z := (radius_zero hi).mpr a
      left; rw [z, gap_comm]; exact gap_zero_right (by omega)
    by_cases b : j = mirror n j
    · have z := (radius_zero hj).mpr b
      left; rw [z]; exact gap_zero_right (by omega)
    exact .inr (mem_cut.mpr ⟨_,radius_mem hi a,_,radius_mem hj b,Ne.symm eq,rfl⟩)
  · rintro (rfl|h)
    · exact axis_mem hn c
    obtain ⟨a,ha,b,hb,ne,rfl⟩ := mem_cut.mp h
    obtain ⟨i,ri⟩ := sample_spec ha
    obtain ⟨j,rj⟩ := sample_spec hb
    have diff : c (radius n (sample n a)) ≠ c (radius n (sample n b)) := by
      rw [ri,rj]; exact Ne.symm ne
    have q : sample n a ≠ sample n b := fun h => diff (by rw [h])
    refine mem_directions.mpr ⟨_,i,_,j,Ne.symm q,?_⟩
    rw [off_axis i j q diff, ri, rj]

theorem geometric_score (hn : 2 ≤ n) (c : Color) :
    (directions n (board n c)).length = score (radii n) c := by
  have nd : (axis :: cut gap (radii n) c).Nodup := by
    rw [List.nodup_cons]
    refine ⟨?_, unique_nodup _⟩
    intro h
    obtain ⟨u,hu,v,hv,_,eq⟩ := mem_cut.mp h
    exact gap_nonaxis (mem_radii.mp hu).1 (mem_radii.mp hv).1 eq
  have e : (directions n (board n c)).length = (axis :: cut gap (radii n) c).length :=
    Nat.le_antisymm
      (subset_size (unique_nodup _) (fun l => (directions_representation hn c l).mp))
      (subset_size nd (fun l => (directions_representation hn c l).mpr))
  unfold score
  rw [e,List.length_cons,score_gap,Nat.add_comm]

theorem directions_congr {q : Board} (eq : ∀ i, i < n → p i = q i) :
    (directions n p).length = (directions n q).length := by
  have z (a b : Board) (h : ∀ i, i < n → a i = b i) (l : Label)
      (hl : l ∈ directions n a) : l ∈ directions n b := by
    obtain ⟨i,hi,j,hj,ne,rfl⟩ := mem_directions.mp hl
    exact mem_directions.mpr ⟨_,hi,_,hj,ne,by unfold between; rw [h _ hi,h _ hj]⟩
  exact Nat.le_antisymm (subset_size (unique_nodup _) (z _ _ eq))
    (subset_size (unique_nodup _) (z _ _ fun _ h => (eq _ h).symm))

theorem mixed_congr {q : Board} (eq : ∀ i, i < n → p i = q i)
    (h : Mixed n p) : Mixed n q := by
  obtain ⟨⟨i,hi,u⟩,j,hj,v⟩ := h
  exact ⟨⟨_,hi,by rw [← eq _ hi]; exact u⟩,_,hj,by rw [← eq _ hj]; exact v⟩

def SingleRadius (n : Nat) (p : Board) : Prop :=
  ∃ x ∈ radii n, ∃ b : Bool, ∀ i, i < n →
    p i = board n (fun y => if y == x then b else !b) i

theorem isolated_board (iso : Isolated (radii n) c) (eq : ∀ i, i < n → p i = board n c i) :
    SingleRadius n p := by
  obtain ⟨x,hx,h⟩ := iso
  refine ⟨x,hx,c x,?_⟩
  intro i hi
  rw [eq i hi]
  by_cases t : i = mirror n i
  · unfold board; split <;> split <;> omega
  have mem := radius_mem hi t
  have e : c (radius n i) = if radius n i == x then c x else !(c x) := by
    split
    · rename_i same; rw [beq_iff_eq.mp same]
    · rename_i diff
      exact Bool.eq_not_of_ne (fun e => diff (beq_iff_eq.mpr (h _ mem e.symm).symm))
  unfold board; rw [e]

/-- The complete two-diagonal theorem in the coordinate model.

1. A board switching one radius attains the divisor prediction.
2. Every mixed diagonal board scores at least the prediction.
3. Equality forces that single-radius pattern, up to switching the colors.

This first version takes the strict inequality for non-singleton cuts as input. -/
theorem physical_reduction (h : Strict (radii n)) (hn : 4 ≤ n) :
    (∃ x ∈ radii n, DiagonalBoard n (board n (one x)) ∧ Mixed n (board n (one x)) ∧
      (directions n (board n (one x))).length = n/2 - best (radii n)) ∧
    (∀ p, DiagonalBoard n p → Mixed n p →
      n/2 - best (radii n) ≤ (directions n p).length ∧
      ((directions n p).length = n/2 - best (radii n) → SingleRadius n p)) := by
  have big : 2 ≤ n := by omega
  obtain ⟨⟨x,hx,s,e⟩,lb,only⟩ := minimum h hn
  refine ⟨⟨x,hx,board_valid ..,(mixed_split ..).mpr s, (geometric_score big _).trans e⟩,?_⟩
  intro p valid mixed
  obtain ⟨c,eq⟩ := board_complete valid
  have hs := (mixed_split ..).mp (mixed_congr eq mixed)
  rw [directions_congr eq, geometric_score big]
  refine ⟨lb c hs,?_⟩
  intro optimal
  have m : Minimizes (radii n) c := ⟨hs, fun f q => by rw [optimal]; exact lb f q⟩
  exact isolated_board (only c m) eq

/-- General geometric theorem using two primes only at this one radius bound.
No native computation is needed for this implication. -/
theorem physical_from_primes (hn : 4 ≤ n) (large : 11 ≤ top n) (pp : PrimePair (top n)) :
    (∃ x ∈ radii n, DiagonalBoard n (board n (one x)) ∧ Mixed n (board n (one x)) ∧
      (directions n (board n (one x))).length = n/2 - best (radii n)) ∧
    (∀ p, DiagonalBoard n p → Mixed n p →
      n/2 - best (radii n) ≤ (directions n p).length ∧
      ((directions n p).length = n/2 - best (radii n) → SingleRadius n p)) :=
  physical_reduction (prime_case pp large) hn

/-- Full all-order statement under Ramanujan's two-prime bound. -/
theorem physical_minimum (h : Ramanujan) (hn : 4 ≤ n) :
    (∃ x ∈ radii n, DiagonalBoard n (board n (one x)) ∧ Mixed n (board n (one x)) ∧
      (directions n (board n (one x))).length = n/2 - best (radii n)) ∧
    (∀ p, DiagonalBoard n p → Mixed n p →
      n/2 - best (radii n) ≤ (directions n p).length ∧
      ((directions n p).length = n/2 - best (radii n) → SingleRadius n p)) :=
  physical_reduction (strict_radii h n) hn

/-! ## An independent finite certificate for the prime premise -/

def primeTest (p : Nat) :=
  decide (1 < p) && (List.range p).all (fun d => decide (d ≤ 1) || !(decide (d ∣ p)))

private theorem primeTest_sound {p : Nat} (hp : primeTest p = true) : IsPrime p := by
  simp only [primeTest, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, Bool.not_eq_true'] at hp
  refine ⟨hp.1,?_⟩
  intro d hd
  have dp := Nat.le_of_dvd (by have := hp.1; omega) hd
  by_cases lt : d < p
  · have nz : d ≠ 0 := by
      intro e
      have := hp.1
      subst d
      simp at hd
      omega
    rcases hp.2 d lt with t|t
    · left; omega
    · simp [hd] at t
  · right; omega

def covers : Nat → Nat → List (Nat × Nat) → Bool
  | lo,hi,[] => decide (hi < lo)
  | lo,hi,(p,q)::xs =>
    decide (p < q ∧ q ≤ lo) && primeTest p && primeTest q && covers (2*p) hi xs

theorem covers_sound {lo hi : Nat} {xs : List (Nat × Nat)} (pass : covers lo hi xs = true) :
    ∀ N, lo ≤ N → N ≤ hi → PrimePair N := by
  induction xs generalizing lo with
  | nil =>
    simp [covers] at pass
    intro N a b; omega
  | cons pair xs ih =>
    obtain ⟨p,q⟩ := pair
    simp only [covers,Bool.and_eq_true,decide_eq_true_eq] at pass
    obtain ⟨⟨⟨⟨lt,ql⟩,pp⟩,qp⟩,tail⟩ := pass
    intro N a b
    by_cases small : N < 2*p
    · exact ⟨p,q,by omega,primeTest_sound pp,primeTest_sound qp,by omega,by omega,
        small,by omega⟩
    · exact ih tail N (by omega) b

/-- A pair (p,q) certifies all N in the interval [q,2p). -/
def certificate : List (Nat × Nat) :=
  [(7,11),(11,13),(17,19),(29,31),(47,53),(83,89),(157,163),(311,313),
   (617,619),(1229,1231),(2441,2447),(4871,4877),(9733,9739),(19457,19463),
   (38891,38903),(77761,77773),(155509,155521),(310997,311009),(621941,621983)]

theorem certified_interval : ∀ N, 11 ≤ N → N ≤ 1243881 → PrimePair N :=
  covers_sound (xs := certificate) (by native_decide)

/-- A second route using only finite certificates. No number-theory premise. -/
theorem physical_certified (hn : 4 ≤ n) (upper : top n ≤ 1243881) :
    (∃ x ∈ radii n, DiagonalBoard n (board n (one x)) ∧ Mixed n (board n (one x)) ∧
      (directions n (board n (one x))).length = n/2 - best (radii n)) ∧
    (∀ p, DiagonalBoard n p → Mixed n p →
      n/2 - best (radii n) ≤ (directions n p).length ∧
      ((directions n p).length = n/2 - best (radii n) → SingleRadius n p)) := by
  apply physical_reduction _ hn
  by_cases big : 11 ≤ top n
  · exact prime_case (certified_interval _ big upper) big
  · unfold top at big
    exact test_sound (small ⟨n,by split at big <;> omega⟩)

#print axioms strict_star
#print axioms gap_classes
#print axioms large_prime_unique
#print axioms star_formula
#print axioms geometric_score
#print axioms physical_minimum
#print axioms physical_from_primes
#print axioms physical_certified

end Diagonal
