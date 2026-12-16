import HexQueens

/-!
# A twelvefold symmetry identity for the hexagonal queen sequences

The model is imported from HexQueens. No external libraries are used.
-/
namespace HexQueens

private theorem covers {α : Type} {xs ys : List α} (nd : xs.Nodup)
    (incl : ∀ x, x ∈ xs → x ∈ ys) (len : xs.length = ys.length) : xs.Perm ys := by
  classical
  induction xs generalizing ys with
  | nil =>
    have e := List.eq_nil_of_length_eq_zero len.symm
    rw [e]
  | cons x xs ih =>
    rw [List.nodup_cons] at nd
    have hx := incl x List.mem_cons_self
    have sub : ∀ y, y ∈ xs → y ∈ ys.erase x := by
      intro y hy
      rw [List.mem_erase_of_ne (show y ≠ x by intro e; subst y; exact nd.1 hy)]
      exact incl y (List.mem_cons.mpr (.inr hy))
    have len' : xs.length = (ys.erase x).length := by
      rw [List.length_erase_of_mem hx]; rw [List.length_cons] at len; omega
    exact (List.Perm.cons x (ih nd.2 sub len')).trans (List.perm_cons_erase hx).symm

private def total {α : Type} (l : List α) (f : α → Nat) := (l.map f).sum

private theorem total_perm {α : Type} {l r : List α} (f : α → Nat) (p : l.Perm r) :
    total l f = total r f := by
  induction p with
  | nil => rfl
  | cons x h ih => simp only [total,List.map_cons,List.sum_cons] at ih ⊢; omega
  | swap => simp only [total,List.map_cons,List.sum_cons]; omega
  | trans _ _ ih jh => exact ih.trans jh

private theorem total_map {α β : Type} (l : List α) (f : α → β) (g : β → Nat) :
    total (l.map f) g = total l (fun x => g (f x)) := by simp [total,Function.comp_def]

private theorem total_cons {α : Type} (x : α) (xs : List α) (f : α → Nat) :
    total (x::xs) f = f x + total xs f := rfl

private def axisRange : Nat → List Int
  | 0 => [0]
  | m+1 => ((m : Int)+1) :: (-((m : Int)+1)) :: axisRange m

private theorem axisRange_len (m : Nat) : (axisRange m).length = 2*m+1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [axisRange,List.length_cons,List.length_cons,ih]; omega

private theorem axisRange_mem (m : Nat) (x : Int) :
    x ∈ axisRange m ↔ -(m : Int) ≤ x ∧ x ≤ m := by
  induction m with
  | zero => simp [axisRange]; omega
  | succ m ih =>
    rw [axisRange,List.mem_cons,List.mem_cons,ih]; omega

private def oddI (x : Int) := (x % 2).toNat
private def zeroI (x : Int) := if x = 0 then 1 else 0

private theorem axisRange_odd (m : Nat) : total (axisRange m) oddI = 2*((m+1)/2) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [axisRange,total_cons,total_cons,ih]
    unfold oddI
    omega

private theorem axisRange_zero (m : Nat) : total (axisRange m) zeroI = 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [axisRange,total_cons,total_cons,ih]
    unfold zeroI
    have a : (m:Int)+1 ≠ 0 := by omega
    have b : -((m:Int)+1) ≠ 0 := by omega
    simp [a,b]

private theorem axis_values {n : Nat} {P : Board} (hn : 1 ≤ n) (h : Legal n P)
    {l : List Cell} (nd : l.Nodup) (len : l.length = 2*n-1) (mem : ∀ p, p ∈ l ↔ P p)
    (f : Cell → Int) (a : Axis) (eq : line a = f)
    (bound : ∀ p, inside n p → 1-(n:Int) ≤ f p ∧ f p < n) :
    (l.map f).Perm (axisRange (n-1)) := by
  apply covers
  · apply nd_map_inj nd
    intro p q hp hq e
    exact h.safe a p q ((mem _).mp hp) ((mem _).mp hq) (eq.symm ▸ e)
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    rw [axisRange_mem]
    have b := bound p (h.onBoard p ((mem _).mp hp))
    omega
  · rw [List.length_map,len,axisRange_len]; omega

private theorem invariant {P : Board} {l : List Cell} (nd : l.Nodup)
    (mem : ∀ p, p ∈ l ↔ P p) (g : Cell → Cell)
    (inj : ∀ p q, g p = g q → p = q) (stable : ∀ p, P p → P (g p)) :
    (l.map g).Perm l := by
  apply covers (nd_map_inj nd _ (fun p q _ _ => inj p q))
  · intro x hx
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
    exact (mem _).mpr (stable _ ((mem _).mp hq))
  · exact List.length_map _

/-- Select one sign from each opposite pair with at least one odd coordinate. -/
private def mark (p : Cell) : Nat :=
  if p.x % 2 = 1 then if p.x > 0 then 1 else 0
  else if p.y % 2 = 1 then if p.y > 0 then 1 else 0
  else 0

private theorem odd_cell (p : Cell) (h : p.x + p.y + p.z = 0) :
    oddI p.x + oddI p.y + oddI p.z = 2*(mark p + mark (neg p)) := by
  simp only [oddI,mark,neg]
  repeat' first | omega | split

private theorem odd_sum (l : List Cell) (plane : ∀ p, p ∈ l → p.x+p.y+p.z = 0) :
    total (l.map Cell.x) oddI + total (l.map Cell.y) oddI + total (l.map Cell.z) oddI =
      2*(total l mark + total (l.map neg) mark) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    have hp := odd_cell p (plane p List.mem_cons_self)
    have ht := ih (fun q hq => plane q (List.mem_cons.mpr (.inr hq)))
    simp only [List.map_cons,total_cons]
    omega

theorem half_turn {n : Nat} {P : Board} (hn : 1 ≤ n) (h : Legal n P)
    (stable : ∀ p, P p → P (neg p)) : n % 4 = 0 ∨ n % 4 = 1 := by
  obtain ⟨l,nd,len,mem⟩ := h.size
  have px := axis_values hn h nd len mem Cell.x .x rfl (fun _ hh => ⟨hh.2.1,hh.2.2.1⟩)
  have py := axis_values hn h nd len mem Cell.y .y rfl
    (fun _ hh => ⟨hh.2.2.2.1,hh.2.2.2.2.1⟩)
  have pz := axis_values hn h nd len mem Cell.z .z rfl (fun _ hh => hh.2.2.2.2.2)
  have pn := invariant nd mem neg (by
    intro p q e; cases p; cases q; simp [neg] at e ⊢; exact e) stable
  have sum := odd_sum l (fun p hp => (h.onBoard p ((mem _).mp hp)).1)
  rw [total_perm _ px,total_perm _ py,total_perm _ pz,total_perm _ pn,axisRange_odd] at sum
  omega

private def major (p : Cell) := if p.y < p.x ∧ p.z < p.x then 1 else 0

private theorem major_cell {n : Nat} {P : Board} (h : Legal n P)
    (rot : ∀ p, P p → P (cyc p)) (p : Cell) (hp : P p) :
    major p + major (cyc p) + major (cyc (cyc p)) + zeroI p.x = 1 := by
  have plane := (h.onBoard p hp).1
  have r1 := rot _ hp
  have r2 := rot _ r1
  have eq : p.x = p.y ∨ p.y = p.z ∨ p.z = p.x → p = cyc p := by
    rintro (e|e|e)
    · exact h.safe .x _ _ hp r1 e
    · exact h.safe .y _ _ hp r1 e
    · exact h.safe .z _ _ hp r1 e
  have zero : p.x = 0 → p = cyc (cyc p) := by
    intro e
    exact h.safe .xy _ _ hp r2 (by simp only [line,cyc]; omega)
  cases p
  simp only [cyc,Cell.mk.injEq,major,zeroI] at *
  repeat' first | omega | split

private theorem major_sum {n : Nat} {P : Board} (h : Legal n P)
    (rot : ∀ p, P p → P (cyc p)) (l : List Cell) (inc : ∀ p, p ∈ l → P p) :
    total l major + total (l.map cyc) major + total ((l.map cyc).map cyc) major +
      total (l.map Cell.x) zeroI = l.length := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    have hp := major_cell h rot p (inc _ List.mem_cons_self)
    have ht := ih (fun q hq => inc q (List.mem_cons.mpr (.inr hq)))
    simp only [List.map_cons,total_cons,List.length_cons]
    omega

theorem third_turn {n : Nat} {P : Board} (hn : 1 ≤ n) (h : Legal n P)
    (rot : ∀ p, P p → P (cyc p)) : n % 3 = 1 := by
  obtain ⟨l,nd,len,mem⟩ := h.size
  have px := axis_values hn h nd len mem Cell.x .x rfl (fun _ hh => ⟨hh.2.1,hh.2.2.1⟩)
  have pc := invariant nd mem cyc (by
    intro p q e; cases p; cases q; simp only [cyc,Cell.mk.injEq] at e ⊢; exact ⟨e.2.2,e.1,e.2.1⟩) rot
  have sum := major_sum h rot l (fun p hp => (mem _).mp hp)
  rw [total_perm _ (pc.map cyc),total_perm _ pc,total_perm _ px,axisRange_zero,len] at sum
  omega

/-! ## The group generated by the three coordinate operations -/

def C (P : Board) : Board := fun p => P (cyc p)
def N (P : Board) : Board := fun p => P (neg p)
def T (P : Board) : Board := fun p => P (swap p)

private theorem ccc (P : Board) : C (C (C P)) = P := rfl
private theorem nn (P : Board) : N (N P) = P := by
  funext p; simp [N,neg]
private theorem tt (P : Board) : T (T P) = P := rfl
private theorem nc (P : Board) : N (C P) = C (N P) := rfl
private theorem nt (P : Board) : N (T P) = T (N P) := rfl
private theorem tc (P : Board) : T (C P) = C (C (T P)) := rfl
private theorem tcc (P : Board) : T (C (C P)) = C (T P) := rfl

private theorem legal_pull {n : Nat} {P : Board} (h : Legal n P)
    (f g : Cell → Cell) (fg : ∀ p, f (g p) = p) (gf : ∀ p, g (f p) = p)
    (insideF : ∀ p, inside n (f p) → inside n p)
    (eqF : ∀ (a : Axis), ∃ b : Axis, ∀ p q, line a p = line a q → line b (f p) = line b (f q)) :
    Legal n (fun p => P (f p)) := by
  constructor
  · exact fun p hp => insideF p (h.onBoard _ hp)
  · intro a p q hp hq e
    obtain ⟨b,hb⟩ := eqF a
    have eq := congrArg g (h.safe b _ _ hp hq (hb p q e))
    rwa [gf,gf] at eq
  · obtain ⟨l,nd,len,mem⟩ := h.size
    have inj : ∀ p q, p ∈ l → q ∈ l → g p = g q → p = q := by
      intro p q _ _ e
      have eq := congrArg f e
      rwa [fg,fg] at eq
    refine ⟨l.map g, nd_map_inj nd _ inj, by rw [List.length_map,len], ?_⟩
    intro p; rw [List.mem_map]
    constructor
    · rintro ⟨q,hq,rfl⟩
      rw [fg]
      exact (mem q).mp hq
    · intro hp
      exact ⟨_,(mem _).mpr hp,gf _⟩

theorem legal_C {n : Nat} {P : Board} (h : Legal n P) : Legal n (C P) := by
  apply legal_pull h cyc (fun p => cyc (cyc p)) (fun _ => rfl) (fun _ => rfl)
  · intro p hp; simp only [inside,cyc] at *; omega
  · intro a; cases a
    · exact ⟨.z,fun _ _ e => e⟩
    · exact ⟨.x,fun _ _ e => e⟩
    · exact ⟨.y,fun _ _ e => e⟩
    · exact ⟨.zx,fun _ _ e => e⟩
    · exact ⟨.xy,fun _ _ e => e⟩
    · exact ⟨.yz,fun _ _ e => e⟩

theorem legal_N {n : Nat} {P : Board} (h : Legal n P) : Legal n (N P) := by
  have inv : ∀ p, neg (neg p) = p := by intro p; simp [neg]
  apply legal_pull h neg neg inv inv
  · intro p hp; simp only [inside,neg] at *; omega
  · intro a; refine ⟨a, ?_⟩
    intro p q e
    cases a <;> simp only [line,neg] at * <;> omega

theorem legal_T {n : Nat} {P : Board} (h : Legal n P) : Legal n (T P) := by
  apply legal_pull h swap swap (fun _ => rfl) (fun _ => rfl)
  · intro p hp; simp only [inside,swap] at *; omega
  · intro a; cases a
    · exact ⟨.y,fun _ _ e => e⟩
    · exact ⟨.x,fun _ _ e => e⟩
    · exact ⟨.z,fun _ _ e => e⟩
    · refine ⟨.xy, ?_⟩; intro p q e; simp only [line,swap] at *; omega
    · refine ⟨.zx, ?_⟩; intro p q e; simp only [line,swap] at *; omega
    · refine ⟨.yz, ?_⟩; intro p q e; simp only [line,swap] at *; omega

private theorem common_line {n : Nat} {P : Board} (hn : 2 ≤ n) (h : Legal n P)
    (a : Axis) (hc : ∀ p, P p → line a p = 0) : False := by
  obtain ⟨l,nd,len,mem⟩ := h.size
  let f := line a
  have d := nd_map_inj nd f (fun _ _ hp hq => h.safe _ _ _ ((mem _).mp hp) ((mem _).mp hq))
  have le := le_of_inclusion (ys := [0]) d (by
    intro y hy
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hy
    exact List.mem_singleton.mpr (hc _ ((mem _).mp hp)))
  rw [List.length_map,len,List.length_cons,List.length_nil] at le
  omega

theorem no_reflection {n : Nat} {P : Board} (hn : 2 ≤ n) (h : Legal n P) :
    T P ≠ P ∧ T P ≠ N P := by
  constructor
  · intro e
    apply common_line hn h .xy
    intro p hp
    have hr : P (swap p) := show T P p from e.symm ▸ hp
    have eq := congrArg Cell.x (h.safe .z _ _ hp hr rfl)
    simp only [swap] at eq
    simp only [line]; omega
  · intro e
    apply common_line hn h .z
    intro p hp
    have hr : P (neg (swap p)) := show N P (swap p) from e ▸ (show T P (swap p) from hp)
    have eq := congrArg Cell.z
      (h.safe .xy _ _ hp hr (by simp only [line,swap,neg]; omega))
    simp only [swap,neg] at eq
    simp only [line]; omega

def FreeOrder (n : Nat) := n%12 = 2 ∨ n%12 = 3 ∨ n%12 = 6 ∨ n%12 = 11

private theorem no_N {n : Nat} {P : Board} (h : Legal n P) (hf : FreeOrder n) :
    N P ≠ P := by
  intro e
  unfold FreeOrder at hf
  have b := half_turn (by omega : 1 ≤ n) h
    (fun p hp => show N P p from e.symm ▸ hp)
  omega

private theorem no_C {n : Nat} {P : Board} (h : Legal n P) (hf : FreeOrder n) :
    C P ≠ P := by
  intro e
  unfold FreeOrder at hf
  have b := third_turn (by omega : 1 ≤ n) h
    (fun p hp => show C P p from e.symm ▸ hp)
  omega

private def three (P : Board) := [P, C P, C (C P)]
private def six (P : Board) := three P ++ three (N P)

/-- Six rotations followed by the six images of a mirror copy. -/
def images (P : Board) := six P ++ six (T P)

private theorem three_C (P : Board) : (three (C P)).Perm (three P) :=
  List.perm_middle (l₁ := [C P,C (C P)]) (l₂ := []) (a := P)

private theorem three_eq {P Q : Board} (h : Q ∈ three P) : (three Q).Perm (three P) := by
  simp only [three,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · rfl
  · exact three_C _
  · exact (three_C _).trans (three_C _)

private theorem six_C (P : Board) : (six (C P)).Perm (six P) :=
  (three_C P).append (three_C (N P))

private theorem six_N (P : Board) : (six (N P)).Perm (six P) := by
  unfold six
  rw [nn]
  exact List.perm_append_comm

private theorem six_eq {P Q : Board} (h : Q ∈ six P) : (six Q).Perm (six P) := by
  rcases List.mem_append.mp h with h|h
  · simp only [three,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    · rfl
    · exact six_C _
    · exact (six_C _).trans (six_C _)
  · simp only [three,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    · exact six_N _
    · exact (six_C _).trans (six_N _)
    · exact (six_C _).trans ((six_C _).trans (six_N _))

private theorem T_six {P Q : Board} (h : Q ∈ six P) : T Q ∈ six (T P) := by
  simp only [six, three, List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at *
  rcases h with (rfl|rfl|rfl)|(rfl|rfl|rfl)
  · exact .inl (.inl rfl)
  · exact .inl (.inr (.inr rfl))
  · exact .inl (.inr (.inl rfl))
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inr rfl))
  · exact .inr (.inr (.inl rfl))

theorem images_perm {P Q : Board} (h : Q ∈ images P) : (images Q).Perm (images P) := by
  rcases List.mem_append.mp h with h|h
  · exact (six_eq h).append (six_eq (T_six h))
  · exact ((six_eq h).append (six_eq (T_six h))).trans List.perm_append_comm

private theorem three_legal {n : Nat} {P Q : Board} (h : Legal n P) (m : Q ∈ three P) :
    Legal n Q := by
  simp only [three,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  · exact h
  · exact legal_C h
  · exact legal_C (legal_C h)

private theorem six_legal {n : Nat} {P Q : Board} (h : Legal n P) (m : Q ∈ six P) :
    Legal n Q :=
  (List.mem_append.mp m).elim (three_legal h) (three_legal (legal_N h))

theorem images_legal {n : Nat} {P Q : Board} (h : Legal n P) (m : Q ∈ images P) :
    Legal n Q :=
  (List.mem_append.mp m).elim (six_legal h) (six_legal (legal_T h))

private theorem three_distinct {n : Nat} {P : Board} (h : Legal n P) (hf : FreeOrder n) :
    (three P).Nodup := by
  have ne1 := no_C h hf
  have ne2 := no_C (legal_C h) hf
  have ne3 := no_C (legal_C (legal_C h)) hf
  rw [ccc] at ne3
  simp [three,ne1.symm,ne2.symm,ne3]

private theorem no_mixed {n : Nat} {P : Board} (h : Legal n P) (hf : FreeOrder n) :
    N P ∉ three P := by
  intro he
  simp only [three,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with e|e|e
  · exact no_N h hf e
  · have eq := congrArg N e
    rw [nn,nc,e] at eq
    exact no_C (legal_C (legal_C h)) hf eq
  · have eq := congrArg N e
    rw [nn,nc,nc,e,ccc] at eq
    exact no_C h hf eq.symm

private theorem six_distinct {n : Nat} {P : Board} (h : Legal n P) (hf : FreeOrder n) :
    (six P).Nodup := by
  refine List.nodup_append.mpr ⟨three_distinct h hf,three_distinct (legal_N h) hf,?_⟩
  rintro Q hQ R hR rfl
  have perm := (three_eq hR).symm.trans (three_eq hQ)
  exact no_mixed h hf (perm.mem_iff.mp (show N P ∈ three (N P) from List.mem_cons_self))

private theorem no_mirror {n : Nat} {P : Board} (h : Legal n P) (hn : 2 ≤ n) :
    T P ∉ six P := by
  intro he
  simp only [six,three,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at he
  have f₁ := no_reflection hn h
  have f₂ := no_reflection hn (legal_C h)
  have f₃ := no_reflection hn (legal_C (legal_C h))
  rcases he with (e|e|e)|(e|e|e)
  · exact f₁.1 e
  · exact f₃.1 (congrArg C e)
  · exact f₂.1 (congrArg (fun X => C (C X)) e)
  · exact f₁.2 e
  · exact f₃.2 (congrArg C e)
  · exact f₂.2 (congrArg (fun X => C (C X)) e)

/-- No two images of a board coincide at any of the four specified residues. -/
theorem twelve_distinct {n : Nat} {P : Board} (h : Legal n P) (hf : FreeOrder n) :
    (images P).Nodup := by
  refine List.nodup_append.mpr ⟨six_distinct h hf,six_distinct (legal_T h) hf,?_⟩
  rintro Q hQ R hR rfl
  have perm := (six_eq hR).symm.trans (six_eq hQ)
  exact no_mirror h (by unfold FreeOrder at hf; omega)
    (perm.mem_iff.mp (show T P ∈ six (T P) from List.mem_cons_self))

/-! ## Count classes, with no arbitrary choice of orientation -/

def classOf (P : Board) : Board → Prop := fun Q => Q ∈ images P

theorem same_class {P Q : Board} (m : Q ∈ images P) : classOf Q = classOf P := by
  funext R
  exact propext (images_perm m).mem_iff

theorem same_class_iff (P Q : Board) : classOf Q = classOf P ↔ Q ∈ images P := by
  refine ⟨fun e => ?_,same_class⟩
  have own : classOf Q Q := List.mem_cons_self
  rw [e] at own
  exact own

noncomputable def classes (n : Nat) := distinct ((boards n).map classOf)

/-- Number of legal boards up to rotations and reflections, as in A309669. -/
noncomputable def B (n : Nat) := (classes n).length

private theorem class_mem {n : Nat} {c : Board → Prop} :
    c ∈ classes n ↔ ∃ P, Legal n P ∧ classOf P = c := by
  simp only [classes,distinct_mem,List.mem_map,boards_mem]

open Classical in
private noncomputable def members (n : Nat) (c : Board → Prop) :=
  (boards n).filter (fun P => decide (classOf P = c))

private theorem members_mem {n : Nat} {c : Board → Prop} {P : Board} :
    P ∈ members n c ↔ Legal n P ∧ classOf P = c := by
  classical
  simp only [members,List.mem_filter,boards_mem,decide_eq_true_eq]

private theorem members_nd (n : Nat) (c : Board → Prop) : (members n c).Nodup := by
  classical
  exact (boards_nodup n).filter _

private theorem class_twelve {n : Nat} (hf : FreeOrder n)
    {c : Board → Prop} (hc : c ∈ classes n) : (members n c).length = 12 := by
  obtain ⟨P,hP,rfl⟩ := class_mem.mp hc
  have sub : ∀ Q, Q ∈ members n (classOf P) ↔ Q ∈ images P := by
    intro Q
    rw [members_mem,same_class_iff]
    exact ⟨And.right,fun m => ⟨images_legal hP m,m⟩⟩
  have a := le_of_inclusion (members_nd n (classOf P)) (fun Q => (sub Q).mp)
  have b := le_of_inclusion (twelve_distinct hP hf) (fun Q => (sub Q).mpr)
  exact Nat.le_antisymm a b

private theorem union_nd (n : Nat) (l : List (Board → Prop)) (nd : l.Nodup) :
    (l.flatMap (members n)).Nodup := by
  induction l with
  | nil => simp
  | cons c l ih =>
    rw [List.nodup_cons] at nd
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨members_nd _ _,ih nd.2,?_⟩
    rintro P hp Q hq rfl
    obtain ⟨d,hd,hm⟩ := List.mem_flatMap.mp hq
    have eq := (members_mem.mp hm).2.symm.trans (members_mem.mp hp).2
    exact nd.1 (eq ▸ hd)

private theorem quotient_formula (n : Nat) :
    A n = ((classes n).flatMap (members n)).length := by
  let L := (classes n).flatMap (members n)
  have all : ∀ P, P ∈ L ↔ P ∈ boards n := by
    intro P
    rw [boards_mem]
    constructor
    · intro hp
      obtain ⟨c,_,m⟩ := List.mem_flatMap.mp hp
      exact (members_mem.mp m).1
    · intro h
      exact List.mem_flatMap.mpr ⟨classOf P,class_mem.mpr ⟨P,h,rfl⟩,members_mem.mpr ⟨h,rfl⟩⟩
  exact Nat.le_antisymm (le_of_inclusion (boards_nodup n) (fun P => (all P).mpr))
    (le_of_inclusion (union_nd n (classes n) (distinct_nodup _)) (fun P => (all P).mp))

/-- If n is 2, 3, 6 or 11 modulo 12, A309746(n) = 12*A309669(n). -/
theorem twelvefold (n : Nat)
    (hf : n%12 = 2 ∨ n%12 = 3 ∨ n%12 = 6 ∨ n%12 = 11) :
    A n = 12 * B n := by
  have all : ∀ l : List (Board → Prop), (∀ c, c ∈ l → c ∈ classes n) →
      (l.flatMap (members n)).length = 12 * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons c l ih =>
      intro inc
      have hc := inc c List.mem_cons_self
      have rest := ih (fun d hd => inc d (List.mem_cons.mpr (.inr hd)))
      rw [List.flatMap_cons,List.length_append,class_twelve hf hc,rest,List.length_cons]
      omega
  rw [quotient_formula]
  exact all _ (fun _ h => h)

#print axioms half_turn
#print axioms third_turn
#print axioms no_reflection
#print axioms twelve_distinct
#print axioms same_class_iff
#print axioms twelvefold

end HexQueens
