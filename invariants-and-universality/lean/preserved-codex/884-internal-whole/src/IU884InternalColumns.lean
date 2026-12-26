import IU884Internal

/-!
# §8.8.4 in a membership structure. Internal columns and finite estimates.

This is a partial proof delta for inv:l:strong, not a proof of Whole.
The sole project import is the unchanged membership-model module.
All tuples, words, energies, valuations and trace witnesses are in M.
The fixed 64 instructions are indexed by ordinary Fin 64 and assembled
as one graph on the corresponding numeral of M. Index M is the subtype
of members of the internal omega. No standardness assumption is made.
-/

/-! ## Bits -/

/-!
## Finite binary instructions over the model's omega

No recursion on external representatives of model numbers. The only external
recursion in the addressing scheme is on the fixed finite instruction words.
-/
namespace InvariantsUniversality.Internal884.Column
open ZF
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
noncomputable section

abbrev Index (M : Type u) [lang.Structure M] [ZF M] := {i : M // i ∈ₘ ωₘ}

def Represents (r : M) (g : Index M → Index M) :=
  MapOn r ωₘ ωₘ ∧ ∀ i, edge r i.val (g i).val

theorem Represents.atEdge {r : M} {g : Index M → Index M}
    (h : Represents r g) (i : Index M) (y : M) :
    edge r i.val y ↔ y = (g i).val :=
  ⟨fun t => h.1.2.2 _ _ _ t (h.2 i), fun e => e.symm ▸ h.2 i⟩

theorem realizeRule (g : Index M → Index M) (P : M → M → Prop)
    (d : FO (fun e : Bool → M => P (e false) (e true)))
    (w : ∀ i : Index M, ∀ y, P i.val y ↔ y = (g i).val) :
    ∃ r, Represents r g := by
  obtain ⟨r,h,s⟩ := graph_of (a:=ωₘ) (b:=ωₘ) P d
    (fun x hx => ⟨_,(g ⟨x,hx⟩).property,(w ⟨x,hx⟩ _).mpr rfl⟩)
    (fun x hx y z a b => ((w ⟨x,hx⟩ y).mp a).trans ((w ⟨x,hx⟩ z).mp b).symm)
  exact ⟨r,h,fun i => (s _ _).mpr ⟨i.property,(w i _).mpr rfl⟩⟩

def dbl (M : Type u) [lang.Structure M] [ZF M] : M := double_exists.choose
theorem twice_graph : Doubler (dbl M) := double_exists.choose_spec

def low (x : Index M) : Index M :=
  let t := (twice_graph (M:=M)).1.2.1 x.val x.property
  ⟨t.choose,(twice_graph (M:=M)).1.val t.choose_spec |>.2⟩

theorem low_edge (x : Index M) : edge (dbl M) x.val (low x).val :=
  ((twice_graph (M:=M)).1.2.1 x.val x.property).choose_spec

def push (c : Bool) (x : Index M) : Index M :=
  if c then ⟨succ (low x).val, next_nat (low x).property⟩ else low x

theorem push_rep (c : Bool) : ∃ r : M, Represents r (push c) := by
  cases c with
  | false => exact ⟨_,twice_graph.1,low_edge⟩
  | true =>
    refine realizeRule _ (fun x y => ∃ t, edge (dbl M) x t ∧ IsSucc t y)
      (by iu884_formula) ?_
    intro i y
    constructor
    · rintro ⟨t,k,w⟩
      rw [twice_graph.1.2.2 _ _ _ k (low_edge i)] at w
      exact succ_eq w
    · rintro rfl
      exact ⟨_,low_edge i,mem_succ _⟩

theorem split (x : Index M) : ∃ c y, x = push c y := by
  rcases twice_graph.split x.val x.property with ⟨i,t⟩|⟨i,y,t,s⟩
  · let z : Index M := ⟨i,(twice_graph.1.val t).1⟩
    exact ⟨false,z,Subtype.ext (twice_graph.1.2.2 _ _ _ t (low_edge z))⟩
  · let z : Index M := ⟨i,(twice_graph.1.val t).1⟩
    exact ⟨true,z,Subtype.ext ((succ_eq s).trans
      (congrArg succ (twice_graph.1.2.2 _ _ _ t (low_edge z))))⟩

theorem push_inj {x y : Index M} {b c : Bool} (e : push b x = push c y) :
    b = c ∧ x = y := by
  have t := congrArg Subtype.val e
  have inj (h : (low x).val = (low y).val) : x = y :=
    Subtype.ext (twice_graph.inj.2 _ _ _ (low_edge x) (h.symm ▸ low_edge y))
  cases b <;> cases c
  · exact ⟨rfl,inj t⟩
  · change (low x).val = succ (low y).val at t
    exact (twice_graph.odd (low_edge y) (j:=x.val) (t ▸ low_edge x)).elim
  · change succ (low x).val = (low y).val at t
    exact (twice_graph.odd (low_edge x) (j:=y.val) (t.symm ▸ low_edge y)).elim
  · exact ⟨rfl,inj (succ_inj t)⟩

theorem low_bound (x : Index M) : Sub x.val (low x).val := by
  have h : ∀ i : M, i ∈ₘ ωₘ → ∀ t, edge (dbl M) i t → Sub i t := by
    refine omega_induction (fun i => ∀ t, edge (dbl M) i t → Sub i t)
      (by iu884_formula) (fun _ _ => empty_sub _) ?_
    intro i hi ih t ht
    obtain ⟨v,hv⟩ := twice_graph.1.2.1 _ hi
    rw [twice_graph.1.2.2 _ _ _ ht (twice_graph.2.2 _ _ hv)]
    have q := (twice_graph.1.val hv).2
    have s : i ∈ₘ succ v := by
      rcases nat_compare i hi v q with h|h|h
      · exact (mem_succ _ _).mpr (.inl h)
      · exact (mem_succ _ _).mpr (.inr h)
      · exact (mem_irrefl _ (ih _ hv _ h)).elim
    exact sub_trans (nat_succ_le _ (next_nat q) _ s) (fun _ l => (mem_succ _ _).mpr (.inl l))
  exact h _ x.property _ (low_edge x)

theorem push_bound (c : Bool) (x : Index M) : Sub x.val (push c x).val := by
  cases c
  · exact low_bound x
  · exact sub_trans (low_bound x) (fun _ l => (mem_succ _ _).mpr (.inl l))

theorem push_lt {x y : Index M} (h : x.val ∈ₘ y.val) (b c : Bool) :
    (push b x).val ∈ₘ (push c y).val := by
  have u : ∀ i : M, i ∈ₘ ωₘ → x.val ∈ₘ i →
      ∀ t, edge (dbl M) i t → succ (low x).val ∈ₘ t := by
    refine omega_induction (fun i => x.val ∈ₘ i →
        ∀ t, edge (dbl M) i t → succ (low x).val ∈ₘ t)
      (by iu884_formula) (fun h => (zero _ h).elim) ?_
    intro i hi ih a t ht
    obtain ⟨v,hv⟩ := twice_graph.1.2.1 _ hi
    rw [twice_graph.1.2.2 _ _ _ ht (twice_graph.2.2 _ _ hv)]
    rcases (mem_succ _ _).mp a with q|q
    · exact (mem_succ _ _).mpr (.inl ((mem_succ _ _).mpr (.inl (ih q _ hv))))
    · rw [← q] at hv
      rw [twice_graph.1.2.2 _ _ _ hv (low_edge x)]
      exact successor_mem _
  have v := u _ y.property h _ (low_edge y)
  have t : (push b x).val ∈ₘ (low y).val := by
    cases b
    · exact nat_trans _ (low y).property _ v _ (successor_mem _)
    · exact v
  cases c
  · exact t
  · exact (mem_succ _ _).mpr (.inl t)

end
end InvariantsUniversality.Internal884.Column

/-! ## Chart -/

namespace InvariantsUniversality.Internal884.Column
open ZF
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
noncomputable section

/-- The first six bits name the letter. A one in position six
flags a nonroot. Words are written least significant bit first. -/
def cone : List Bool → Index M → Index M
  | [] => push true
  | b :: p => fun x => push b (cone p x)

def parity (x : Index M) : Bool := (split x).choose
def half (x : Index M) : Index M := (split x).choose_spec.choose
theorem rebuild (x : Index M) : x = push (parity x) (half x) :=
  (split x).choose_spec.choose_spec

/-- The complementary chart skips precisely one cone. -/
def skip : List Bool → Index M → Index M
  | [] => push false
  | b :: p => fun x => push (parity x)
      (if parity x = b then skip p (half x) else half x)

theorem skip_push (p : List Bool) (b c : Bool) (x : Index M) :
    skip (b :: p) (push c x) = push c (if c = b then skip p x else x) := by
  have t := push_inj (rebuild (push c x))
  simp only [skip,← t.1,← t.2]

theorem cone_rep (p : List Bool) : ∃ r : M, Represents r (cone p) := by
  induction p with
  | nil => exact push_rep true
  | cons b p ih =>
    obtain ⟨s,hs⟩ := ih
    obtain ⟨t,ht⟩ := push_rep (M:=M) b
    refine realizeRule _ (fun x y => ∃ z, edge s x z ∧ edge t z y)
      (by iu884_formula) ?_
    intro i y
    constructor
    · rintro ⟨z,k,l⟩
      rw [(hs.atEdge i _).mp k] at l
      exact (ht.atEdge _ _).mp l
    · rintro rfl
      exact ⟨_,hs.2 i,ht.2 _⟩

theorem prefix_preimage {s : M} {b : Bool} (h : Represents s (push b)) {z : M}
    {c : Bool} {i : Index M} (a : edge s z (push c i).val) : b = c ∧ z = i.val := by
  let j : Index M := ⟨z,(h.1.val a).1⟩
  have t := push_inj (show push c i = push b j from Subtype.ext ((h.atEdge j _).mp a))
  exact ⟨t.1.symm,congrArg Subtype.val t.2.symm⟩

def ChangeBelow (s t r x y : M) :=
  (∃ z w, edge s z x ∧ edge r z w ∧ edge s w y) ∨
  ((∃ z, edge t z x) ∧ y = x)

theorem skip_rep (p : List Bool) : ∃ r : M, Represents r (skip p) := by
  induction p with
  | nil => exact push_rep false
  | cons b p ih =>
    obtain ⟨r,hr⟩ := ih
    obtain ⟨s,hs⟩ := push_rep (M:=M) b
    obtain ⟨t,ht⟩ := push_rep (M:=M) (!b)
    refine realizeRule _ (ChangeBelow s t r) (by iu884_formula) ?_
    intro i y
    obtain ⟨c,x,rfl⟩ := split i
    rw [skip_push]
    constructor
    · rintro (⟨z,w,a,k,l⟩|⟨⟨z,a⟩,rfl⟩)
      · obtain ⟨rfl,rfl⟩ := prefix_preimage hs a
        rw [ite_eq_left rfl]
        rw [(hr.atEdge x w).mp k] at l
        exact (hs.atEdge _ _).mp l
      · obtain ⟨rfl,_⟩ := prefix_preimage ht a
        rw [ite_eq_right (by cases b <;> decide : (!b) ≠ b)]
    · rintro rfl
      by_cases e : c = b
      · subst c
        rw [ite_eq_left rfl]
        exact .inl ⟨_,_,hs.2 x,hr.2 x,hs.2 _⟩
      · have u : c = !b := by cases c <;> cases b <;> trivial
        rw [ite_eq_right e,u]
        exact .inr ⟨⟨_,ht.2 x⟩,rfl⟩

theorem partition (p : List Bool) (x : Index M) :
    (∃ i, x = cone p i) ∨ (∃ i, x = skip p i) := by
  induction p generalizing x with
  | nil =>
    obtain ⟨c,i,rfl⟩ := split x
    cases c
    · exact .inr ⟨_,rfl⟩
    · exact .inl ⟨_,rfl⟩
  | cons b p ih =>
    obtain ⟨c,i,rfl⟩ := split x
    by_cases e : c = b
    · subst c
      rcases ih i with ⟨y,rfl⟩|⟨y,rfl⟩
      · exact .inl ⟨_,rfl⟩
      · exact .inr ⟨push b y,by rw [skip_push,ite_eq_left rfl]⟩
    · exact .inr ⟨push c i,by rw [skip_push,ite_eq_right e]⟩

theorem cone_inj {p q : List Bool} {x y : Index M} (l : p.length = q.length)
    (e : cone p x = cone q y) : p = q ∧ x = y := by
  induction p generalizing q with
  | nil =>
    cases q
    · exact ⟨rfl,(push_inj e).2⟩
    · simp at l
  | cons b p ih =>
    cases q with
    | nil => simp at l
    | cons c q =>
      have a := push_inj e
      obtain ⟨rfl,t⟩ := ih (Nat.succ.inj l) a.2
      exact ⟨by rw [a.1],t⟩

theorem skip_inj {p : List Bool} {x y : Index M} (e : skip p x = skip p y) :
    x = y := by
  induction p generalizing x y with
  | nil => exact (push_inj e).2
  | cons b p ih =>
    obtain ⟨c,i,rfl⟩ := split x
    obtain ⟨d,j,rfl⟩ := split y
    rw [skip_push,skip_push] at e
    obtain ⟨rfl,t⟩ := push_inj e
    apply congrArg (push c)
    by_cases h : c = b
    · rw [ite_eq_left h,ite_eq_left h] at t
      exact ih t
    · rwa [ite_eq_right h,ite_eq_right h] at t

theorem disjoint (p : List Bool) (x y : Index M) : cone p x ≠ skip p y := by
  induction p generalizing y with
  | nil => exact fun h => Bool.noConfusion (push_inj h).1
  | cons b p ih =>
    obtain ⟨c,i,rfl⟩ := split y
    rw [skip_push,cone]
    intro e
    obtain ⟨rfl,t⟩ := push_inj e
    rw [ite_eq_left rfl] at t
    exact ih _ t

theorem cone_mono (p : List Bool) {x y : Index M} (s : Sub x.val y.val) :
    Sub (cone p x).val (cone p y).val := by
  have t (b : Bool) (i j : Index M) (l : Sub i.val j.val) :
      Sub (push b i).val (push b j).val := by
    rcases nat_compare _ i.property _ j.property with k|k|k
    · exact nat_trans _ (push b j).property _ (push_lt k b b)
    · rw [show i = j from Subtype.ext k]
      exact sub_self _
    · exact (mem_irrefl _ (l _ k)).elim
  induction p with
  | nil => exact t _ _ _ s
  | cons b p ih => exact t _ _ _ ih

theorem cone_above (p : List Bool) (x : Index M) : x.val ∈ₘ (cone p x).val := by
  induction p with
  | nil =>
    rcases nat_compare _ x.property _ (low x).property with h|h|h
    · exact (mem_succ _ _).mpr (.inl h)
    · exact (mem_succ _ _).mpr (.inr h)
    · exact (mem_irrefl _ (low_bound x _ h)).elim
  | cons b p ih => exact push_bound b _ _ ih

/-- A child in any cone is above its parent, even at nonstandard indices. -/
theorem grows {p q : List Bool} (l : p.length = q.length) (x : Index M) :
    (skip p x).val ∈ₘ (cone q x).val := by
  induction p generalizing q x with
  | nil =>
    cases q
    · exact successor_mem _
    · simp at l
  | cons b p ih =>
    cases q with
    | nil => simp at l
    | cons c q =>
      obtain ⟨a,t,rfl⟩ := split x
      rw [skip_push,cone]
      apply push_lt
      apply cone_mono q (push_bound a t)
      by_cases e : a = b
      · rw [ite_eq_left e]
        exact ih (Nat.succ.inj l) _
      · rw [ite_eq_right e]
        exact cone_above _ _
end
end InvariantsUniversality.Internal884.Column

/-! ## Letters -/

namespace InvariantsUniversality.Internal884.Column
open ZF
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
noncomputable section

abbrev Letter := Fin 64

def rev (s : Letter) : Letter := ⟨63 - s.val, by omega⟩

theorem reverse_twice (s : Letter) : rev (rev s) = s := by
  apply Fin.ext
  simp only [rev]
  omega

theorem reverse_ne (s : Letter) : rev s ≠ s := by
  intro e
  have t : 63 - s.val = s.val := congrArg Fin.val e
  omega

def bits : ℕ → ℕ → List Bool
  | 0, _ => []
  | n+1, i => decide (i % 2 = 1) :: bits n (i / 2)

theorem bits_len (n i : ℕ) : (bits n i).length = n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [bits,ih]

theorem bits_inj {n i j : ℕ} (l : i < 2^n) (k : j < 2^n)
    (e : bits n i = bits n j) : i = j := by
  induction n generalizing i j with
  | zero => simp at l k; omega
  | succ n ih =>
    rw [bits,bits] at e
    obtain ⟨t,u⟩ := List.cons.inj e
    have b : i % 2 = 1 ↔ j % 2 = 1 := by simpa using t
    rw [Nat.pow_succ] at k l
    have w := ih (i:=i/2) (j:=j/2) (by omega) (by omega) u
    omega

def tag (s : Letter) := bits 6 s.val
def child (s : Letter) : Index M → Index M := cone (tag s)
def parent (s : Letter) : Index M → Index M := skip (tag (rev s))

theorem tag_len (s t : Letter) : (tag s).length = (tag t).length :=
  (bits_len _ _).trans (bits_len _ _).symm

theorem child_inj {s t : Letter} {x y : Index M}
    (e : child s x = child t y) : s = t ∧ x = y := by
  obtain ⟨k,l⟩ := cone_inj (tag_len s t) e
  exact ⟨Fin.ext (bits_inj s.isLt t.isLt k),l⟩

theorem parent_lt (s : Letter) (i : Index M) : (parent s i).val ∈ₘ (child s i).val :=
  grows (tag_len _ _) _

def Route (s : Letter) (x y : Index M) :=
  (∃ t, x = parent s t ∧ y = child s t) ∨
  (∃ t, x = child (rev s) t ∧ y = parent (rev s) t)

theorem backward {s : Letter} {x y : Index M} (r : Route s x y) :
    Route (rev s) y x := by
  unfold Route
  rw [reverse_twice]
  rcases r with ⟨t,rfl,rfl⟩|⟨t,rfl,rfl⟩
  · exact .inr ⟨_,rfl,rfl⟩
  · exact .inl ⟨_,rfl,rfl⟩

theorem route_total (s : Letter) (x : Index M) : ∃ y, Route s x y := by
  rcases partition (tag (rev s)) x with ⟨t,rfl⟩|⟨t,rfl⟩
  · exact ⟨_,.inr ⟨t,rfl,rfl⟩⟩
  · exact ⟨_,.inl ⟨t,rfl,rfl⟩⟩

theorem route_unique {s : Letter} {x y z : Index M}
    (p : Route s x y) (q : Route s x z) : y = z := by
  rcases p with ⟨t,rfl,rfl⟩|⟨t,rfl,rfl⟩ <;>
    rcases q with ⟨u,k,rfl⟩|⟨u,k,rfl⟩
  · exact congrArg _ (skip_inj k)
  · exact (disjoint _ _ _ k.symm).elim
  · exact (disjoint _ _ _ k).elim
  · exact congrArg _ (child_inj k).2

/-- The unique possible exception to strict growth is a cancellation. -/
theorem unique_descent {s t : Letter} {x y z : Index M}
    (p : Route s x y) (q : Route t x z) (l : ¬x.val ∈ₘ y.val) (k : ¬x.val ∈ₘ z.val) :
    s = t := by
  rcases p with ⟨i,rfl,rfl⟩|⟨i,rfl,rfl⟩
  · exact (l (parent_lt _ _)).elim
  rcases q with ⟨j,a,rfl⟩|⟨j,a,rfl⟩
  · rw [a] at k
    exact (k (parent_lt _ _)).elim
  · simpa only [reverse_twice] using congrArg rev (child_inj a).1

theorem lookup_pair {a b : M} {u v : Index M → Index M}
    (hu : Represents a u) (hv : Represents b v) (x : Index M) (y : M) :
    (∃ t, edge a t x.val ∧ edge b t y) ↔ (∃ t, x = u t ∧ y = (v t).val) := by
  constructor
  · rintro ⟨t,k,l⟩
    let i : Index M := ⟨t,(hu.1.val k).1⟩
    exact ⟨i,Subtype.ext ((hu.atEdge i _).mp k),(hv.atEdge i _).mp l⟩
  · rintro ⟨t,rfl,rfl⟩
    exact ⟨_,hu.2 t,hv.2 t⟩

def move (s : Letter) (x : Index M) : Index M := (route_total s x).choose
theorem moves (s : Letter) (x : Index M) : Route s x (move s x) :=
  (route_total s x).choose_spec

theorem undo (s : Letter) (x : Index M) : move (rev s) (move s x) = x :=
  route_unique (moves _ _) (backward (moves _ _))

theorem move_rep (s : Letter) : ∃ r : M, Represents r (move s) := by
  obtain ⟨a,ha⟩ := skip_rep (M:=M) (tag (rev s))
  obtain ⟨b,hb⟩ := cone_rep (M:=M) (tag s)
  obtain ⟨c,hc⟩ := cone_rep (M:=M) (tag (rev s))
  obtain ⟨d,hd⟩ := skip_rep (M:=M) (tag (rev (rev s)))
  refine realizeRule _ (fun x y =>
    (∃ t, edge a t x ∧ edge b t y) ∨ (∃ t, edge c t x ∧ edge d t y))
    (by iu884_formula) ?_
  intro i y
  rw [lookup_pair ha hb,lookup_pair hc hd]
  constructor
  · rintro (⟨t,p,rfl⟩|⟨t,p,rfl⟩)
    · exact congrArg Subtype.val (route_unique (s:=s) (.inl ⟨t,p,rfl⟩) (moves _ _))
    · exact congrArg Subtype.val (route_unique (s:=s) (.inr ⟨t,p,rfl⟩) (moves _ _))
  · rintro rfl
    rcases moves s i with ⟨t,p,e⟩|⟨t,p,e⟩
    · exact .inl ⟨t,p,congrArg Subtype.val e⟩
    · exact .inr ⟨t,p,congrArg Subtype.val e⟩

theorem move_bij {s : Letter} {r : M} (h : Represents r (move s)) :
    Bijection r ωₘ ωₘ := by
  refine ⟨h.1,?_,?_⟩
  · intro x y z u v
    let i : Index M := ⟨x,(h.1.val u).1⟩
    let j : Index M := ⟨y,(h.1.val v).1⟩
    have e : move s i = move s j :=
      Subtype.ext (((h.atEdge i _).mp u).symm.trans ((h.atEdge j _).mp v))
    have t := congrArg (move (rev s)) e
    rw [undo,undo] at t
    exact congrArg Subtype.val t
  · intro z hz
    let x : Index M := ⟨z,hz⟩
    have h' := h.2 (move (rev s) x)
    rw [show move s (move (rev s) x) = x by
      simpa only [reverse_twice] using undo (rev s) x] at h'
    exact ⟨_,h'⟩
end
end InvariantsUniversality.Internal884.Column

/-! ## Grid -/

namespace InvariantsUniversality.Internal884.Column
open ZF
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
noncomputable section

variable {x y z k n m i j a b : M}

/-- The chart (k,h) ↦ 2^k(2h+1) - 1. -/
def Cell (k h x : M) := ∃ y, IsSucc x y ∧ Address (dbl M) k h y

theorem cell_inj (p : Cell k n x) (q : Cell j m x) : k = j ∧ n = m := by
  obtain ⟨y,a,c⟩ := p
  obtain ⟨z,b,d⟩ := q
  rw [succ_eq a] at c
  rw [succ_eq b] at d
  exact address_inj twice_graph c d

theorem cell_unique (p : Cell k n x) (q : Cell k n y) : x = y := by
  obtain ⟨v,a,c⟩ := p
  obtain ⟨w,b,d⟩ := q
  exact succ_inj ((succ_eq a).symm.trans ((address_unique twice_graph c d).trans (succ_eq b)))

theorem cell_total (hk : k ∈ₘ ωₘ) (hn : n ∈ₘ ωₘ) :
    ∃ x : M, x ∈ₘ ωₘ ∧ Cell k n x := by
  have pos : ∀ j, j ∈ₘ ωₘ → ∀ t, Address (dbl M) j n t → ¬t = ∅ₘ := by
    refine omega_induction (fun j => ∀ t, Address (dbl M) j n t → ¬t = ∅ₘ)
      (by iu884_formula) ?_ ?_
    · intro t q
      obtain ⟨v,_,rfl⟩ := address_zero q
      exact succ_ne_zero _
    · intro j _ ih t q e
      obtain ⟨v,u,r⟩ := address_back twice_graph q
      subst t
      exact ih v u (twice_graph.inj.2 _ _ _ r twice_graph.2.1)
  obtain ⟨t,ht,l⟩ := address_total twice_graph hk hn
  rcases nat_cases _ ht with h|⟨x,hx,b⟩
  · exact (pos _ hk _ l h).elim
  exact ⟨x,hx,_,b,l⟩

theorem low_grows (i : Index M) (e : i.val ≠ ∅ₘ) : i.val ∈ₘ (low i).val := by
  rcases nat_cases _ i.property with l|⟨v,hv,k⟩
  · exact (e l).elim
  have q := low_edge i
  rw [succ_eq k] at q
  let j : Index M := ⟨v,hv⟩
  rw [succ_eq k,twice_graph.1.2.2 _ _ _ q (twice_graph.2.2 _ _ (low_edge j))]
  exact (mem_succ _ _).mpr (succ_before v _ (next_nat (low j).property) (cone_above [] j))

/-- Internal strong induction by an initial segment of counterexamples.
Removing a positive factor of two strictly decreases the index. -/
theorem cell_onto (hx : x ∈ₘ ωₘ) :
    ∃ k n, k ∈ₘ ωₘ ∧ n ∈ₘ ωₘ ∧ Cell k n x := by
  let P := fun y => ∃ k n, k ∈ₘ ωₘ ∧ n ∈ₘ ωₘ ∧ Address (dbl M) k n y
  obtain ⟨S,w⟩ := separation ωₘ (fun y => ¬y = ∅ₘ ∧ ¬P y) (by iu884_formula)
  suffices h : S = ∅ₘ by
    have u : P (succ x) := by
      by_contra v
      have t := (w _).mpr ⟨next_nat hx,succ_ne_zero x,v⟩
      rw [h] at t
      exact zero _ t
    obtain ⟨k,n,hk,hn,t⟩ := u
    exact ⟨_,_,hk,hn,_,mem_succ _,t⟩
  by_contra h
  obtain ⟨y,hy,d⟩ := foundation S h
  obtain ⟨t,e,v⟩ := (w _).mp hy
  apply v
  rcases twice_graph.split _ t with ⟨i,k⟩|⟨i,j,k,b⟩
  · let a : Index M := ⟨i,(twice_graph.1.val k).1⟩
    have ne : i ≠ ∅ₘ := by
      intro l
      rw [l] at k
      exact e (twice_graph.1.2.2 _ _ _ k twice_graph.2.1)
    have lt : i ∈ₘ y := by
      rw [twice_graph.1.2.2 _ _ _ k (low_edge a)]
      exact low_grows a ne
    have s : P i := by
      by_contra g
      exact d i lt ((w i).mpr ⟨a.property,ne,g⟩)
    obtain ⟨b,c,hb,hc,r,l,f,g,u,hf,hv⟩ := s
    exact ⟨_,_,next_nat hb,hc,r,l,f,g,u,hf,hf.next hb hv k⟩
  · obtain ⟨f,hf⟩ := iter_exists t twice_graph.1
    exact ⟨_,_,zero_nat,(twice_graph.1.val k).1,j,_,f,k,b,hf,hf.2.1⟩

/-! Integer addresses use 2u for u and 2u+1 for -(u+1). -/
def Tick (x y : M) :=
  (∃ i j, edge (dbl M) i x ∧ IsSucc i j ∧ edge (dbl M) j y) ∨
  (x = num 1 ∧ y = ∅ₘ) ∨
  (∃ i j a b, IsSucc i j ∧ edge (dbl M) j a ∧ IsSucc a x ∧ edge (dbl M) i b ∧ IsSucc b y)

theorem tick_total (hx : x ∈ₘ ωₘ) : ∃ y, y ∈ₘ ωₘ ∧ Tick x y := by
  rcases twice_graph.split _ hx with ⟨i,t⟩|⟨i,z,t,b⟩
  · have u := twice_graph.2.2 _ _ t
    exact ⟨_,(twice_graph.1.val u).2,.inl ⟨_,_,t,mem_succ _,u⟩⟩
  · rcases nat_cases _ (twice_graph.1.val t).1 with rfl|⟨j,hj,l⟩
    · rw [succ_eq b,twice_graph.1.2.2 _ _ _ t twice_graph.2.1]
      exact ⟨_,zero_nat,.inr (.inl ⟨rfl,rfl⟩)⟩
    · obtain ⟨v,hv⟩ := twice_graph.1.2.1 _ hj
      exact ⟨_,next_nat (twice_graph.1.val hv).2,.inr (.inr ⟨_,_,_,_,l,t,b,hv,mem_succ _⟩)⟩

theorem tick_onto (hy : y ∈ₘ ωₘ) : ∃ x, x ∈ₘ ωₘ ∧ Tick x y := by
  rcases twice_graph.split _ hy with ⟨i,t⟩|⟨i,z,t,b⟩
  · rcases nat_cases _ (twice_graph.1.val t).1 with rfl|⟨j,hj,l⟩
    · exact ⟨_,num_nat 1,.inr (.inl ⟨rfl,twice_graph.1.2.2 _ _ _ t twice_graph.2.1⟩)⟩
    · obtain ⟨v,hv⟩ := twice_graph.1.2.1 _ hj
      exact ⟨_,(twice_graph.1.val hv).2,.inl ⟨_,_,hv,l,t⟩⟩
  · have u := twice_graph.2.2 _ _ t
    exact ⟨_,next_nat (twice_graph.1.val u).2,.inr (.inr ⟨_,_,_,_,mem_succ _,u,mem_succ _,t,b⟩)⟩

def Light (x : M) := ∃ i, edge (dbl M) i x
def Dark (x : M) := ∃ i v, edge (dbl M) i v ∧ IsSucc v x
theorem not_both (p : Light x) (q : Dark x) : False := by
  obtain ⟨i,h⟩ := p
  obtain ⟨j,v,k,l⟩ := q
  rw [succ_eq l] at h
  exact twice_graph.odd k h

theorem ticks (p : Tick x y) :
    (Light x ∧ Light y ∧ y = succ (succ x)) ∨
    (x = num 1 ∧ y = ∅ₘ) ∨ (Dark x ∧ Dark y ∧ x = succ (succ y)) := by
  rcases p with ⟨i,j,h,k,l⟩|b|⟨i,j,v,w,h,k,l,r,t⟩
  · refine .inl ⟨⟨_,h⟩,⟨_,l⟩,?_⟩
    rw [succ_eq k] at l
    exact twice_graph.1.2.2 _ _ _ l (twice_graph.2.2 _ _ h)
  · exact .inr (.inl b)
  · refine .inr (.inr ⟨⟨_,_,k,l⟩,⟨_,_,r,t⟩,?_⟩)
    rw [succ_eq h] at k
    rw [succ_eq t,succ_eq l,twice_graph.1.2.2 _ _ _ k (twice_graph.2.2 _ _ r)]

theorem tick_unique (p : Tick x y) (q : Tick x z) : y = z := by
  have dark : Dark (num 1 : M) := ⟨_,_,twice_graph.2.1,mem_succ _⟩
  rcases ticks p with ⟨a,_,e⟩|⟨a,e⟩|⟨a,_,e⟩ <;>
    rcases ticks q with ⟨b,_,f⟩|⟨b,f⟩|⟨b,_,f⟩
  · exact e.trans f.symm
  · exact (not_both a (b.symm ▸ dark)).elim
  · exact (not_both a b).elim
  · exact (not_both b (a.symm ▸ dark)).elim
  · exact e.trans f.symm
  · exact (succ_ne_zero _ (succ_inj (f.symm.trans a))).elim
  · exact (not_both b a).elim
  · exact (succ_ne_zero _ (succ_inj (e.symm.trans b))).elim
  · exact succ_inj (succ_inj (e.symm.trans f))

theorem tick_inj (p : Tick x z) (q : Tick y z) : x = y := by
  have light : Light (∅ₘ : M) := ⟨_,twice_graph.2.1⟩
  rcases ticks p with ⟨_,a,e⟩|⟨a,e⟩|⟨_,a,e⟩ <;>
    rcases ticks q with ⟨_,b,f⟩|⟨b,f⟩|⟨_,b,f⟩
  · exact succ_inj (succ_inj (e.symm.trans f))
  · exact (succ_ne_zero _ (e.symm.trans f)).elim
  · exact (not_both a b).elim
  · exact (succ_ne_zero _ (f.symm.trans e)).elim
  · exact a.trans b.symm
  · exact (not_both (e.symm ▸ light) b).elim
  · exact (not_both b a).elim
  · exact (not_both (f.symm ▸ light) a).elim
  · exact e.trans f.symm

/-- A physical column in a packed tape. -/
def Physical (f i k n x : M) := ∃ a b, Cell k n a ∧ IsOP i a b ∧ edge f b x

variable {I f r : M}
theorem physical_total (hf : Bijection f (prod I ωₘ) ωₘ) (hi : i ∈ₘ I)
    (hk : k ∈ₘ ωₘ) (hn : n ∈ₘ ωₘ) : ∃ x, x ∈ₘ ωₘ ∧ Physical f i k n x := by
  obtain ⟨a,ha,p⟩ := cell_total hk hn
  obtain ⟨x,t⟩ := hf.1.2.1 _ (op_mem.mpr ⟨hi,ha⟩)
  exact ⟨_,(hf.1.val t).2,_,_,p,op_spec.mpr rfl,t⟩

theorem physical_onto (hf : Bijection f (prod I ωₘ) ωₘ) (hx : x ∈ₘ ωₘ) :
    ∃ i k n, i ∈ₘ I ∧ k ∈ₘ ωₘ ∧ n ∈ₘ ωₘ ∧ Physical f i k n x := by
  obtain ⟨p,t⟩ := hf.2.2 _ hx
  obtain ⟨i,a,hi,ha,rfl⟩ := prod_elim (hf.1.val t).1
  obtain ⟨k,n,hk,hn,v⟩ := cell_onto ha
  exact ⟨_,_,_,hi,hk,hn,_,_,v,op_spec.mpr rfl,t⟩

theorem physical_unique (hf : Bijection f (prod I ωₘ) ωₘ)
    (p : Physical f i k n x) (q : Physical f i k n y) : x = y := by
  obtain ⟨a,b,c,d,e⟩ := p
  obtain ⟨u,v,w,l,t⟩ := q
  obtain rfl := cell_unique c w
  obtain rfl := (op_spec.mp d).trans (op_spec.mp l).symm
  exact hf.1.2.2 _ _ _ e t

theorem physical_inj (hf : Bijection f (prod I ωₘ) ωₘ)
    (p : Physical f i k n x) (q : Physical f j a m x) : i = j ∧ k = a ∧ n = m := by
  obtain ⟨u,v,c,d,e⟩ := p
  obtain ⟨w,t,b,l,h⟩ := q
  obtain rfl := hf.2.1 _ _ _ e h
  obtain ⟨rfl,rfl⟩ := op_inj ((op_spec.mp d).symm.trans (op_spec.mp l))
  exact ⟨rfl,cell_inj c b⟩
end
end InvariantsUniversality.Internal884.Column

/-! ## Action -/

namespace InvariantsUniversality.Internal884.Column
open ZF
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
noncomputable section

variable {I f r g p R x y i k n j m a b z w : M}

/-- Position map (i,k,h) ↦ (i,k+1,sh), conjugated by f. -/
def Shift (f g x y : M) :=
  ∃ i k n j m, Physical f i k n x ∧ Physical f i j m y ∧ Tick k j ∧ edge g n m

theorem shift_exists (hf : Bijection f (prod I ωₘ) ωₘ) (hg : Bijection g ωₘ ωₘ) :
    ∃ r, Bijection r ωₘ ωₘ ∧ ∀ x y, edge r x y ↔ x ∈ₘ ωₘ ∧ Shift f g x y := by
  have t (x : M) (hx : x ∈ₘ ωₘ) : ∃ y, y ∈ₘ ωₘ ∧ Shift f g x y := by
    obtain ⟨i,k,n,hi,hk,hn,a⟩ := physical_onto hf hx
    obtain ⟨j,hj,p⟩ := tick_total hk
    obtain ⟨m,q⟩ := hg.1.2.1 _ hn
    obtain ⟨y,hy,b⟩ := physical_total hf hi hj (hg.1.val q).2
    exact ⟨_,hy,_,_,_,_,_,a,b,p,q⟩
  have u (x : M) (_ : x ∈ₘ ωₘ) (y z : M) (l : Shift f g x y) (v : Shift f g x z) : y = z := by
    obtain ⟨_,_,_,_,_,a,b,p,q⟩ := l
    obtain ⟨_,_,_,_,_,c,d,h,e⟩ := v
    obtain ⟨rfl,rfl,rfl⟩ := physical_inj hf a c
    obtain rfl := tick_unique p h
    obtain rfl := hg.1.2.2 _ _ _ q e
    exact physical_unique hf b d
  obtain ⟨r,s,e⟩ := graph_of (Shift f g) (by iu884_formula) t u
  refine ⟨r,⟨s,?_,?_⟩,e⟩
  · intro x y z hx hy
    obtain ⟨_,_,_,_,_,a,b,p,q⟩ := ((e _ _).mp hx).2
    obtain ⟨_,_,_,_,_,c,d,h,l⟩ := ((e _ _).mp hy).2
    obtain ⟨rfl,rfl,rfl⟩ := physical_inj hf b d
    obtain rfl := tick_inj p h
    obtain rfl := hg.2.1 _ _ _ q l
    exact physical_unique hf a c
  · intro y hy
    obtain ⟨i,j,m,hi,hj,hm,b⟩ := physical_onto hf hy
    obtain ⟨k,hk,p⟩ := tick_onto hj
    obtain ⟨n,q⟩ := hg.2.2 _ hm
    obtain ⟨x,hx,a⟩ := physical_total hf hi hk (hg.1.val q).1
    exact ⟨_,(e _ _).mpr ⟨hx,_,_,_,_,_,a,b,p,q⟩⟩

def Signed (f r : M) (s : Letter) :=
  Bijection r ωₘ ωₘ ∧ ∃ g, Represents g (move s) ∧
    ∀ x y, edge r x y ↔ x ∈ₘ ωₘ ∧ Shift f g x y

theorem signed_exists (hf : Bijection f (prod I ωₘ) ωₘ) (s : Letter) :
    ∃ r, Signed f r s := by
  obtain ⟨g,hg⟩ := move_rep (M:=M) s
  obtain ⟨r,t,u⟩ := shift_exists hf (move_bij hg)
  exact ⟨_,t,g,hg,u⟩

theorem signed_at {s : Letter} (hf : Bijection f (prod I ωₘ) ωₘ) (hr : Signed f r s)
    (p : Physical f i k n x) (q : Physical f i j m y) (v : Tick k j)
    (hn : n ∈ₘ ωₘ) (t : m = (move s ⟨n,hn⟩).val) : edge r x y := by
  obtain ⟨_,g,hg,e⟩ := hr
  have hx : x ∈ₘ ωₘ := by
    obtain ⟨_,_,_,_,l⟩ := p
    exact (hf.1.val l).2
  exact (e _ _).mpr ⟨hx,_,_,_,_,_,p,q,v,(hg.atEdge ⟨n,hn⟩ _).mpr t⟩

theorem list_graph (P : M → Prop) (n : ℕ) (g : Fin n → M)
    (u : ∀ i, P (g i)) : ∃ p, Graph p (num n) P ∧ ∀ i, edge p (num i.val) (g i) := by
  induction n with
  | zero =>
    refine ⟨∅ₘ,⟨fun x h => (zero _ h).elim,fun x h => (zero _ h).elim,
      fun _ _ _ h => (zero _ (edge_iff.mp h)).elim⟩,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨p,h,k⟩ := ih (fun i => g i.castSucc) (fun i => u i.castSucc)
    let y := g (Fin.last n)
    let q := insertM (op (num n) y) p
    have e (x z : M) : edge q x z ↔ edge p x z ∨ x = num n ∧ z = y := by
      rw [edge_iff,add_spec,edge_iff]
      exact or_congr Iff.rfl ⟨op_inj,by rintro ⟨rfl,rfl⟩; rfl⟩
    have ne (z : M) (t : edge p (num n) z) : False :=
      mem_irrefl _ (Graph.typed (B:=P) h t).1
    refine ⟨q,⟨?_,?_,?_⟩,?_⟩
    · intro t ht
      rcases (add_spec _ _ _).mp ht with b|rfl
      · obtain ⟨x,z,hx,hz,l⟩ := h.1 _ b
        exact ⟨_,_,(mem_succ _ _).mpr (.inl hx),hz,l⟩
      · exact ⟨_,_,successor_mem _,u (Fin.last n),op_spec.mpr rfl⟩
    · intro x hx
      rcases (mem_succ _ _).mp hx with t|rfl
      · obtain ⟨v,l⟩ := h.2.1 _ t
        exact ⟨_,(e _ _).mpr (.inl l)⟩
      exact ⟨_,(e _ _).mpr (.inr ⟨rfl,rfl⟩)⟩
    · intro x a b l t
      rcases (e _ _).mp l with v|⟨rfl,rfl⟩ <;> rcases (e _ _).mp t with w|⟨d,rfl⟩
      · exact h.2.2 _ _ _ v w
      · exact (ne _ (d ▸ v)).elim
      · exact (ne _ w).elim
      · rfl
    · intro i
      apply (e _ _).mpr
      by_cases l : i.val < n
      · exact .inl (k ⟨i.val,l⟩)
      · have t : i = Fin.last n := Fin.ext (by simp; omega)
        rw [t]
        exact .inr ⟨rfl,rfl⟩

theorem num_cases (n : ℕ) (h : x ∈ₘ num n) : ∃ i : Fin n, x = num i.val := by
  induction n with
  | zero => exact (zero x h).elim
  | succ n ih =>
    rcases (mem_succ _ _).mp h with t|t
    · obtain ⟨i,v⟩ := ih t
      exact ⟨i.castSucc,v⟩
    exact ⟨Fin.last n,t⟩

def Columns (f p R : M) := Moves p R ∧
  ∀ s : Letter, ∃ r, edge p (num s.val) r ∧ Signed f r s

theorem columns_exist (hf : Bijection f (prod I ωₘ) ωₘ) : ∃ p R, Columns f p R := by
  let g := fun s => (signed_exists hf s).choose
  have v (s : Letter) : Signed f (g s) s := (signed_exists hf s).choose_spec
  obtain ⟨p,hp,t⟩ := list_graph (fun r => Bijection r ωₘ ωₘ) 64 g (fun i => (v i).1)
  let P := fun z w => ∃ j r, j ∈ₘ num 64 ∧ edge p j r ∧ Pull r z w
  obtain ⟨R,d⟩ := separation (prod (power ωₘ) (power ωₘ))
    (fun a => ∃ z w, IsOP z w a ∧ P z w) (by iu884_formula)
  refine ⟨p,R,⟨hp,?_⟩,fun s => ⟨_,t s,v s⟩⟩
  intro z w
  rw [edge_iff,d,op_mem,power_spec,power_spec]
  constructor
  · rintro ⟨⟨a,b⟩,x,y,c,u⟩
    obtain ⟨rfl,rfl⟩ := op_inj (op_spec.mp c)
    exact ⟨a,b,u⟩
  · rintro ⟨a,b,u⟩
    exact ⟨⟨a,b⟩,_,_,op_spec.mpr rfl,u⟩

theorem columns_each (h : Columns f p R) (e : edge R z w) :
    ∃ s r, Signed f r s ∧ Pull r z w := by
  obtain ⟨_,_,j,r,hj,u,v⟩ := (h.1.2 _ _).mp e
  obtain ⟨s,rfl⟩ := num_cases _ hj
  obtain ⟨t,ht,l⟩ := h.2 s
  obtain rfl := h.1.1.2.2 _ _ _ u ht
  exact ⟨_,_,l,v⟩
end
end InvariantsUniversality.Internal884.Column

/-! ## Supports -/

namespace InvariantsUniversality.Internal884.Column
open ZF
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
noncomputable section

variable {I f r u A B C n m x y p R : M} {s t : Letter}

def Level (f x n : M) := ∃ i k, Physical f i k n x
def Peak (f A n : M) := n ∈ₘ ωₘ ∧ (∃ x, x ∈ₘ A ∧ Level f x n) ∧
  ∀ y m, y ∈ₘ A → Level f y m → Sub m n

theorem level_unique (hf : Bijection f (prod I ωₘ) ωₘ)
    (h : Level f x n) (k : Level f x m) : n = m := by
  obtain ⟨_,_,a⟩ := h
  obtain ⟨_,_,b⟩ := k
  exact (physical_inj hf a b).2.2

theorem peak_unique (h : Peak f A n) (k : Peak f A m) : n = m := by
  obtain ⟨_,a,b⟩ := h.2.1
  obtain ⟨_,c,d⟩ := k.2.1
  exact sub_antisymm (k.2.2 _ _ a b) (h.2.2 _ _ c d)

theorem peak_exists (hf : Bijection f (prod I ωₘ) ωₘ) (ha : Tape A)
    (l : KFin A) (ne : A ≠ ∅ₘ) : ∃ n, Peak f A n := by
  suffices h : A = ∅ₘ ∨ ∃ n, Peak f A n from h.resolve_left ne
  refine kfin_ind l (fun a => a = ∅ₘ ∨ ∃ n, Peak f a n)
    (by iu884_formula) (.inl rfl) ?_
  intro a x b _ hx add ih
  obtain ⟨i,k,n,_,_,hn,p⟩ := physical_onto hf (ha x hx)
  have v : Level f x n := ⟨_,_,p⟩
  have grow (w : ∀ y m, y ∈ₘ a → Level f y m → Sub m n) : Peak f b n := by
    refine ⟨hn,⟨x,(add _).mpr (.inr rfl),v⟩,?_⟩
    intro y m hy hm
    rcases (add _).mp hy with t|rfl
    · exact w _ _ t hm
    · rw [level_unique hf hm v]
      exact sub_self _
  right
  rcases ih with rfl|⟨m,t,⟨z,hz,q⟩,w⟩
  · exact ⟨_,grow fun _ _ u => (zero _ u).elim⟩
  by_cases e : n ∈ₘ m
  · refine ⟨_,t,⟨z,(add _).mpr (.inl hz),q⟩,?_⟩
    intro y j hy h
    rcases (add _).mp hy with l|rfl
    · exact w _ _ l h
    · rw [level_unique hf h v]
      exact nat_trans _ t _ e
  · exact ⟨_,grow fun y j hy h => sub_trans (w _ _ hy h) ((nat_le t hn).mpr e)⟩

theorem finite_kfin (h : FiniteM A) : KFin A := by
  obtain ⟨n,g,hn,v⟩ := h
  refine (k_nat n hn).image v.1 ?_
  intro x
  constructor
  · intro hx
    obtain ⟨y,t⟩ := v.2.2 x hx
    exact ⟨_,(v.1.val t).1,t⟩
  · rintro ⟨_,_,t⟩
    exact (v.1.val t).2

theorem level_step (hf : Bijection f (prod I ωₘ) ωₘ) (hr : Signed f r s)
    (e : edge r x y) (v : Level f x n) (hn : n ∈ₘ ωₘ) :
    Level f y (move s ⟨n,hn⟩).val := by
  obtain ⟨_,g,hg,w⟩ := hr
  obtain ⟨i,k,a,j,b,p,q,_,l⟩ := ((w _ _).mp e).2
  obtain rfl := level_unique hf v ⟨_,_,p⟩
  rw [← (hg.atEdge ⟨_,hn⟩ _).mp l]
  exact ⟨_,_,q⟩

theorem level_back (hf : Bijection f (prod I ωₘ) ωₘ) (hr : Signed f r s)
    (e : edge r x y) (v : Level f y n) (hn : n ∈ₘ ωₘ) :
    Level f x (move (rev s) ⟨n,hn⟩).val := by
  obtain ⟨_,g,hg,w⟩ := hr
  obtain ⟨i,k,a,j,b,p,q,_,l⟩ := ((w _ _).mp e).2
  obtain rfl := level_unique hf v ⟨_,_,q⟩
  let z : Index M := ⟨a,(hg.1.val l).1⟩
  have t : (⟨_,hn⟩ : Index M) = move s z := Subtype.ext ((hg.atEdge z _).mp l)
  rw [t,undo]
  exact ⟨_,_,p⟩

/-- Internal orientation of the graph on nonempty Walsh supports.
Use the largest tree address over *all* rows and integer coordinates.
The support can have a nonstandard number of points. -/
def NonIncreasing (f A B : M) :=
  ∃ n m, Peak f A n ∧ Peak f B m ∧ Sub m n

theorem peak_down (hf : Bijection f (prod I ωₘ) ωₘ) (hr : Signed f r s)
    (ha : Tape A) (e : Image r A B) (v : Peak f A n) (d : NonIncreasing f A B) :
    ¬n ∈ₘ (move s ⟨n,v.1⟩).val := by
  obtain ⟨j,k,w,l,h⟩ := d
  obtain rfl := peak_unique v w
  obtain ⟨x,hx,t⟩ := v.2.1
  obtain ⟨y,q⟩ := hr.1.1.2.1 _ (ha _ hx)
  have hy := (e y).mpr ⟨_,hx,q⟩
  exact fun b => mem_irrefl _ (h _ (l.2.2 _ _ hy (level_step hf hr q t v.1) _ b))

theorem peak_back (hf : Bijection f (prod I ωₘ) ωₘ) (hr : Signed f r s)
    (e : Image r A B) (v : Peak f B n) (d : NonIncreasing f B A) :
    ¬n ∈ₘ (move (rev s) ⟨n,v.1⟩).val := by
  obtain ⟨j,k,w,l,h⟩ := d
  obtain rfl := peak_unique v w
  obtain ⟨y,hy,t⟩ := v.2.1
  obtain ⟨x,hx,q⟩ := (e y).mp hy
  exact fun b => mem_irrefl _ (h _ (l.2.2 _ _ hx (level_back hf hr q t v.1) _ b))

theorem outgoing (hf : Bijection f (prod I ωₘ) ωₘ)
    (hr : Signed f r s) (hu : Signed f u t) (ha : Tape A)
    (e : Image r A B) (q : Image u A C)
    (l : NonIncreasing f A B) (k : NonIncreasing f A C) : s = t := by
  obtain ⟨i,j,x,y,v⟩ := l
  exact unique_descent (moves s ⟨i,x.1⟩) (moves t _) (peak_down hf hr ha e x (by
    exact ⟨_,_,x,y,v⟩)) (peak_down hf hu ha q x k)

theorem incoming (hf : Bijection f (prod I ωₘ) ωₘ)
    (hr : Signed f r s) (hu : Signed f u t)
    (e : Image r B A) (q : Image u C A)
    (l : NonIncreasing f A B) (k : NonIncreasing f A C) : s = t := by
  obtain ⟨i,j,x,y,v⟩ := l
  have eq := unique_descent (moves (rev s) ⟨i,x.1⟩) (moves (rev t) _) (peak_back hf hr e x ⟨_,_,x,y,v⟩)
    (peak_back hf hu q x k)
  simpa only [reverse_twice] using congrArg rev eq

theorem orient (hf : Bijection f (prod I ωₘ) ωₘ) (hr : Signed f r s)
    (ha : Tape A) (l : FiniteM A) (ne : A ≠ ∅ₘ) (e : Image r A B) :
    NonIncreasing f A B ∨ NonIncreasing f B A := by
  obtain ⟨n,p⟩ := peak_exists hf ha (finite_kfin l) ne
  have hb : Tape B := by
    intro y hy
    obtain ⟨_,_,t⟩ := (e y).mp hy
    exact (hr.1.1.val t).2
  have nb : B ≠ ∅ₘ := by
    obtain ⟨x,hx,_⟩ := p.2.1
    obtain ⟨y,t⟩ := hr.1.1.2.1 _ (ha x hx)
    exact fun d => zero _ (d ▸ (e y).mpr ⟨x,hx,t⟩)
  obtain ⟨m,q⟩ := peak_exists hf hb (finite_kfin (FiniteM.image hr.1.inj ha e l)) nb
  by_cases t : n ∈ₘ m
  · exact .inr ⟨_,_,q,p,nat_trans _ q.1 _ t⟩
  · exact .inl ⟨_,_,p,q,(nat_le q.1 p.1).mpr t⟩
end
end InvariantsUniversality.Internal884.Column

/-! ## Match -/

/-!
An internal finite matching, used for the mixed terms of the squared sum.
No well-ordering of the power of omega or external finiteness is used.
-/
namespace InvariantsUniversality.Internal884.Column
open ZF
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
noncomputable section

variable {A U D V g h x y a b C T : M}

theorem k_subset (k : KFin A) (l : Sub U A) : KFin U := by
  have p : ∀ B, Restricts A U B → KFin B := by
    refine kfin_ind k (fun t => ∀ B, Restricts t U B → KFin B)
      (by iu884_formula) ?_ ?_
    · intro B w
      rw [no_empty (fun _ b => ((w _).mp b).1 : Sub B ∅ₘ)]
      exact k_empty
    intro t x u _ _ add ih B w
    have f := ih _ (mem_cap t U)
    by_cases q : x ∈ₘ U
    · apply f.add
      intro z
      rw [w,add,mem_cap]
      constructor
      · rintro ⟨v|rfl,r⟩
        · exact .inl ⟨v,r⟩
        · exact .inr rfl
      · rintro (⟨v,r⟩|rfl)
        · exact ⟨.inl v,r⟩
        · exact ⟨.inr rfl,q⟩
    · apply ih
      intro z
      rw [w,add]
      exact ⟨fun v => ⟨v.1.resolve_right (fun t => q (t ▸ v.2)),v.2⟩,
        fun v => ⟨.inl v.1,v.2⟩⟩
  exact p U (fun i => ⟨fun q => ⟨l _ q,q⟩,And.right⟩)

def Same (x y : M) := ∃ b u v, IsOP b u x ∧ IsOP b v y
omit [ZF M] in
theorem same_flip (p : Same x y) : Same y x := by
  obtain ⟨_,_,_,l,k⟩ := p
  exact ⟨_,_,_,k,l⟩

theorem same_trans (p : Same x y) (q : Same y a) : Same x a := by
  obtain ⟨_,_,_,l,k⟩ := p
  obtain ⟨_,_,_,t,u⟩ := q
  obtain ⟨rfl,_⟩ := op_inj ((op_spec.mp k).symm.trans (op_spec.mp t))
  exact ⟨_,_,_,l,u⟩

def Paired (g x : M) := ∃ y, edge g x y
def Matching (A C g : M) := Functional g ∧
  ∀ x y, edge g x y → edge g y x ∧ x ∈ₘ A ∧ y ∈ₘ A ∧ Same x y ∧ Diff C x y
def Saturates (A C g D : M) :=
  ∀ x y, x ∈ₘ D → y ∈ₘ A → Same x y → Diff C x y → Paired g x ∨ Paired g y

theorem enlarge (t : Matching A C g) (u : x ∈ₘ A) (v : y ∈ₘ A) (s : Same x y)
    (l : Diff C x y) (b : ¬Paired g x) (d : ¬Paired g y) :
    ∃ h, Matching A C h ∧ Paired h x ∧ ∀ z, Paired g z → Paired h z := by
  let h := insertM (op x y) (insertM (op y x) g)
  have e (i j : M) : edge h i j ↔ (edge g i j ∨ i = y ∧ j = x) ∨ i = x ∧ j = y := by
    rw [edge_iff,add_spec,add_spec,edge_iff]
    exact or_congr (or_congr Iff.rfl ⟨op_inj,by rintro ⟨rfl,rfl⟩;rfl⟩)
      ⟨op_inj,by rintro ⟨rfl,rfl⟩;rfl⟩
  refine ⟨h,⟨?_,?_⟩,⟨y,(e _ _).mpr (.inr ⟨rfl,rfl⟩)⟩,?_⟩
  · intro i j k r w
    rcases (e _ _).mp r with (q|⟨rfl,rfl⟩)|⟨rfl,rfl⟩ <;>
      rcases (e _ _).mp w with (p|⟨a,c⟩)|⟨a,c⟩
    · exact t.1 _ _ _ q p
    · exact (d ⟨_,a ▸ q⟩).elim
    · exact (b ⟨_,a ▸ q⟩).elim
    · exact (d ⟨_,p⟩).elim
    · exact c.symm
    · exact (l (by rw [a])).elim
    · exact (b ⟨_,p⟩).elim
    · exact (l (by rw [a])).elim
    · exact c.symm
  · intro i j r
    rcases (e _ _).mp r with (q|⟨rfl,rfl⟩)|⟨rfl,rfl⟩
    · exact ⟨(e _ _).mpr (.inl (.inl (t.2 _ _ q).1)),(t.2 _ _ q).2⟩
    · exact ⟨(e _ _).mpr (.inr ⟨rfl,rfl⟩),v,u,same_flip s,fun a => l a.symm⟩
    · exact ⟨(e _ _).mpr (.inl (.inr ⟨rfl,rfl⟩)),u,v,s,l⟩
  · rintro z ⟨a,p⟩
    exact ⟨a,(e _ _).mpr (.inl (.inl p))⟩

theorem saturate (l : KFin A) (C : M) : ∃ g, Matching A C g ∧ Saturates A C g A := by
  refine kfin_ind l (fun a => ∃ g, Matching A C g ∧ Saturates A C g a)
    (by iu884_formula) ?_ ?_
  · have ne (a b : M) (h : edge ∅ₘ a b) : False := zero _ (edge_iff.mp h)
    exact ⟨∅ₘ,⟨fun _ _ _ h => (ne _ _ h).elim,fun _ _ h => (ne _ _ h).elim⟩,
      fun _ _ h => (zero _ h).elim⟩
  rintro a x b _ hx add ⟨g,t,q⟩
  by_cases p : ∃ y, y ∈ₘ A ∧ Same x y ∧ Diff C x y ∧ ¬(Paired g x ∨ Paired g y)
  · obtain ⟨y,v,s,r,k⟩ := p
    obtain ⟨h,m,o,f⟩ := enlarge t hx v s r (fun z => k (.inl z)) (fun z => k (.inr z))
    refine ⟨h,m,?_⟩
    intro i j hi hj e d
    rcases (add _).mp hi with u|rfl
    · exact (q i j u hj e d).imp (f _) (f _)
    · exact .inl o
  · refine ⟨g,t,?_⟩
    intro i j hi hj e d
    rcases (add _).mp hi with u|rfl
    · exact q i j u hj e d
    · exact Classical.byContradiction fun z => p ⟨j,hj,e,d,z⟩

def Exchange (g x y u v : M) :=
  (x = u ∧ edge g y v) ∨ (¬Paired g y ∧ y = v ∧ edge g x u)

omit [ZF M] in
theorem back_exchange {u v : M} (t : Matching A C g) (h : Exchange g x y u v) :
    Exchange g u v x y := by
  rcases h with ⟨rfl,p⟩|⟨a,rfl,p⟩
  · exact .inl ⟨rfl,(t.2 _ _ p).1⟩
  · exact .inr ⟨a,rfl,(t.2 _ _ p).1⟩

omit [ZF M] in
theorem exchange_unique {u v : M} (t : Matching A C g)
    (r : Exchange g x y u v) (s : Exchange g x y a b) : u = a ∧ v = b := by
  rcases r with ⟨rfl,p⟩|⟨l,rfl,p⟩ <;> rcases s with ⟨rfl,q⟩|⟨k,rfl,q⟩
  · exact ⟨rfl,t.1 _ _ _ p q⟩
  · exact (k ⟨_,p⟩).elim
  · exact (l ⟨_,q⟩).elim
  · exact ⟨t.1 _ _ _ p q,rfl⟩

theorem match_exists (t : Matching A C g) (w : Saturates A C g A)
    (k : x ∈ₘ A) (l : y ∈ₘ A) (e : Same x y) (d : Diff C x y) :
    ∃ u v, u ∈ₘ A ∧ v ∈ₘ A ∧ Same u v ∧ ¬Diff C u v ∧ Exchange g x y u v := by
  by_cases r : Paired g y
  · obtain ⟨v,p⟩ := r
    obtain ⟨_,_,hv,b,q⟩ := t.2 _ _ p
    refine ⟨_,_,k,hv,same_trans e b,?_,.inl ⟨rfl,p⟩⟩
    unfold Diff at *
    tauto
  · obtain ⟨u,p⟩ := (w _ _ k l e d).resolve_right r
    obtain ⟨_,_,hu,b,q⟩ := t.2 _ _ p
    refine ⟨_,_,hu,l,same_trans (same_flip b) e,?_,.inr ⟨r,rfl,p⟩⟩
    unfold Diff at *
    tauto

def Squares (A C : M) (mixed : Prop) (S : M) :=
  ∀ p, p ∈ₘ S ↔ ∃ x y, IsOP x y p ∧ x ∈ₘ A ∧ y ∈ₘ A ∧ Same x y ∧ (Diff C x y ↔ mixed)

def ComparePair (g p q : M) := ∃ x y u v, IsOP x y p ∧ IsOP u v q ∧ Exchange g x y u v

theorem cp_unique (t : Matching A C g) (e : ComparePair g x a) (w : ComparePair g x b) :
    a = b := by
  obtain ⟨_,_,_,_,k,l,r⟩ := e
  obtain ⟨_,_,_,_,j,m,s⟩ := w
  obtain ⟨rfl,rfl⟩ := op_inj ((op_spec.mp k).symm.trans (op_spec.mp j))
  obtain ⟨rfl,rfl⟩ := exchange_unique t r s
  exact (op_spec.mp l).trans (op_spec.mp m).symm

omit [ZF M] in
theorem cp_reverse (t : Matching A C g) (e : ComparePair g x a) : ComparePair g a x := by
  obtain ⟨_,_,_,_,k,l,r⟩ := e
  exact ⟨_,_,_,_,l,k,back_exchange t r⟩

/-- Summed over all targets, twice the mixed product is at most
the sum of the two squares. The witness injection is a set in M. -/
theorem mixed_le_pure (l : KFin A) (q : Squares A C True D) (s : Squares A C False U) :
    Embeds D U := by
  obtain ⟨g,t,w⟩ := saturate l C
  have total (p : M) (hp : p ∈ₘ D) : ∃ z, z ∈ₘ U ∧ ComparePair g p z := by
    obtain ⟨x,y,k,hx,hy,c,d⟩ := (q _).mp hp
    obtain ⟨u,v,a,b,e,j,r⟩ := match_exists t w hx hy c (d.mpr trivial)
    exact ⟨op u v,(s _).mpr ⟨_,_,op_spec.mpr rfl,a,b,e,iff_false_intro j⟩,
      _,_,_,_,k,op_spec.mpr rfl,r⟩
  obtain ⟨f,hf,k⟩ := graph_of (ComparePair g) (by iu884_formula) total
    (fun _ _ _ _ => cp_unique t)
  exact ⟨_,hf,fun _ _ _ u v => cp_unique t (cp_reverse t ((k _ _).mp u).2)
    (cp_reverse t ((k _ _).mp v).2)⟩

theorem squares_set (A C : M) (b : Prop) : ∃ S, Squares A C b S := by
  let Q := fun p => ∃ x y, IsOP x y p ∧ x ∈ₘ A ∧ y ∈ₘ A ∧ Same x y ∧ (Diff C x y ↔ b)
  have d : FO (fun e : Unit → M => Q (e ())) := by
    by_cases h : b
    · simp only [Q,iff_true_intro h,iff_true]
      iu884_formula
    · simp only [Q,iff_false_intro h,iff_false]
      iu884_formula
  obtain ⟨S,t⟩ := separation (prod A A) Q d
  refine ⟨S,fun p => (t _).trans (and_iff_right_of_imp ?_)⟩
  rintro ⟨_,_,m,k,l,_,_⟩
  rw [op_spec.mp m]
  exact op_mem.mpr ⟨k,l⟩
end
end InvariantsUniversality.Internal884.Column

/-! ## Tokens -/

namespace InvariantsUniversality.Internal884.Column
open ZF
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
noncomputable section

variable {I f p R S c T D C L B A H i j k l n a b x y z : M}

def Family (S : M) := KFin S ∧ ∀ A, A ∈ₘ S → Tape A ∧ FiniteM A ∧ A ≠ ∅ₘ
def Weight (c A i : M) := ∃ v, edge c A v ∧ i ∈ₘ v
def Travel (p A j B : M) := j ∈ₘ num 64 ∧ ∃ r, edge p j r ∧ Image r A B
def Packet (x B A j i : M) := ∃ u v, IsOP j i u ∧ IsOP A u v ∧ IsOP B v x
def UnitAt (S c p x B A j i : M) :=
  Packet x B A j i ∧ A ∈ₘ S ∧ Weight c A i ∧ Travel p A j B
def Tokens (S c p T : M) := ∀ x, x ∈ₘ T ↔ ∃ B A j i, UnitAt S c p x B A j i
def Color (f T C : M) := ∀ x B A j i, x ∈ₘ T → Packet x B A j i →
  (x ∈ₘ C ↔ NonIncreasing f A B)

theorem packet_iff : Packet x B A j i ↔ x = op B (op A (op j i)) := by
  constructor
  · rintro ⟨u,v,m,h,q⟩
    rw [op_spec.mp q,op_spec.mp h,op_spec.mp m]
  · rintro rfl
    exact ⟨_,_,op_spec.mpr rfl,op_spec.mpr rfl,op_spec.mpr rfl⟩

theorem packet_inj {A' B' i' j' : M} (d : Packet x B A j i) (e : Packet x B' A' j' i') :
    B = B' ∧ A = A' ∧ j = j' ∧ i = i' := by
  obtain ⟨u,v⟩ := op_inj ((packet_iff.mp d).symm.trans (packet_iff.mp e))
  obtain ⟨w,l⟩ := op_inj v
  exact ⟨u,w,op_inj l⟩

theorem packet_same {A' B' i' j' : M} (d : Packet x B A j i)
    (e : Packet y B' A' j' i') (v : Same x y) : B = B' := by
  obtain ⟨_,_,_,h,k⟩ := v
  exact (op_inj ((packet_iff.mp d).symm.trans (op_spec.mp h))).1.trans
    (op_inj ((op_spec.mp k).symm.trans (packet_iff.mp e))).1

theorem travel_perm (h : Columns f p R) (v : Travel p A j B) :
    ∃ s : Letter, ∃ r, j = num s.val ∧ edge p j r ∧ Signed f r s ∧ Image r A B := by
  obtain ⟨u,r,l,t⟩ := v
  obtain ⟨s,rfl⟩ := num_cases _ u
  obtain ⟨l',m,q⟩ := h.2 s
  obtain rfl := h.1.1.2.2 _ _ _ l m
  exact ⟨_,_,rfl,l,q,t⟩

theorem travel_unique (h : Columns f p R) (u : Travel p A j B) (v : Travel p A j H) : B = H := by
  obtain ⟨_,r,l,t⟩ := u
  obtain ⟨_,r',l',t'⟩ := v
  obtain rfl := h.1.1.2.2 _ _ _ l l'
  exact ZF.ext fun i => (t i).trans (t' i).symm

theorem travel_inj (h : Columns f p R) (a : Tape A) (b : Tape H)
    (u : Travel p A j B) (v : Travel p H j B) : A = H := by
  obtain ⟨_,_,_,e,t,l⟩ := travel_perm h u
  obtain ⟨_,_,e',l'⟩ := v
  obtain rfl := h.1.1.2.2 _ _ _ e e'
  exact t.1.inj.image_injective a b l l'

theorem travel_cover (hf : Bijection f (prod I ωₘ) ωₘ) (h : Columns f p R)
    (s : Family S) (a : A ∈ₘ S) (t : Travel p A j B) (e : ¬NonIncreasing f A B) :
    NonIncreasing f B A := by
  obtain ⟨_,_,_,_,g,w⟩ := travel_perm h t
  obtain ⟨l,v,n⟩ := s.2 _ a
  exact (orient hf g l v n w).resolve_left e

theorem down_unique (hf : Bijection f (prod I ωₘ) ωₘ) (h : Columns f p R) (a : Tape A)
    (u : Travel p A j B) (v : Travel p A k H)
    (l : NonIncreasing f A B) (w : NonIncreasing f A H) : j = k := by
  obtain ⟨s,_,rfl,_,g,t⟩ := travel_perm h u
  obtain ⟨s',_,rfl,_,g',t'⟩ := travel_perm h v
  rw [outgoing hf g g' a t t' l w]

theorem up_unique (hf : Bijection f (prod I ωₘ) ωₘ) (h : Columns f p R)
    (u : Travel p A j B) (v : Travel p H k B)
    (l : NonIncreasing f B A) (w : NonIncreasing f B H) : j = k := by
  obtain ⟨s,_,rfl,_,g,t⟩ := travel_perm h u
  obtain ⟨s',_,rfl,_,g',t'⟩ := travel_perm h v
  rw [incoming hf g g' t t' l w]

theorem colors (f T : M) : ∃ C, Color f T C := by
  obtain ⟨C,w⟩ := separation T
    (fun x => ∃ B A j i, Packet x B A j i ∧ NonIncreasing f A B) (by iu884_formula)
  refine ⟨C,?_⟩
  intro x B A j i hx d
  rw [w,and_iff_right hx]
  constructor
  · rintro ⟨_,_,_,_,k,v⟩
    obtain ⟨rfl,rfl,_,_⟩ := packet_inj d k
    exact v
  · exact fun e => ⟨_,_,_,_,d,e⟩

theorem coef_bound (s : Family S) (m : MapOn c S ωₘ) :
    ∃ n, n ∈ₘ ωₘ ∧ ∀ A i, A ∈ₘ S → Weight c A i → i ∈ₘ n := by
  refine kfin_ind s.1 (fun t => ∃ n, n ∈ₘ ωₘ ∧
    ∀ A i, A ∈ₘ t → Weight c A i → i ∈ₘ n)
    (by iu884_formula) ⟨_,zero_nat,fun _ _ b => (zero _ b).elim⟩ ?_
  rintro t x u _ hx l ⟨n,hn,r⟩
  obtain ⟨j,v⟩ := m.2.1 _ hx
  obtain ⟨k,hk,w,e⟩ := common_bound hn (m.val v).2
  refine ⟨_,hk,?_⟩
  intro A i a y
  rcases (l _).mp a with g|rfl
  · exact w _ (r _ _ g y)
  obtain ⟨_,q,z⟩ := y
  obtain rfl := m.2.2 _ _ _ v q
  exact e _ z

def SquareSum (S c D : M) :=
  ∀ x, x ∈ₘ D ↔ ∃ A i l, A ∈ₘ S ∧ Weight c A i ∧ Weight c A l ∧
    ∃ t, IsOP i l t ∧ IsOP A t x

theorem norm_exists (s : Family S) (m : MapOn c S ωₘ) : ∃ D, SquareSum S c D ∧ KFin D := by
  obtain ⟨n,hn,k⟩ := coef_bound s m
  obtain ⟨D,w⟩ := separation (prod S (prod n n)) (fun x =>
    ∃ A i l, A ∈ₘ S ∧ Weight c A i ∧ Weight c A l ∧
    ∃ t, IsOP i l t ∧ IsOP A t x) (by iu884_formula)
  refine ⟨D,fun x => (w x).trans (and_iff_right_of_imp ?_),
    k_subset (s.1.product ((k_nat n hn).product (k_nat n hn))) (fun _ h => ((w _).mp h).1)⟩
  rintro ⟨A,i,l,a,b,d,t,v,r⟩
  rw [op_spec.mp r,op_spec.mp v]
  exact op_mem.mpr ⟨a,op_mem.mpr ⟨k _ _ a b,k _ _ a d⟩⟩

def TargetAt (p u B : M) := ∃ A j i t, IsOP j i t ∧ IsOP A t u ∧ Travel p A j B

theorem token_set (h : Columns f p R) (s : Family S) (m : MapOn c S ωₘ) :
    ∃ T, Tokens S c p T ∧ KFin T := by
  obtain ⟨n,hn,k⟩ := coef_bound s m
  let V := prod S (prod (num 64) n)
  have kv : KFin V := s.1.product ((k_nat _ (num_nat 64)).product (k_nat _ hn))
  have total (u : M) (hu : u ∈ₘ V) : ∃ B, B ∈ₘ power ωₘ ∧ TargetAt p u B := by
    obtain ⟨A,t,a,b,rfl⟩ := prod_elim hu
    obtain ⟨j,i,d,_,rfl⟩ := prod_elim b
    obtain ⟨r,q⟩ := h.1.1.2.1 j d
    have l := (Graph.typed (B:=fun r => Bijection r ωₘ ωₘ) h.1.1 q).2
    obtain ⟨B,w,v⟩ := l.inj.image (s.2 A a).1
    exact ⟨_,power_spec.mpr w,A,j,i,_,op_spec.mpr rfl,op_spec.mpr rfl,d,_,q,v⟩
  have unique (u : M) (_ : u ∈ₘ V) (B H : M) (b : TargetAt p u B) (d : TargetAt p u H) :
      B = H := by
    obtain ⟨_,_,_,_,l,q,t⟩ := b
    obtain ⟨_,_,_,_,l',q',t'⟩ := d
    obtain ⟨rfl,rfl⟩ := op_inj ((op_spec.mp q).symm.trans (op_spec.mp q'))
    obtain ⟨rfl,_⟩ := op_inj ((op_spec.mp l).symm.trans (op_spec.mp l'))
    exact travel_unique h t t'
  obtain ⟨g,hg,e⟩ := graph_of (TargetAt p) (by iu884_formula) total unique
  obtain ⟨W,q⟩ := separation (power ωₘ) (fun B => ∃ u, u ∈ₘ V ∧ edge g u B)
    (by iu884_formula)
  have im : Image g V W := by
    intro B
    refine (q _).trans (and_iff_right_of_imp ?_)
    rintro ⟨_,_,b⟩
    exact (hg.val b).2
  obtain ⟨T,w⟩ := separation (prod W V) (fun x => ∃ B A j i, UnitAt S c p x B A j i)
    (by iu884_formula)
  refine ⟨T,fun x => (w _).trans (and_iff_right_of_imp ?_),
    k_subset ((kv.image hg im).product kv) (fun _ t => ((w _).mp t).1)⟩
  rintro ⟨B,A,j,i,b,a,v,t⟩
  have d : op A (op j i) ∈ₘ V := op_mem.mpr ⟨a,op_mem.mpr ⟨t.1,k _ _ a v⟩⟩
  rw [packet_iff.mp b]
  exact op_mem.mpr ⟨(im _).mpr ⟨_,d,(e _ _).mpr
    ⟨d,_,_,_,_,op_spec.mpr rfl,op_spec.mpr rfl,t⟩⟩,d⟩
end
end InvariantsUniversality.Internal884.Column

/-! ## Compress -/

namespace InvariantsUniversality.Internal884.Column
open ZF
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
noncomputable section

variable {I f p R S c T D C V B A H i j k l a b x y z q : M}

/-- In a same-color pair keep the source of the larger coefficient
index and the *other* letter. Retain the original order of the two
indices, so no extra bit is needed for the comparison. -/
def SortPair (z x y i l a b : M) :=
  (¬i ∈ₘ l ∧ a = i ∧ b = l ∧ IsOP x y z) ∨
  (i ∈ₘ l ∧ a = l ∧ b = i ∧ IsOP y x z)

def Store (C x A k i l q : M) :=
  ∃ m r s t, IsOP i l m ∧ IsOP A m r ∧ IsOP k r s ∧ IsOP t s q ∧
  ((x ∈ₘ C ∧ t = ∅ₘ) ∨ (¬x ∈ₘ C ∧ t = num 1))

def Save (S c p C z q : M) :=
  ∃ x y B A H j k i l a b, SortPair z x y i l a b ∧
    UnitAt S c p x B A j a ∧ UnitAt S c p y B H k b ∧ ¬Diff C x y ∧ Store C x A k i l q

theorem store_unique (u : Store C x A k i l z) (v : Store C x A k i l q) : z = q := by
  obtain ⟨_,_,_,_,m,r,s,t,h⟩ := u
  obtain ⟨_,_,_,_,m',r',s',t',h'⟩ := v
  rw [op_spec.mp t,op_spec.mp s,op_spec.mp r,op_spec.mp m,
    op_spec.mp t',op_spec.mp s',op_spec.mp r',op_spec.mp m']
  rcases h with ⟨w,rfl⟩|⟨w,rfl⟩ <;> rcases h' with ⟨w',rfl⟩|⟨w',rfl⟩
  · rfl
  · exact (w' w).elim
  · exact (w w').elim
  · rfl

theorem store_inj {A' i' k' l' : M} (u : Store C x A k i l z) (v : Store C y A' k' i' l' z) :
    A = A' ∧ k = k' ∧ i = i' ∧ l = l' ∧ (x ∈ₘ C ↔ y ∈ₘ C) := by
  obtain ⟨_,_,_,_,m,r,s,t,h⟩ := u
  obtain ⟨_,_,_,_,m',r',s',t',h'⟩ := v
  obtain ⟨rfl,rfl⟩ := op_inj ((op_spec.mp t).symm.trans (op_spec.mp t'))
  obtain ⟨rfl,rfl⟩ := op_inj ((op_spec.mp s).symm.trans (op_spec.mp s'))
  obtain ⟨rfl,rfl⟩ := op_inj ((op_spec.mp r).symm.trans (op_spec.mp r'))
  obtain ⟨rfl,rfl⟩ := op_inj ((op_spec.mp m).symm.trans (op_spec.mp m'))
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  rcases h with ⟨w,rfl⟩|⟨w,rfl⟩ <;> rcases h' with ⟨w',e⟩|⟨w',e⟩
  · exact iff_of_true w w'
  · exact (succ_ne_zero _ e.symm).elim
  · exact (succ_ne_zero _ e).elim
  · exact iff_of_false w w'

theorem save_unique {u v : M} (r : Save S c p C z u) (t : Save S c p C z v) : u = v := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,d,x,y,_,s⟩ := r
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,d',x',y',_,s'⟩ := t
  rcases d with ⟨w,rfl,rfl,e⟩|⟨w,rfl,rfl,e⟩ <;>
    rcases d' with ⟨w',rfl,rfl,e'⟩|⟨w',rfl,rfl,e'⟩ <;>
    obtain ⟨rfl,rfl⟩ := op_inj ((op_spec.mp e).symm.trans (op_spec.mp e'))
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := packet_inj x.1 x'.1
    obtain ⟨_,rfl,rfl,rfl⟩ := packet_inj y.1 y'.1
    exact store_unique s s'
  · obtain ⟨_,_,_,rfl⟩ := packet_inj x.1 y'.1
    obtain ⟨_,_,_,rfl⟩ := packet_inj y.1 x'.1
    exact (w w').elim
  · obtain ⟨_,_,_,rfl⟩ := packet_inj x.1 y'.1
    obtain ⟨_,_,_,rfl⟩ := packet_inj y.1 x'.1
    exact (w' w).elim
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := packet_inj x.1 x'.1
    obtain ⟨_,rfl,rfl,rfl⟩ := packet_inj y.1 y'.1
    exact store_unique s s'

theorem unit_up (hf : Bijection f (prod I ωₘ) ωₘ) (h : Columns f p R) (s : Family S)
    (t : Tokens S c p T) (v : Color f T C)
    (u : UnitAt S c p x B A j a) (w : UnitAt S c p y B H k b)
    (d : ¬Diff C x y) (r : ¬x ∈ₘ C) : j = k := by
  have l := v _ _ _ _ _ ((t _).mpr ⟨_,_,_,_,u⟩) u.1
  have m := v _ _ _ _ _ ((t _).mpr ⟨_,_,_,_,w⟩) w.1
  have q : x ∈ₘ C ↔ y ∈ₘ C := Classical.byContradiction d
  exact up_unique hf h u.2.2.2 w.2.2.2
    (travel_cover hf h s u.2.1 u.2.2.2 (fun e => r (l.mpr e)))
    (travel_cover hf h s w.2.1 w.2.2.2 (fun e => r (q.mpr (m.mpr e))))

theorem save_inj {u v : M} (hf : Bijection f (prod I ωₘ) ωₘ) (h : Columns f p R)
    (s : Family S) (tok : Tokens S c p T) (cl : Color f T C)
    (r : Save S c p C u q) (t : Save S c p C v q) : u = v := by
  obtain ⟨x,y,B,A,H,j,k,i,l,a,b,d,m,n,e,w⟩ := r
  obtain ⟨x',y',B',A',H',j',k',i',l',a',b',d',m',n',e',w'⟩ := t
  obtain ⟨rfl,rfl,rfl,rfl,g⟩ := store_inj w w'
  have l1 := cl _ _ _ _ _ ((tok _).mpr ⟨_,_,_,_,m⟩) m.1
  have l2 := cl _ _ _ _ _ ((tok _).mpr ⟨_,_,_,_,m'⟩) m'.1
  have ha := (s.2 _ m.2.1).1
  have eq : j = j' := by
    by_cases o : x ∈ₘ C
    · exact down_unique hf h ha m.2.2.2 m'.2.2.2 (l1.mp o) (l2.mp (g.mp o))
    · exact (unit_up hf h s tok cl m n e o).trans
        (unit_up hf h s tok cl m' n' e' (fun z => o (g.mpr z))).symm
  subst j'
  obtain rfl := travel_unique h m.2.2.2 m'.2.2.2
  obtain rfl := travel_inj h (s.2 _ n.2.1).1 (s.2 _ n'.2.1).1 n.2.2.2 n'.2.2.2
  rcases d with ⟨z,rfl,rfl,o⟩|⟨z,rfl,rfl,o⟩ <;>
    rcases d' with ⟨z',rfl,rfl,o'⟩|⟨z',rfl,rfl,o'⟩
  · rw [op_spec.mp o,op_spec.mp o',packet_iff.mp m.1,packet_iff.mp n.1,
      packet_iff.mp m'.1,packet_iff.mp n'.1]
  · exact (z z').elim
  · exact (z' z).elim
  · rw [op_spec.mp o,op_spec.mp o',packet_iff.mp m.1,packet_iff.mp n.1,
      packet_iff.mp m'.1,packet_iff.mp n'.1]

def HalfBudget (D : M) := tagged (prod (num 64) D) (prod (num 64) D)
def Budget (D : M) := tagged (HalfBudget D) (HalfBudget D)

theorem weight_nat (m : MapOn c S ωₘ) (u : Weight c A i) : i ∈ₘ ωₘ := by
  obtain ⟨_,e,v⟩ := u
  exact nat_sub _ (m.val e).2 _ v

theorem weight_below (m : MapOn c S ωₘ) (u : Weight c A i) (hl : l ∈ₘ ωₘ) (v : Sub l i) :
    Weight c A l := by
  obtain ⟨t,e,d⟩ := u
  refine ⟨_,e,?_⟩
  rcases nat_compare l hl _ (m.val e).2 with h|h|h
  · exact h
  · exact (mem_irrefl i (v _ (h.symm ▸ d))).elim
  · exact (mem_irrefl i (nat_trans _ (nat_sub _ (m.val e).2 _ d) _ (v _ h) _ d)).elim

theorem save_sorted (m : MapOn c S ωₘ) (w : SquareSum S c D)
    (d : SortPair z x y i l a b)
    (u : UnitAt S c p x B A j a) (v : UnitAt S c p y B H k b) (n : ¬Diff C x y) :
    ∃ q, q ∈ₘ HalfBudget D ∧ Save S c p C z q := by
  have wi := u.2.2.1
  have wl := v.2.2.1
  have t : Weight c A i ∧ Weight c A l := by
    rcases d with ⟨r,rfl,rfl,_⟩|⟨r,rfl,rfl,_⟩
    · exact ⟨wi,weight_below m wi (weight_nat m wl) ((nat_le (weight_nat m wl) (weight_nat m wi)).mpr r)⟩
    · exact ⟨weight_below m wi (weight_nat m wl) (nat_trans _ (weight_nat m wi) _ r),wi⟩
  let a' := op k (op A (op i l))
  have s : a' ∈ₘ prod (num 64) D := op_mem.mpr ⟨v.2.2.2.1,(w _).mpr
    ⟨A,i,l,u.2.1,t.1,t.2,_,op_spec.mpr rfl,op_spec.mpr rfl⟩⟩
  by_cases q : x ∈ₘ C
  · exact ⟨_,tag_cases.mpr (.inl ⟨_,s,rfl⟩),_,_,_,_,_,_,_,_,_,_,_,d,u,v,n,
      _,_,_,_,op_spec.mpr rfl,op_spec.mpr rfl,op_spec.mpr rfl,op_spec.mpr rfl,.inl ⟨q,rfl⟩⟩
  · exact ⟨_,tag_cases.mpr (.inr ⟨_,s,rfl⟩),_,_,_,_,_,_,_,_,_,_,_,d,u,v,n,
      _,_,_,_,op_spec.mpr rfl,op_spec.mpr rfl,op_spec.mpr rfl,op_spec.mpr rfl,.inr ⟨q,rfl⟩⟩

theorem pure_bound (hf : Bijection f (prod I ωₘ) ωₘ) (h : Columns f p R) (s : Family S)
    (m : MapOn c S ωₘ) (t : Tokens S c p T) (cl : Color f T C) (w : SquareSum S c D)
    (sq : Squares T C False V) : Embeds V (HalfBudget D) := by
  have total (z : M) (hz : z ∈ₘ V) : ∃ q, q ∈ₘ HalfBudget D ∧ Save S c p C z q := by
    obtain ⟨x,y,o,hx,hy,u,v⟩ := (sq _).mp hz
    obtain ⟨B,A,j,i,k⟩ := (t _).mp hx
    obtain ⟨B',H,j',l,r⟩ := (t _).mp hy
    obtain rfl := packet_same k.1 r.1 u
    by_cases l' : i ∈ₘ l
    · exact save_sorted m w (.inr ⟨l',rfl,rfl,o⟩) r k
        (fun d => v.mp (fun e => d e.symm))
    · exact save_sorted m w (.inl ⟨l',rfl,rfl,o⟩) k r v.mp
  obtain ⟨g,r,u⟩ := graph_of (Save S c p C) (by iu884_formula) total
    (fun _ _ _ _ => save_unique)
  exact ⟨_,r,fun _ _ _ l k => save_inj hf h s t cl ((u _ _).mp l).2 ((u _ _).mp k).2⟩
end
end InvariantsUniversality.Internal884.Column

/-! ## Contraction -/

namespace InvariantsUniversality.Internal884.Column
open ZF
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
noncomputable section

variable {I f p R S c T D C V B A H U W : M}

theorem two_bound (b : ∀ x, x ∈ₘ W → x ∈ₘ U ∨ x ∈ₘ V)
    (l : Embeds U H) (r : Embeds V H) : Embeds W (tagged H H) := by
  obtain ⟨g,a,i⟩ := l
  obtain ⟨h,d,j⟩ := r
  let P := fun x y => (∃ t, edge g x t ∧ IsOP ∅ₘ t y) ∨
    (¬x ∈ₘ U ∧ ∃ t, edge h x t ∧ IsOP (num 1) t y)
  have t (x : M) (hx : x ∈ₘ W) : ∃ y, y ∈ₘ tagged H H ∧ P x y := by
    by_cases m : x ∈ₘ U
    · obtain ⟨z,k⟩ := a.2.1 _ m
      exact ⟨_,tag_cases.mpr (.inl ⟨_,(a.val k).2,rfl⟩),.inl ⟨_,k,op_spec.mpr rfl⟩⟩
    obtain ⟨z,k⟩ := d.2.1 _ ((b _ hx).resolve_left m)
    exact ⟨_,tag_cases.mpr (.inr ⟨_,(d.val k).2,rfl⟩),.inr ⟨m,_,k,op_spec.mpr rfl⟩⟩
  have uq (x : M) (_ : x ∈ₘ W) (y z : M) (e : P x y) (q : P x z) : y = z := by
    rcases e with ⟨_,k,u⟩|⟨l,_,k,u⟩ <;> rcases q with ⟨_,m,v⟩|⟨n,_,m,v⟩
    · rw [op_spec.mp u,op_spec.mp v,a.2.2 _ _ _ k m]
    · exact (n (a.val k).1).elim
    · exact (l (a.val m).1).elim
    · rw [op_spec.mp u,op_spec.mp v,d.2.2 _ _ _ k m]
  obtain ⟨q,gq,s⟩ := graph_of P (by iu884_formula) t uq
  refine ⟨q,gq,?_⟩
  intro x y z hx hy
  rcases ((s _ _).mp hx).2 with ⟨_,k,u⟩|⟨_,_,k,u⟩ <;>
    rcases ((s _ _).mp hy).2 with ⟨_,m,v⟩|⟨_,_,m,v⟩ <;>
    have e := op_inj ((op_spec.mp u).symm.trans (op_spec.mp v))
  · obtain rfl := e.2
    exact i _ _ _ k m
  · exact (succ_ne_zero _ e.1.symm).elim
  · exact (succ_ne_zero _ e.1).elim
  · obtain rfl := e.2
    exact j _ _ _ k m

/-- Internal squared norm of the unnormalized sum of the moved
coefficient vectors. The first coordinate of a token is the target.
Both entries of an ordered pair must be at the same target. -/
def OutputNorm (T W : M) := ∀ z, z ∈ₘ W ↔
  ∃ x y, IsOP x y z ∧ x ∈ₘ T ∧ y ∈ₘ T ∧ Same x y

theorem output_exists (t : KFin T) : ∃ W, OutputNorm T W ∧ KFin W := by
  obtain ⟨W,e⟩ := separation (prod T T)
    (fun z => ∃ x y, IsOP x y z ∧ x ∈ₘ T ∧ y ∈ₘ T ∧ Same x y) (by iu884_formula)
  refine ⟨W,fun z => (e _).trans (and_iff_right_of_imp ?_),
    k_subset (t.product t) (fun _ p => ((e _).mp p).1)⟩
  rintro ⟨_,_,p,h,k,_⟩
  rw [op_spec.mp p]
  exact op_mem.mpr ⟨h,k⟩

/-- Column contraction for all internally finite families of nonempty
supports and internal nonnegative integer coefficients c.
D counts Σ_A c(A)^2. W counts Σ_B (Σ_{s,A : sA = B} c(A))^2.
The injection has budget 2 × 2 × 64 copies of D, i.e. the squared
normalized contraction is 256/(64 × 64) = 1/16. -/
theorem internal_column_contraction (hf : Bijection f (prod I ωₘ) ωₘ) (h : Columns f p R)
    (s : Family S) (m : MapOn c S ωₘ) :
    ∃ T D W, Tokens S c p T ∧ SquareSum S c D ∧ OutputNorm T W ∧
      KFin T ∧ KFin D ∧ KFin W ∧ Embeds W (Budget D) := by
  obtain ⟨T,t,kt⟩ := token_set h s m
  obtain ⟨D,d,kd⟩ := norm_exists s m
  obtain ⟨W,w,kw⟩ := output_exists kt
  obtain ⟨C,cl⟩ := colors f T
  obtain ⟨U,u⟩ := squares_set T C True
  obtain ⟨V,v⟩ := squares_set T C False
  have b := pure_bound hf h s m t cl d v
  refine ⟨_,_,_,t,d,w,kt,kd,kw,two_bound ?_ ((mixed_le_pure kt u v).trans b) b⟩
  intro z hz
  obtain ⟨x,y,e,hx,hy,q⟩ := (w _).mp hz
  by_cases k : Diff C x y
  · exact .inl ((u _).mpr ⟨_,_,e,hx,hy,q,iff_true_intro k⟩)
  · exact .inr ((v _).mpr ⟨_,_,e,hx,hy,q,iff_false_intro k⟩)
end
end InvariantsUniversality.Internal884.Column

/-! ## WindowTest -/

namespace InvariantsUniversality.Internal884.Column
open ZF
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
noncomputable section

variable {p f R r g A D B T X K L I m n x y z w i j : M}

theorem ordinal_finite (hn : n ∈ₘ ωₘ) : FiniteM n := by
  obtain ⟨g,h⟩ := identity n
  exact ⟨_,_,hn,h⟩

theorem covers_indices (u : Bijection r ωₘ ωₘ) (hm : m ∈ₘ ωₘ) :
    ∃ n, n ∈ₘ ωₘ ∧ ∀ i j, i ∈ₘ m → edge r i j → j ∈ₘ n := by
  obtain ⟨B,hb,t⟩ := u.inj.image (nat_sub _ hm)
  obtain ⟨n,hn,l⟩ := bounded_bits (FiniteM.image u.inj (nat_sub _ hm) t (ordinal_finite hm)) hb
  exact ⟨_,hn,fun _ _ a b => l _ ((t _).mpr ⟨_,a,b⟩)⟩

def Covers (p m n : M) := Sub m n ∧
  ∀ j r a b, edge p j r → a ∈ₘ m → edge r a b → b ∈ₘ n

theorem common_window (u : Moves p R) (hm : m ∈ₘ ωₘ) : ∃ n, n ∈ₘ ωₘ ∧ Covers p m n := by
  let P := fun j n => Sub m n ∧
    ∀ i r a b, i ∈ₘ j → edge p i r → a ∈ₘ m → edge r a b → b ∈ₘ n
  have l : ∀ j, j ∈ₘ ωₘ → ∃ n, n ∈ₘ ωₘ ∧ P j n := by
    refine omega_induction (fun j => ∃ n, n ∈ₘ ωₘ ∧ P j n)
      (by iu884_formula) ⟨_,hm,sub_self _,fun _ _ _ _ h => (zero _ h).elim⟩ ?_
    rintro i _ ⟨n,hn,v,d⟩
    by_cases e : ∃ r, edge p i r
    · obtain ⟨r,w⟩ := e
      obtain ⟨s,hs,g⟩ := covers_indices
        (Graph.typed (B:=fun r => Bijection r ωₘ ωₘ) u.1 w).2 hm
      obtain ⟨t,ht,l,k⟩ := common_bound hn hs
      refine ⟨_,ht,sub_trans v l,?_⟩
      intro j r' a b q h z y
      rcases (mem_succ _ _).mp q with q|rfl
      · exact l _ (d _ _ _ _ q h z y)
      · obtain rfl := u.1.2.2 _ _ _ w h
        exact k _ (g _ _ z y)
    · refine ⟨_,hn,v,?_⟩
      intro j r a b q h z y
      rcases (mem_succ _ _).mp q with q|rfl
      · exact d _ _ _ _ q h z y
      · exact (e ⟨_,h⟩).elim
  obtain ⟨n,hn,w,d⟩ := l _ (num_nat 64)
  exact ⟨_,hn,w,fun _ _ _ _ q => d _ _ _ _
    (Graph.typed (B:=fun r => Bijection r ωₘ ωₘ) u.1 q).1 q⟩

omit [ZF M] in
theorem covers_agree (v : Covers p m n) (e : edge p j r)
    (a : Pull r x y) (b : Pull r z w) (h : Agree n x z) : Agree m y w := by
  intro t ht
  rw [a,b]
  exact exists_congr fun i => and_congr_right fun k => h _ (v.2 _ _ _ _ e ht k)

def FiniteAction (p n g : M) := MapOn g (prod (num 64) (power n)) (power n) ∧
  ∀ j r x y, edge p j r → x ∈ₘ power n → Pull r x y → edge g (op j x) (cap y n)

theorem finite_action (u : Moves p R) (n : M) : ∃ g, FiniteAction p n g := by
  let P := fun a b => ∃ j x r y, IsOP j x a ∧ edge p j r ∧ Pull r x y ∧ Restricts y n b
  have ht (a : M) (h : a ∈ₘ prod (num 64) (power n)) : ∃ b, b ∈ₘ power n ∧ P a b := by
    obtain ⟨j,x,hj,_,rfl⟩ := prod_elim h
    obtain ⟨r,e⟩ := u.1.2.1 _ hj
    obtain ⟨y,_,k⟩ := (Graph.typed (B:=fun r => Bijection r ωₘ ωₘ) u.1 e).2.inj.pull x
    exact ⟨cap y n,power_spec.mpr (fun _ h => ((mem_cap _ _ _).mp h).2),_,_,_,_,
      op_spec.mpr rfl,e,k,mem_cap _ _⟩
  have hu (a : M) (_ : a ∈ₘ prod (num 64) (power n)) (b d : M) (hb : P a b) (hd : P a d) :
      b = d := by
    obtain ⟨_,_,_,_,k,e,q,t⟩ := hb
    obtain ⟨_,_,_,_,k',e',q',t'⟩ := hd
    obtain ⟨rfl,rfl⟩ := op_inj ((op_spec.mp k).symm.trans (op_spec.mp k'))
    obtain rfl := u.1.2.2 _ _ _ e e'
    obtain rfl := q.unique q'
    exact ZF.ext fun i => (t i).trans (t' i).symm
  obtain ⟨g,hg,e⟩ := graph_of P (by iu884_formula) ht hu
  refine ⟨_,hg,?_⟩
  intro j r x y v hx l
  exact (e _ _).mpr ⟨op_mem.mpr ⟨(Graph.typed
    (B:=fun r => Bijection r ωₘ ωₘ) u.1 v).1,hx⟩,_,_,_,_,op_spec.mpr rfl,v,l,mem_cap _ _⟩

theorem cap_agree (x n : M) : Agree n x (cap x n) := by
  intro i hi
  rw [mem_cap,and_iff_left hi]

theorem exact_read (u : Moves p R) (v : Covers p m n) (q : FiniteAction p n g)
    (e : edge p j r) (a : Pull r x y) :
    edge g (op j (cap x n)) (cap z n) → Agree m y (cap z n) := by
  intro h
  obtain ⟨w,_,t⟩ := (Graph.typed (B:=fun r => Bijection r ωₘ ωₘ) u.1 e).2.inj.pull (cap x n)
  have c : cap x n ∈ₘ power n := power_spec.mpr fun _ l => ((mem_cap _ _ _).mp l).2
  rw [q.1.2.2 _ _ _ h (q.2 _ _ _ _ e c t)]
  exact (covers_agree v e a t (cap_agree _ _)).trans ((cap_agree _ _).mono v.1)

/-- Each marginal has exactly the same pattern multiplicities as the
original cylinder. The finite table does not require the window to be
invariant under nontrivial free-group translations. -/
theorem word_chart (u : Moves p R) (hm : m ∈ₘ ωₘ) (v : Covers p m n)
    (e : edge p j r) :
    ∃ J b, Sub J n ∧ FiniteM J ∧ Bijection b (power J) (power m) ∧
      ∀ x y, Pull r x y → edge b (cap x J) (cap y m) := by
  have h := (Graph.typed (B:=fun r => Bijection r ωₘ ωₘ) u.1 e).2
  obtain ⟨J,t,w⟩ := h.inj.image (nat_sub _ hm)
  obtain ⟨J',b,_,l,bj,k⟩ := finite_word_permutation h (nat_sub _ hm) (ordinal_finite hm)
  have s : Sub J' J := by
    intro i hi
    by_contra a
    let z := pair i i
    have r0 : Pull r ∅ₘ ∅ₘ := fun x =>
      ⟨fun f => (zero _ f).elim,by rintro ⟨_,_,f⟩; exact (zero _ f).elim⟩
    obtain ⟨y,_,r1⟩ := h.inj.pull z
    have q : cap y m = cap ∅ₘ m := by
      apply ZF.ext
      intro x
      rw [mem_cap,mem_cap]
      refine and_congr_left ?_
      intro hx
      refine iff_of_false ?_ (zero _)
      intro g
      obtain ⟨d,p,f⟩ := (r1 _).mp g
      obtain rfl := (pair_spec.mp f).elim id id
      exact a ((w _).mpr ⟨_,hx,p⟩)
    have l1 := k _ _ r1
    rw [q] at l1
    have l2 := bj.2.1 _ _ _ l1 (k _ _ r0)
    have p : i ∈ₘ cap z J' := (mem_cap _ _ _).mpr ⟨pair_spec.mpr (.inl rfl),hi⟩
    rw [l2] at p
    exact zero i ((mem_cap _ _ _).mp p).1
  refine ⟨_,_,?_,l,bj,fun _ _ => k _ _⟩
  intro i hi
  obtain ⟨_,b',t'⟩ := (w _).mp (s _ hi)
  exact v.2 _ _ _ _ e b' t'

theorem moment_window (u : Moves p R) (hm : m ∈ₘ ωₘ) (D : M) :
    ∃ n g A T P N B, n ∈ₘ ωₘ ∧ Covers p m n ∧ FiniteAction p n g ∧
      (∀ x, x ∈ₘ A ↔ x ∈ₘ power n ∧ Cyl m D x) ∧
      Moments g (num 64) (power n) A T P N B ∧
      (Embeds (prod (num 16) P) (tagged T (prod (num 16) N)) →
        Embeds (prod (num 16) T) (tagged T (prod (num 16) B))) := by
  obtain ⟨n,hn,v⟩ := common_window u hm
  obtain ⟨g,w⟩ := finite_action u n
  obtain ⟨A,t⟩ := separation (power n) (Cyl m D) (by iu884_formula)
  obtain ⟨T,P,N,B,b⟩ := internal_moments g (num 64) (power n) A
  exact ⟨_,_,_,_,_,_,_,hn,v,w,t,b,finite_event_variance w.1 b⟩
end
end InvariantsUniversality.Internal884.Column

/-! ## Queries -/

namespace InvariantsUniversality.Internal884.Column
open ZF
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
noncomputable section

variable {I a f p r R i t z w x y u v b d h e n k j : M} {s : Letter}

def RowShift (s : Letter) (n m : M) := ∃ k l, ∃ h : Index M,
  Cell k h.val n ∧ Tick k l ∧ Cell l (move s h).val m

theorem shift_total (s : Letter) (hn : n ∈ₘ ωₘ) : ∃ m, m ∈ₘ ωₘ ∧ RowShift s n m := by
  obtain ⟨k,h,hk,hh,e⟩ := cell_onto hn
  obtain ⟨l,hl,t⟩ := tick_total hk
  obtain ⟨m,hm,v⟩ := cell_total hl (move s ⟨h,hh⟩).property
  exact ⟨m,hm,k,l,⟨h,hh⟩,e,t,v⟩

theorem shift_surj (s : Letter) (hn : n ∈ₘ ωₘ) : ∃ m, m ∈ₘ ωₘ ∧ RowShift s m n := by
  obtain ⟨l,h,hl,hh,e⟩ := cell_onto hn
  obtain ⟨k,hk,t⟩ := tick_onto hl
  let g := move (rev s) (⟨h,hh⟩ : Index M)
  obtain ⟨m,hm,v⟩ := cell_total hk g.property
  have q : move s g = ⟨h,hh⟩ := by simpa only [reverse_twice] using undo (rev s) (⟨h,hh⟩ : Index M)
  exact ⟨m,hm,k,l,g,v,t,by rw [q]; exact e⟩

theorem shift_unique (a : RowShift s n x) (b : RowShift s n y) : x = y := by
  obtain ⟨_,_,h,p,t,q⟩ := a
  obtain ⟨_,_,g,u,v,w⟩ := b
  obtain ⟨rfl,l⟩ := cell_inj p u
  obtain rfl := tick_unique t v
  obtain rfl : h = g := Subtype.ext l
  exact cell_unique q w

theorem shift_inj (a : RowShift s x n) (b : RowShift s y n) : x = y := by
  obtain ⟨_,_,h,p,t,q⟩ := a
  obtain ⟨_,_,g,u,v,w⟩ := b
  obtain ⟨rfl,l⟩ := cell_inj q w
  obtain rfl := tick_inj t v
  have e := congrArg (move (rev s)) (show move s h = move s g from Subtype.ext l)
  rw [undo,undo] at e
  subst g
  exact cell_unique p u

theorem row_pull (hf : Bijection f (prod I ωₘ) ωₘ) (hr : Signed f r s)
    (q : Pull r z w) (hx : Decode I f z x) (hy : Decode I f w y)
    (hi : i ∈ₘ I) (hu : Row x i u) (hv : Row y i v)
    (hn : n ∈ₘ ωₘ) (hk : k ∈ₘ ωₘ) (l : RowShift s n k) :
    n ∈ₘ v ↔ k ∈ₘ u := by
  obtain ⟨m,j,g,a,d,b⟩ := l
  obtain ⟨c,o⟩ := hf.1.2.1 _ (op_mem.mpr ⟨hi,hn⟩)
  obtain ⟨c',o'⟩ := hf.1.2.1 _ (op_mem.mpr ⟨hi,hk⟩)
  have e := signed_at hf hr (i:=i) (n:=g.val) (k:=m)
    (x:=c) (y:=c') ⟨_,_,a,op_spec.mpr rfl,o⟩ ⟨_,_,b,op_spec.mpr rfl,o'⟩ d g.property rfl
  rw [hv.2 _ hn,hu.2 _ hk,edge_iff,edge_iff,hf.inj.read_pull hy.1 o,
    hf.inj.read_pull hx.1 o',hr.1.inj.read_pull q e]

def Query (s : Letter) (a b : M) :=
  (Light a ∧ a = b) ∨
    ∃ n k j l, edge (dbl M) n j ∧ IsSucc j a ∧ edge (dbl M) k l ∧ IsSucc l b ∧ RowShift s n k

def QueryGraph (g : M) (s : Letter) :=
  Bijection g ωₘ ωₘ ∧ ∀ a b, edge g a b ↔ Query s a b

theorem query_total (s : Letter) (hn : n ∈ₘ ωₘ) : ∃ m, m ∈ₘ ωₘ ∧ Query s n m := by
  rcases twice_graph.split _ hn with ⟨i,t⟩|⟨i,y,t,h⟩
  · exact ⟨_,hn,.inl ⟨⟨_,t⟩,rfl⟩⟩
  obtain ⟨m,hm,q⟩ := shift_total s (twice_graph.1.val t).1
  obtain ⟨l,p⟩ := twice_graph.1.2.1 _ hm
  exact ⟨_,next_nat (twice_graph.1.val p).2,.inr ⟨_,_,_,_,t,h,p,mem_succ _,q⟩⟩

theorem query_surj (s : Letter) (hn : n ∈ₘ ωₘ) : ∃ m, m ∈ₘ ωₘ ∧ Query s m n := by
  rcases twice_graph.split _ hn with ⟨i,t⟩|⟨i,y,t,h⟩
  · exact ⟨_,hn,.inl ⟨⟨_,t⟩,rfl⟩⟩
  obtain ⟨m,hm,q⟩ := shift_surj s (twice_graph.1.val t).1
  obtain ⟨l,p⟩ := twice_graph.1.2.1 _ hm
  exact ⟨_,next_nat (twice_graph.1.val p).2,.inr ⟨_,_,_,_,p,mem_succ _,t,h,q⟩⟩

theorem query_unique (a : Query s n x) (b : Query s n y) : x = y := by
  rcases a with ⟨e,rfl⟩|⟨_,_,_,_,i,h,j,q,k⟩ <;>
    rcases b with ⟨f,rfl⟩|⟨_,_,_,_,l,t,m,v,p⟩
  · rfl
  · exact (not_both e ⟨_,_,l,t⟩).elim
  · exact (not_both f ⟨_,_,i,h⟩).elim
  · obtain rfl := succ_inj ((succ_eq h).symm.trans (succ_eq t))
    obtain rfl := twice_graph.inj.2 _ _ _ i l
    obtain rfl := shift_unique k p
    obtain rfl := twice_graph.1.2.2 _ _ _ j m
    exact (succ_eq q).trans (succ_eq v).symm

theorem query_inj (a : Query s x n) (b : Query s y n) : x = y := by
  rcases a with ⟨e,rfl⟩|⟨_,_,_,_,i,h,j,q,k⟩ <;>
    rcases b with ⟨f,rfl⟩|⟨_,_,_,_,l,t,m,v,p⟩
  · rfl
  · exact (not_both e ⟨_,_,m,v⟩).elim
  · exact (not_both f ⟨_,_,j,q⟩).elim
  · obtain rfl := succ_inj ((succ_eq q).symm.trans (succ_eq v))
    obtain rfl := twice_graph.inj.2 _ _ _ j m
    obtain rfl := shift_inj k p
    obtain rfl := twice_graph.1.2.2 _ _ _ i l
    exact (succ_eq h).trans (succ_eq t).symm

def InternalQuery (g a b : M) :=
  (Light a ∧ a = b) ∨
    ∃ n k j l, edge (dbl M) n j ∧ IsSucc j a ∧ edge (dbl M) k l ∧ IsSucc l b ∧
    ∃ i t h m, Cell i h n ∧ Tick i t ∧ edge g h m ∧ Cell t m k

theorem query_graph (s : Letter) : ∃ g : M, QueryGraph g s := by
  obtain ⟨r,h⟩ := move_rep (M:=M) s
  have eq (a b : M) : InternalQuery r a b ↔ Query s a b := by
    apply or_congr Iff.rfl
    constructor
    · rintro ⟨n,k,j,l,u,v,w,q,i,t,x,y,g,d,e,f⟩
      let z : Index M := ⟨x,(h.1.val e).1⟩
      rw [(h.atEdge z _).mp e] at f
      exact ⟨_,_,_,_,u,v,w,q,i,t,z,g,d,f⟩
    · rintro ⟨n,k,j,l,u,v,w,q,i,t,x,g,d,f⟩
      exact ⟨_,_,_,_,u,v,w,q,i,t,_,_,g,d,h.2 x,f⟩
  have total (a : M) (ha : a ∈ₘ ωₘ) : ∃ b, b ∈ₘ ωₘ ∧ InternalQuery r a b := by
    obtain ⟨b,hb,k⟩ := query_total s ha
    exact ⟨_,hb,(eq _ _).mpr k⟩
  obtain ⟨g,hg,t⟩ := graph_of (InternalQuery r) (by iu884_formula) total
    (fun _ _ _ _ a b => query_unique ((eq _ _).mp a) ((eq _ _).mp b))
  have law (a b : M) : edge g a b ↔ Query s a b := by
    rw [t,eq]
    refine and_iff_right_of_imp ?_
    rintro (⟨⟨_,k⟩,_⟩|⟨_,_,_,_,k,v,_⟩)
    · exact (twice_graph.1.val k).2
    · rw [succ_eq v]
      exact next_nat (twice_graph.1.val k).2
  refine ⟨g,⟨hg,fun _ _ _ a b => query_inj ((law _ _).mp a) ((law _ _).mp b),?_⟩,law⟩
  intro b hb
  obtain ⟨a,_,e⟩ := query_surj s hb
  exact ⟨_,(law _ _).mpr e⟩
end
end InvariantsUniversality.Internal884.Column

/-! ## Joined -/

namespace InvariantsUniversality.Internal884.Column
open ZF
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
noncomputable section

variable {I a f p r R i t z w x y u v b d h e n k j g X Y : M} {s : Letter}

theorem join_read (a : Interleave t u X) (l : edge (dbl M) i n) :
    (n ∈ₘ X ↔ i ∈ₘ t) ∧ (succ n ∈ₘ X ↔ i ∈ₘ u) := by
  obtain ⟨v,b,h,k,r,q⟩ := a.2 _ (twice_graph.1.val l).1
  obtain rfl := twice_graph.1.2.2 _ _ _ l (twice_graph.value.mpr h)
  rw [succ_eq k] at q
  exact ⟨r,q⟩

theorem joined_pull (hf : Bijection f (prod I ωₘ) ωₘ) (hr : Signed f r s)
    (q : Pull r z w) (hx : Decode I f z x) (hy : Decode I f w y)
    (hi : i ∈ₘ I) (hu : Row x i u) (hv : Row y i v)
    (l : Interleave t u X) (m : Interleave t v Y) (h : QueryGraph g s) : Pull g X Y := by
  have read (a b : M) (e : edge g a b) : a ∈ₘ Y ↔ b ∈ₘ X := by
    rcases (h.2 _ _).mp e with ⟨⟨_,k⟩,rfl⟩|⟨_,_,_,_,k,o,j',p',d'⟩
    · exact (join_read m k).1.trans (join_read l k).1.symm
    rw [succ_eq o,succ_eq p',(join_read m k).2,(join_read l j').2]
    exact row_pull hf hr q hx hy hi hu hv (twice_graph.1.val k).1
      (twice_graph.1.val j').1 d'
  intro a
  constructor
  · intro ha
    obtain ⟨b,e⟩ := h.1.1.2.1 _ (m.1 _ ha)
    exact ⟨_,e,(read _ _ e).mp ha⟩
  · rintro ⟨b,e,k⟩
    exact (read _ _ e).mpr k

theorem labeled_pull (hf : Bijection f (prod I ωₘ) ωₘ) (ha : TapeList I a)
    (c : Columns f p R) (e : edge R z w) (hx : Decode I f z x) (hy : Decode I f w y)
    (hi : i ∈ₘ I) (h : LabelAt a x i u) (k : LabelAt a y i v) :
    ∃ s g X Y, QueryGraph g s ∧ Tape X ∧ Tape Y ∧ Pull g X Y ∧ DegreeOf X u ∧ DegreeOf Y v := by
  obtain ⟨s,r,hr,q⟩ := columns_each c e
  obtain ⟨g,b⟩ := query_graph (M:=M) s
  obtain ⟨_,_,_,o,l,m,d⟩ := h
  obtain ⟨_,_,_,o',l',m',d'⟩ := k
  obtain rfl := ha.2.2 _ _ _ o o'
  exact ⟨_,_,_,_,b,m.1,m'.1,joined_pull hf hr q hx hy hi l l' m m' b,d,d'⟩

/-- One oracle instruction after translating its address. The branch
labels, tested program and chosen branch are identical. A whole program
simulation must also build traces for the address translation and undo. -/
theorem query_instruction {label yes no chosen reg a b old new : M}
    (hg : QueryGraph g s) (h : Pull g X Y) (q : edge g a b)
    (c : CodeAt p label (num 4) reg yes no) (o : edge old reg a) (v : edge new reg b)
    (l : (a ∈ₘ Y ∧ chosen = yes) ∨ (¬ a ∈ₘ Y ∧ chosen = no)) :
    Step p Y (op label old) (op chosen old) ∧ Step p X (op label new) (op chosen new) := by
  have d := hg.1.inj.read_pull h q
  constructor
  · exact ⟨_,_,_,_,_,_,_,_,_,op_spec.mpr rfl,op_spec.mpr rfl,c,o,.inr (.inr ⟨rfl,rfl,l⟩)⟩
  · rw [d] at l
    exact ⟨_,_,_,_,_,_,_,_,_,op_spec.mpr rfl,op_spec.mpr rfl,c,v,.inr (.inr ⟨rfl,rfl,l⟩)⟩
end
end InvariantsUniversality.Internal884.Column

/-! ## Fibers -/

namespace InvariantsUniversality.Internal884.Column
open ZF
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
noncomputable section

variable {G K E L p R h n i m x y w : M}

/-- G is the continuity set for the readout. At points of K, all
64 images lie in G as well, so membership of a neighbor in E creates
no extra boundary in the first-threshold formula. -/
def Good (h E R G K : M) :=
  Sub E (power ωₘ) ∧ Sub G E ∧ PrefixClosed (fun x => x ∈ₘ G) ∧ ContinuousBits h G ∧
  Sub K G ∧ PrefixClosed (fun x => x ∈ₘ K) ∧ ∀ x y, x ∈ₘ K → edge R x y → y ∈ₘ G

def Unanimous (h E R i x : M) :=
  ∀ y, y ∈ₘ E → edge R x y → (Bit h i x ↔ Bit h i y)

theorem settled_iff : Settled h E R x n ↔
    ∀ i, i ∈ₘ ωₘ → ¬ i ∈ₘ n → Unanimous h E R i x :=
  ⟨fun a i hi t y hy e => a y hy e i hi t,fun a y hy e i hi t => a i hi t y hy e⟩

def Earlier (h E R x n : M) :=
  ∀ j, j ∈ₘ n → ∃ i, i ∈ₘ n ∧ ¬i ∈ₘ j ∧ ¬Unanimous h E R i x

theorem first_iff (hn : n ∈ₘ ωₘ) :
    FirstThreshold h E R x n ↔ Settled h E R x n ∧ Earlier h E R x n := by
  constructor
  · rintro ⟨_,u,v⟩
    refine ⟨u,?_⟩
    intro j hj
    by_contra d
    apply v j hj
    refine settled_iff.mpr ?_
    intro i hi k
    by_cases l : i ∈ₘ n
    · exact Classical.byContradiction fun a => d ⟨i,l,k,a⟩
    · exact settled_iff.mp u _ hi l
  · rintro ⟨u,v⟩
    refine ⟨hn,u,?_⟩
    intro j hj t
    obtain ⟨i,hi,l,e⟩ := v j hj
    exact e (settled_iff.mp t _ (nat_sub _ hn _ hi) l)

theorem good_read (r : Moves p R) (a : Good h E R G K) (hn : n ∈ₘ ωₘ) :
    ∃ m, m ∈ₘ ωₘ ∧ ∀ x y, x ∈ₘ K → y ∈ₘ K → Agree m x y →
    ∀ i, i ∈ₘ n → (Unanimous h E R i x ↔ Unanimous h E R i y) := by
  obtain ⟨et,ge,cl,ct,kg,_,v⟩ := a
  obtain ⟨b,hb,t⟩ := finite_read (sub_trans ge et) cl ct _ hn
  obtain ⟨m,hm,w⟩ := common_window r hb
  have pass (x y : M) (hx : x ∈ₘ K) (hy : y ∈ₘ K) (d : Agree m x y)
      (i : M) (hi : i ∈ₘ n) (s : Unanimous h E R i x) : Unanimous h E R i y := by
    intro z _ e
    obtain ⟨_,_,j,g,hj,u,l⟩ := (r.2 _ _).mp e
    obtain ⟨z',hz',k⟩ := (Graph.typed (B:=fun g => Bijection g ωₘ ωₘ) r.1 u).2.inj.pull x
    have a' : edge R x z' := (r.2 _ _).mpr ⟨power_spec.mp (et _ (ge _ (kg _ hx))),
      hz',_,_,hj,u,k⟩
    have g' := v _ _ hx a'
    exact (t _ _ (kg _ hx) (kg _ hy) (d.mono w.1) _ hi).symm.trans
      ((s z' (ge _ g') a').trans (t _ _ g' (v _ _ hy e) (covers_agree w u k l d) _ hi))
  exact ⟨_,hm,fun _ _ hx hy d i hi =>
    ⟨pass _ _ hx hy d i hi,pass _ _ hy hx d.symm i hi⟩⟩

theorem earlier_read (r : Moves p R) (a : Good h E R G K) (hn : n ∈ₘ ωₘ) :
    ∃ m, m ∈ₘ ωₘ ∧ ∀ x y, x ∈ₘ K → y ∈ₘ K → Agree m x y →
      Earlier h E R y n → Earlier h E R x n := by
  obtain ⟨m,hm,t⟩ := good_read r a hn
  refine ⟨_,hm,?_⟩
  intro x y hx hy d q j hj
  obtain ⟨i,l,b,k⟩ := q j hj
  exact ⟨i,l,b,fun v => k ((t _ _ hx hy d i l).mp v)⟩

theorem settled_closed (r : Moves p R) (a : Good h E R G K) (n : M) :
    PrefixClosed (fun x => x ∈ₘ K ∧ Settled h E R x n) := by
  intro x hx k
  by_cases b : x ∈ₘ K
  · have u : ¬∀ i, i ∈ₘ ωₘ → ¬i ∈ₘ n → Unanimous h E R i x :=
      fun v => k ⟨b,settled_iff.mpr v⟩
    obtain ⟨i,v⟩ := not_forall.mp u
    have hi : i ∈ₘ ωₘ := Classical.byContradiction fun t => v (fun j => (t j).elim)
    obtain ⟨m,hm,q⟩ := good_read r a (next_nat hi)
    refine ⟨_,hm,?_⟩
    intro y _ e f
    exact v fun l s => (q _ _ b f.1 e _ (successor_mem i)).mpr (settled_iff.mp f.2 _ l s)
  obtain ⟨m,hm,t⟩ := a.2.2.2.2.2.1 x hx b
  exact ⟨_,hm,fun _ hy e v => t _ hy e v.1⟩

theorem fiber_closed (r : Moves p R) (a : Good h E R G K)
    (w : ∀ z n, edge L z n ↔ z ∈ₘ E ∧ FirstThreshold h E R z n) (hn : n ∈ₘ ωₘ) :
    PrefixClosed (fun x => x ∈ₘ K ∧ edge L x n) := by
  intro x hx k
  have ke := sub_trans a.2.2.2.2.1 a.2.1
  by_cases b : x ∈ₘ K ∧ Settled h E R x n
  · obtain ⟨m,hm,t⟩ := earlier_read r a hn
    refine ⟨_,hm,?_⟩
    intro y _ d v
    have u := ((first_iff hn).mp ((w _ _).mp v.2).2).2
    exact k ⟨b.1,(w _ _).mpr ⟨ke _ b.1,(first_iff hn).mpr ⟨b.2,t _ _ b.1 v.1 d u⟩⟩⟩
  obtain ⟨m,hm,t⟩ := settled_closed r a n x hx b
  exact ⟨_,hm,fun _ hy d v => t _ hy d ⟨v.1,((w _ _).mp v.2).2.2.1⟩⟩
end
end InvariantsUniversality.Internal884.Column

/-! ## Pieces -/

namespace InvariantsUniversality.Internal884.Column
open ZF
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
noncomputable section

variable {G K E L p R h n i m x y w U : M}

/-- The least-threshold fibers are closed on the simultaneous
continuity set. Finite unions of them are closed even for bounds from
the nonstandard part of omega. -/
theorem finite_fibers (r : Moves p R) (a : Good h E R G K)
    (w : ∀ z n, edge L z n ↔ z ∈ₘ E ∧ FirstThreshold h E R z n) (U : M) :
    ∀ n, n ∈ₘ ωₘ → PrefixClosed (fun x => x ∈ₘ K ∧
      ∃ i, i ∈ₘ n ∧ ¬ i ∈ₘ U ∧ edge L x i) := by
  refine omega_induction (fun n => PrefixClosed (fun x => x ∈ₘ K ∧
      ∃ i, i ∈ₘ n ∧ ¬ i ∈ₘ U ∧ edge L x i)) (by iu884_formula) ?_ ?_
  · exact fun _ _ _ => ⟨_,zero_nat,by rintro _ _ _ ⟨_,_,b,_⟩; exact zero _ b⟩
  intro n hn ih x hx t
  obtain ⟨l,hl,o⟩ := ih x hx (by
    rintro ⟨k,i,y,b,v⟩
    exact t ⟨k,i,(mem_succ _ _).mpr (.inl y),b,v⟩)
  by_cases s : n ∈ₘ U
  · refine ⟨_,hl,?_⟩
    rintro z hz d ⟨k,i,y,b,v⟩
    rcases (mem_succ _ _).mp y with e|rfl
    · exact o _ hz d ⟨k,_,e,b,v⟩
    · exact b s
  obtain ⟨j,hj,v⟩ := fiber_closed r a w hn x hx
    (fun q => t ⟨q.1,n,successor_mem _,s,q.2⟩)
  obtain ⟨b,hb,g,q⟩ := common_bound hl hj
  refine ⟨_,hb,?_⟩
  rintro z hz d ⟨k,i,y,c,u⟩
  rcases (mem_succ _ _).mp y with e|rfl
  · exact o _ hz (d.mono g) ⟨k,_,e,c,u⟩
  · exact v _ hz (d.mono q) ⟨k,u⟩

def Piece (K L n V : M) := ∀ x, x ∈ₘ V ↔ x ∈ₘ K ∧ ∃ i, i ∈ₘ n ∧ edge L x i

theorem closed_pieces (r : Moves p R) (a : Good h E R G K) (l : MapOn L E ωₘ)
    (w : ∀ z n, edge L z n ↔ z ∈ₘ E ∧ FirstThreshold h E R z n) (hn : n ∈ₘ ωₘ) :
    ∃ V, Piece K L n V ∧ Sub V E ∧ PrefixClosed (fun x => x ∈ₘ V) ∧
      ContinuousBits h V ∧ DiscreteOn V L := by
  obtain ⟨V,t⟩ := separation K (fun x => ∃ i, i ∈ₘ n ∧ edge L x i) (by iu884_formula)
  have vk : Sub V K := fun _ b => ((t _).mp b).1
  have vg := sub_trans vk a.2.2.2.2.1
  have vt := sub_trans vg a.2.1
  refine ⟨_,t,vt,?_,?_,?_⟩
  · intro x hx b
    obtain ⟨m,hm,g⟩ := finite_fibers r a w ∅ₘ _ hn x hx (by
      rintro ⟨k,i,j,_,e⟩
      exact b ((t _).mpr ⟨k,_,j,e⟩))
    refine ⟨_,hm,?_⟩
    intro z hz d y
    obtain ⟨k,i,j,e⟩ := (t _).mp y
    exact g _ hz d ⟨k,i,j,zero _,e⟩
  · intro x hx i hi
    obtain ⟨m,hm,v⟩ := a.2.2.2.1 _ (vg _ hx) _ hi
    exact ⟨_,hm,fun _ u => v _ (vg _ u)⟩
  · intro x hx i e
    have htx := power_spec.mp (a.1 _ (vt _ hx))
    obtain ⟨m,hm,g⟩ := finite_fibers r a w (pair i i) _ hn x htx (by
      rintro ⟨_,j,_,b,k⟩
      exact b (pair_spec.mpr (.inl (l.2.2 _ _ _ k e))))
    refine ⟨_,hm,?_⟩
    intro z hz d
    obtain ⟨k,j,q,u⟩ := (t _).mp hz
    by_cases s : j ∈ₘ pair i i
    · obtain rfl := (pair_spec.mp s).elim id id
      exact u
    · exact (g _ (power_spec.mp (a.1 _ (vt _ hz))) d ⟨k,j,q,s,u⟩).elim

theorem piece_cover (a : Good h E R G K) (l : MapOn L E ωₘ) (hx : x ∈ₘ K) :
    ∃ n, n ∈ₘ ωₘ ∧ ∀ V, Piece K L n V → x ∈ₘ V := by
  obtain ⟨i,q⟩ := l.2.1 x (a.2.1 _ (a.2.2.2.2.1 _ hx))
  exact ⟨_,next_nat (l.val q).2,fun _ t => (t x).mpr ⟨hx,_,successor_mem _,q⟩⟩
end
end InvariantsUniversality.Internal884.Column

/-! ## Readout -/

namespace InvariantsUniversality.Internal884.Column
open ZF
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
noncomputable section

variable {G K U E p R h n i m x y w r c codes D L t v : M}

/-- Valuations are sets of nodes, as in the original Readout ABI. -/
def Valuation (D R L z v : M) := Sub v D ∧ ∀ a, a ∈ₘ D → (a ∈ₘ v ↔
  (∃ n r, edge L a (op n r) ∧ Restricts z n r) ∨
  ((¬∃ q, edge L a q) ∧ ∀ b, edge R b a → ¬b ∈ₘ v))

theorem valuation_unique (d : Tree D R) (l : Valuation D R L x v) (k : Valuation D R L x w) :
    v = w := by
  obtain ⟨A,e⟩ := separation D (fun a => ¬(a ∈ₘ v ↔ a ∈ₘ w)) (by iu884_formula)
  have r : A = ∅ₘ := by
    by_contra ne
    obtain ⟨a,ha,t⟩ := d.2.2 A (fun _ b => ((e _).mp b).1) ne
    obtain ⟨u,b⟩ := (e _).mp ha
    apply b
    rw [l.2 _ u,k.2 _ u]
    apply or_congr Iff.rfl
    apply and_congr Iff.rfl
    apply forall_congr'
    intro j
    apply imp_congr_right
    intro z
    apply not_congr
    exact Classical.byContradiction fun f => t j
      ((e _).mpr ⟨(op_mem.mp (d.2.1 _ (edge_iff.mp z))).1,f⟩) z
  apply ZF.ext
  intro a
  by_cases b : a ∈ₘ D
  · exact Classical.byContradiction fun f => zero a (r ▸ ((e _).mpr ⟨b,f⟩))
  · exact iff_of_false (fun f => b (l.1 _ f)) (fun f => b (k.1 _ f))

theorem evaluates_unique {P Q : Prop} (l : Evaluates c x P) (k : Evaluates c x Q) :
    P ↔ Q := by
  obtain ⟨_,_,_,_,_,a,s,b,u⟩ := l
  obtain ⟨_,_,_,_,_,a',s',b',u'⟩ := k
  obtain ⟨rfl,t⟩ := op_inj (a.1.symm.trans a'.1)
  obtain ⟨rfl,t'⟩ := op_inj t
  obtain ⟨rfl,rfl⟩ := op_inj t'
  obtain rfl := valuation_unique a.2.1 ⟨s,u⟩ ⟨s',u'⟩
  exact b.symm.trans b'

theorem bit_semantics (a : Readout h codes) (e : edge codes i c) (hx : Tape x) :
    Bit h i x ↔ Evaluates c x True := by
  obtain ⟨y,k⟩ := a.1.2.1 _ (power_spec.mpr hx)
  have p := a.2.2 x y i c k e
  constructor
  · rintro ⟨z,u,b⟩
    obtain rfl := a.1.2.2 _ _ _ k u
    rw [← iff_true_intro b]
    exact p
  · exact fun q => ⟨y,k,(evaluates_unique p q).mpr trivial⟩

def CodesContinuous (codes G : M) :=
  ∀ x, x ∈ₘ G → ∀ i c, edge codes i c → ∃ n, n ∈ₘ ωₘ ∧
    ∀ y, y ∈ₘ G → Agree n x y → (Evaluates c x True ↔ Evaluates c y True)

theorem readout_continuous (a : Readout h codes) (b : Sub G (power ωₘ)) :
    CodesContinuous codes G ↔ ContinuousBits h G := by
  constructor
  · intro t x hx i hi
    obtain ⟨c,k⟩ := a.2.1.2.1 _ hi
    obtain ⟨m,hm,u⟩ := t x hx i c k
    refine ⟨_,hm,?_⟩
    intro y hy v
    rw [bit_semantics a k (power_spec.mp (b _ hx)),bit_semantics a k (power_spec.mp (b _ hy))]
    exact u _ hy v
  · intro t x hx i c k
    have hi := (Graph.typed (B:=fun c => ∃ D R L t, NodeCode c D R L t) a.2.1 k).1
    obtain ⟨m,hm,u⟩ := t x hx i hi
    refine ⟨_,hm,?_⟩
    intro y hy v
    rw [← bit_semantics a k (power_spec.mp (b _ hx)),← bit_semantics a k (power_spec.mp (b _ hy))]
    exact u _ hy v

theorem closed_core (a : Readout h codes) (b : Sub E (power ωₘ)) (s : Moves p R)
    (g : Sub G E) (cl : PrefixClosed (fun x => x ∈ₘ G)) (t : CodesContinuous codes G) :
    ∃ K, Good h E R G K ∧ ∀ x, x ∈ₘ K ↔ x ∈ₘ G ∧ ∀ y, edge R x y → y ∈ₘ G := by
  obtain ⟨K,k⟩ := separation G (fun x => ∀ y, edge R x y → y ∈ₘ G) (by iu884_formula)
  refine ⟨K,⟨b,g,cl,(readout_continuous a (sub_trans g b)).mp t,
    fun _ q => ((k _).mp q).1,?_,fun _ _ q e => ((k _).mp q).2 _ e⟩,k⟩
  intro x hx d
  by_cases l : x ∈ₘ G
  · have u : ¬∀ y, edge R x y → y ∈ₘ G := fun w => d ((k _).mpr ⟨l,w⟩)
    obtain ⟨y,v⟩ := not_forall.mp u
    have e : edge R x y := Classical.byContradiction fun z => v fun e => (z e).elim
    obtain ⟨_,hy,j,r,hj,hp,q⟩ := (s.2 _ _).mp e
    obtain ⟨n,hn,f⟩ := cl y hy (fun r => v (fun _ => r))
    obtain ⟨m,hm,o⟩ := common_window s hn
    refine ⟨_,hm,?_⟩
    intro z hz r' zK
    obtain ⟨w,hw,l'⟩ := (Graph.typed (B:=fun r => Bijection r ωₘ ωₘ) s.1 hp).2.inj.pull z
    exact f _ hw (covers_agree o hp q l' r')
      (((k _).mp zK).2 _ ((s.2 _ _).mpr ⟨hz,hw,_,_,hj,hp,l'⟩))
  obtain ⟨n,hn,f⟩ := cl _ hx l
  exact ⟨_,hn,fun _ hz d e => f _ hz d ((k _).mp e).1⟩

theorem moved_cost (s : Moves p R) (k : edge p i r)
    (b : OuterAbove ωₘ (fun x => ¬ x ∈ₘ G) (num 1) n) :
    OuterAbove ωₘ (fun x => ∃ y, Tape y ∧ Pull r x y ∧ ¬y ∈ₘ G) (num 1) n := by
  obtain ⟨U,u,l,w⟩ := b
  have q := (Graph.typed (B:=fun r => Bijection r ωₘ ωₘ) s.1 k).2
  obtain ⟨V,v,t⟩ := q.transport_open u
  refine ⟨_,v,?_,q.transport_bound t w⟩
  rintro x hx ⟨y,hy,e,d⟩
  exact (t.2 y x hy hx e).mp (l _ hy d)
end
end InvariantsUniversality.Internal884.Column

/-! ## Cancel -/

namespace InvariantsUniversality.Internal884.Column
open ZF
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
noncomputable section

variable {A B C D F U V W X Y Z r s x y z : M}

/-- An internal injection into a subset of a Kuratowski finite set
from the whole set forces the subset to be all of it. -/
theorem onto_subset (k : KFin X) (s : Sub Y X) (h : Embeds X Y) : X = Y := by
  obtain ⟨f,hf,t⟩ := h
  have u : MapOn f X X := by
    refine ⟨?_,hf.2⟩
    intro p hp
    obtain ⟨i,j,a,b,c⟩ := hf.1 _ hp
    exact ⟨_,_,a,s _ b,c⟩
  refine sub_antisymm ?_ s
  intro y hy
  obtain ⟨_,w⟩ := k.dedekind f u t y hy
  exact (hf.val w).2

theorem compare_finite (k : KFin X) (Y : M) : Embeds X Y ∨ Embeds Y X := by
  refine kfin_ind k (fun A => Embeds A Y ∨ Embeds Y A) (by iu884_formula)
    (.inl (emb_empty _)) ?_
  intro A i B _ _ e ih
  have s : Sub A B := fun _ h => (e _).mpr (.inl h)
  rcases ih with ⟨f,t,l⟩|v
  · by_cases p : i ∈ₘ A
    · have a : B = A := ZF.ext fun x => (e x).trans
        (or_iff_left_of_imp fun q => q.symm ▸ p)
      rw [a]
      exact .inl ⟨f,t,l⟩
    by_cases q : ∀ y, y ∈ₘ Y → ∃ x, edge f x y
    · have a : Bijection f A Y := ⟨t,l,q⟩
      exact .inr (a.emb_rev.trans (sub_emb s))
    obtain ⟨y,a⟩ := not_forall.mp q
    have hy : y ∈ₘ Y := Classical.byContradiction fun b => a fun c => (b c).elim
    let g := insertM (op i y) f
    have law (j z : M) : edge g j z ↔ edge f j z ∨ j = i ∧ z = y := by
      rw [edge_iff,add_spec,edge_iff]
      exact or_congr Iff.rfl ⟨op_inj,by rintro ⟨rfl,rfl⟩;rfl⟩
    left
    refine ⟨g,⟨?_,?_,?_⟩,?_⟩
    · intro r hr
      rcases (add_spec _ _ _).mp hr with h|rfl
      · obtain ⟨x,z,b,c,u⟩ := t.1 _ h
        exact ⟨_,_,s _ b,c,u⟩
      · exact ⟨_,_,(e i).mpr (.inr rfl),hy,op_spec.mpr rfl⟩
    · intro x hx
      rcases (e _).mp hx with b|rfl
      · obtain ⟨z,u⟩ := t.2.1 _ b
        exact ⟨_,(law _ _).mpr (.inl u)⟩
      · exact ⟨_,(law _ _).mpr (.inr ⟨rfl,rfl⟩)⟩
    · intro x u v b c
      rcases (law _ _).mp b with w|⟨rfl,rfl⟩ <;> rcases (law _ _).mp c with z|⟨o,rfl⟩
      · exact t.2.2 _ _ _ w z
      · exact (p (o ▸ (t.val w).1)).elim
      · exact (p (t.val z).1).elim
      · rfl
    · intro x u v b c
      rcases (law _ _).mp b with w|⟨rfl,rfl⟩ <;> rcases (law _ _).mp c with z|⟨rfl,o⟩
      · exact l _ _ _ w z
      · exact (a fun _ => ⟨_,o ▸ w⟩).elim
      · exact (a fun _ => ⟨_,z⟩).elim
      · rfl
  · exact .inr (v.trans (sub_emb s))

theorem cancel_right (k : KFin X) (l : KFin Z) (ne : ∃ z, z ∈ₘ Z)
    (e : Embeds (prod X Z) (prod Y Z)) : Embeds X Y := by
  rcases compare_finite k Y with h|⟨f,h⟩
  · exact h
  have v : Injection f Y X := h
  obtain ⟨P,s,t⟩ := v.image (sub_self Y)
  obtain ⟨g,b⟩ := v.restrict (sub_self Y) t
  have a : Sub (prod P Z) (prod X Z) := by
    intro i hi
    obtain ⟨x,z,hx,hz,rfl⟩ := prod_elim hi
    exact op_mem.mpr ⟨s _ hx,hz⟩
  have d := onto_subset (k.product l) a (e.trans (b.emb.mul (self_emb Z)))
  have r : Sub X P := by
    obtain ⟨z,hz⟩ := ne
    intro x hx
    have h' : op x z ∈ₘ prod X Z := op_mem.mpr ⟨hx,hz⟩
    rw [d] at h'
    exact (op_mem.mp h').1
  exact (sub_emb r).trans b.emb_rev

def Assoc (u v : M) := ∃ x y z a b, IsOP x y a ∧ IsOP a z u ∧ IsOP y z b ∧ IsOP x b v

theorem reassoc (X Y Z : M) : ∃ f, Bijection f (prod (prod X Y) Z) (prod X (prod Y Z)) := by
  have t (u : M) (h : u ∈ₘ prod (prod X Y) Z) : ∃ v, v ∈ₘ prod X (prod Y Z) ∧ Assoc u v := by
    obtain ⟨a,z,ha,hz,rfl⟩ := prod_elim h
    obtain ⟨x,y,hx,hy,rfl⟩ := prod_elim ha
    exact ⟨_,op_mem.mpr ⟨hx,op_mem.mpr ⟨hy,hz⟩⟩,_,_,_,_,_,
      op_spec.mpr rfl,op_spec.mpr rfl,op_spec.mpr rfl,op_spec.mpr rfl⟩
  have u (a : M) (_ : a ∈ₘ prod (prod X Y) Z) (v w : M) (p : Assoc a v) (q : Assoc a w) : v = w := by
    obtain ⟨_,_,_,_,_,i,j,k,l⟩ := p
    obtain ⟨_,_,_,_,_,m,n,o,r⟩ := q
    obtain ⟨rfl,rfl⟩ := op_inj ((op_spec.mp j).symm.trans (op_spec.mp n))
    obtain ⟨rfl,rfl⟩ := op_inj ((op_spec.mp i).symm.trans (op_spec.mp m))
    rw [op_spec.mp l,op_spec.mp r,op_spec.mp k,op_spec.mp o]
  obtain ⟨f,w,e⟩ := graph_of Assoc (by iu884_formula) t u
  refine ⟨_,w,?_,?_⟩
  · intro x y z a b
    obtain ⟨_,_,_,_,_,i,j,k,l⟩ := ((e _ _).mp a).2
    obtain ⟨_,_,_,_,_,m,n,o,r⟩ := ((e _ _).mp b).2
    obtain ⟨rfl,rfl⟩ := op_inj ((op_spec.mp l).symm.trans (op_spec.mp r))
    obtain ⟨rfl,rfl⟩ := op_inj ((op_spec.mp k).symm.trans (op_spec.mp o))
    rw [op_spec.mp j,op_spec.mp n,op_spec.mp i,op_spec.mp m]
  · intro y hy
    obtain ⟨x,b,hx,hb,rfl⟩ := prod_elim hy
    obtain ⟨j,z,hj,hz,rfl⟩ := prod_elim hb
    exact ⟨_,(e _ _).mpr ⟨op_mem.mpr ⟨op_mem.mpr ⟨hx,hj⟩,hz⟩,
      _,_,_,_,_,op_spec.mpr rfl,op_spec.mpr rfl,op_spec.mpr rfl,op_spec.mpr rfl⟩⟩
end
end InvariantsUniversality.Internal884.Column

/-! ## Law -/

namespace InvariantsUniversality.Internal884.Column
open ZF
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
noncomputable section

variable {B D C U m n u v x y s t : M}

def Rest (B n C : M) := ∀ x, x ∈ₘ C ↔ x ∈ₘ n ∧ ¬x ∈ₘ B
def UnionWord (a z : M) := ∃ x y, IsOP x y a ∧ Cup x y z

omit [ZF M] in
theorem union_restriction (r : Rest B n C) (a : Sub s B) (b : Sub t C)
    (k : Cup s t x) : Restricts x B s ∧ Restricts x C t := by
  constructor
  · intro i
    rw [k]
    exact ⟨fun h => ⟨.inl h,a _ h⟩,fun h => h.1.resolve_right
      fun w => ((r i).mp (b _ w)).2 h.2⟩
  · intro i
    rw [k]
    exact ⟨fun h => ⟨.inr h,b _ h⟩,fun h => h.1.resolve_left
      fun w => ((r i).mp h.2).2 (a _ w)⟩

theorem union_inj (r : Rest B n C)
    (a : x ∈ₘ prod (power B) (power C)) (b : y ∈ₘ prod (power B) (power C))
    (p : UnionWord x s) (q : UnionWord y s) : x = y := by
  obtain ⟨_,_,i,k⟩ := p
  obtain ⟨_,_,j,l⟩ := q
  rw [op_spec.mp i] at a ⊢
  rw [op_spec.mp j] at b ⊢
  obtain ⟨u,v⟩ := union_restriction r (power_spec.mp (op_mem.mp a).1)
    (power_spec.mp (op_mem.mp a).2) k
  obtain ⟨w,t⟩ := union_restriction r (power_spec.mp (op_mem.mp b).1)
    (power_spec.mp (op_mem.mp b).2) l
  rw [ZF.ext (fun i => (u i).trans (w i).symm),ZF.ext (fun i => (v i).trans (t i).symm)]

theorem word_product (h : Sub B n) (r : Rest B n C) :
    ∃ g, Bijection g (prod (power B) (power C)) (power n) ∧
      ∀ x y, edge g x y → UnionWord x y := by
  have t (x : M) (hx : x ∈ₘ prod (power B) (power C)) :
      ∃ y, y ∈ₘ power n ∧ UnionWord x y := by
    obtain ⟨s,t,a,b,rfl⟩ := prod_elim hx
    obtain ⟨y,hy,e⟩ := sep n (fun i => i ∈ₘ s ∨ i ∈ₘ t) (by iu884_formula)
    refine ⟨y,power_spec.mpr hy,s,t,op_spec.mpr rfl,?_⟩
    intro i
    constructor
    · exact fun w => (e i (hy _ w)).mp w
    · intro w
      refine (e i ?_).mpr w
      rcases w with v|v
      · exact h _ (power_spec.mp a _ v)
      · exact ((r _).mp (power_spec.mp b _ v)).1
  have u (x : M) (_ : x ∈ₘ prod (power B) (power C))
      (a b : M) (k : UnionWord x a) (l : UnionWord x b) : a = b := by
    obtain ⟨_,_,i,p⟩ := k
    obtain ⟨_,_,j,q⟩ := l
    obtain ⟨rfl,rfl⟩ := op_inj ((op_spec.mp i).symm.trans (op_spec.mp j))
    exact ZF.ext fun i => (p _).trans (q _).symm
  obtain ⟨g,w,e⟩ := graph_of UnionWord (by iu884_formula) t u
  refine ⟨g,⟨w,fun _ _ _ a b => union_inj r (w.val a).1 (w.val b).1
    ((e _ _).mp a).2 ((e _ _).mp b).2,?_⟩,fun _ _ k => ((e _ _).mp k).2⟩
  intro y hy
  have a : cap y B ∈ₘ power B := power_spec.mpr fun _ v => ((mem_cap _ _ _).mp v).2
  have b : cap y C ∈ₘ power C := power_spec.mpr fun _ v => ((mem_cap _ _ _).mp v).2
  refine ⟨_,(e _ _).mpr ⟨op_mem.mpr ⟨a,b⟩,_,_,op_spec.mpr rfl,?_⟩⟩
  intro i
  rw [mem_cap,mem_cap,r]
  constructor
  · intro w
    by_cases q : i ∈ₘ B
    · exact .inl ⟨w,q⟩
    · exact .inr ⟨w,power_spec.mp hy _ w,q⟩
  · exact fun w => w.elim And.left And.left

/-- Exact fair-coin padding: all unconstrained bits are counted in
both the numerator and denominator, then cancelled inside M. -/
theorem pad_cost (hn : n ∈ₘ ωₘ) (h : Sub B n) (d : Sub D (power B))
    (hv : v ∈ₘ ωₘ) (c : CylinderIn ωₘ B D U)
    (q : ∀ L, Sub L (power n) → CylinderIn ωₘ n L U → WeightLE n L u v) :
    WeightLE B D u v := by
  obtain ⟨C,r⟩ := separation n (fun i => ¬i ∈ₘ B) (by iu884_formula)
  obtain ⟨g,w,e⟩ := word_product h r
  have a : Sub (prod D (power C)) (prod (power B) (power C)) := by
    intro i hi
    obtain ⟨x,y,hx,hy,rfl⟩ := prod_elim hi
    exact op_mem.mpr ⟨d _ hx,hy⟩
  obtain ⟨L,s,t⟩ := w.inj.image a
  obtain ⟨f,b⟩ := w.inj.restrict a t
  have p : CylinderIn ωₘ n L U := by
    rintro z hz ⟨l,hl,hr⟩
    obtain ⟨i,hi,j⟩ := (t _).mp hl
    obtain ⟨x,y,hx,hy,rfl⟩ := prod_elim hi
    obtain ⟨_,_,o,k⟩ := e _ _ j
    obtain ⟨rfl,rfl⟩ := op_inj (op_spec.mp o)
    have m := (union_restriction r (power_spec.mp (d _ hx)) (power_spec.mp hy) k).1
    refine c z hz ⟨x,hx,?_⟩
    intro i
    rw [m,hr]
    exact and_congr_left fun hi => and_iff_left (h i hi)
  have kc := (k_subset (k_nat _ hn) (fun i hi => ((r i).mp hi).1 : Sub C n)).power
  have kd := k_subset (k_subset (k_nat _ hn) h).power d
  obtain ⟨_,l⟩ := reassoc v D (power C)
  obtain ⟨_,o⟩ := reassoc u (power B) (power C)
  refine cancel_right ((k_nat _ hv).product kd) kc ⟨∅ₘ,power_spec.mpr (empty_sub _)⟩ ?_
  exact l.emb.trans (((self_emb v).mul b.emb).trans ((q L s p).trans
    (((self_emb u).mul w.emb_rev).trans o.emb_rev)))

def PrefixCost (U u v : M) :=
  ∀ n D, n ∈ₘ ωₘ → Sub D (power n) → CylinderIn ωₘ n D U → WeightLE n D u v

theorem prefix_cost_iff (hv : v ∈ₘ ωₘ) :
    OpenBound ωₘ U u v ↔ PrefixCost U u v := by
  constructor
  · exact fun a n D h => a _ _ (nat_sub _ h) (ordinal_finite h)
  · intro a B D hb l d c
    obtain ⟨n,hn,k⟩ := bounded_bits l hb
    exact pad_cost hn k d hv c (fun L => a n L hn)

def PrefixOpen (U : M) := Sub U (power ωₘ) ∧
  ∀ x, x ∈ₘ U → ∃ n, n ∈ₘ ωₘ ∧ Forced n x U

theorem prefix_open_iff : OpenBits ωₘ U ↔ PrefixOpen U := by
  refine ⟨fun a => ⟨a.1,fun _ k => a.prefix k⟩,fun a => ⟨a.1,?_⟩⟩
  intro x hx
  obtain ⟨n,hn,t⟩ := a.2 x hx
  refine ⟨_,_,nat_sub _ hn,ordinal_finite hn,mem_cap x n,?_⟩
  intro y hy e
  apply t _ hy
  intro i hi
  have r := (mem_cap x n i).symm.trans (e i)
  rwa [and_iff_left hi,and_iff_left hi] at r

/-- At every internal depth count all prefix cylinders that are
already contained in U. -/
def PrefixCut (U u v : M) :=
  ∀ n, n ∈ₘ ωₘ → ∃ D, (∀ x, x ∈ₘ D ↔ x ∈ₘ power n ∧ Forced n x U) ∧
    Embeds (prod v D) (prod u (power n))

theorem forced_iff (hv : v ∈ₘ ωₘ) : OpenBound ωₘ U u v ↔ PrefixCut U u v := by
  rw [prefix_cost_iff hv]
  constructor
  · intro p n hn
    obtain ⟨D,e⟩ := separation (power n) (fun x => Forced n x U) (by iu884_formula)
    refine ⟨D,e,p n D hn (fun _ t => ((e _).mp t).1) ?_⟩
    rintro x hx ⟨r,hr,t⟩
    apply ((e _).mp hr).2 _ hx
    intro i hi
    rw [t,and_iff_left hi]
  · intro p n D hn h w
    obtain ⟨L,e,b⟩ := p n hn
    have s : Sub D L := by
      intro x hx
      refine (e _).mpr ⟨h _ hx,?_⟩
      intro y hy a
      refine w y hy ⟨x,hx,?_⟩
      intro i
      constructor
      · intro k
        have hi := power_spec.mp (h _ hx) _ k
        exact ⟨(a _ hi).mp k,hi⟩
      · exact fun k => (a _ k.2).mpr k.1
    exact ((self_emb _).mul (sub_emb s)).trans b

theorem null_iff_prefix (P : M → Prop) :
    FairNull ωₘ P ↔ ∀ v, v ∈ₘ ωₘ → ∃ U, PrefixOpen U ∧
      (∀ x, Tape x → P x → x ∈ₘ U) ∧ PrefixCut U (num 1) v := by
  constructor
  · intro h v hv
    obtain ⟨U,k,l,r⟩ := h v hv
    exact ⟨U,prefix_open_iff.mp k,l,(forced_iff hv).mp r⟩
  · intro h v hv
    obtain ⟨U,k,l,r⟩ := h v hv
    exact ⟨U,prefix_open_iff.mpr k,l,(forced_iff hv).mpr r⟩
end
end InvariantsUniversality.Internal884.Column

/-! ## Add -/

namespace InvariantsUniversality.Internal884.Column
open ZF
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
noncomputable section

variable {U V W X Y A B D Z k q n : M}

theorem bounded_kfin (l : KFin X) (b : Tape X) : ∃ n, n ∈ₘ ωₘ ∧ Sub X n := by
  refine kfin_ind l (fun x => ∃ n, n ∈ₘ ωₘ ∧ Sub x n) (by iu884_formula)
    ⟨_,zero_nat,empty_sub _⟩ ?_
  rintro a x c _ hx u ⟨n,hn,s⟩
  obtain ⟨j,t,v,w⟩ := common_bound hn (next_nat (b _ hx))
  refine ⟨_,t,?_⟩
  intro y hy
  rcases (u _).mp hy with e|rfl
  · exact v _ (s _ e)
  · exact w _ (successor_mem _)

theorem twice_cost (hk : k ∈ₘ ωₘ) :
    ∃ q, q ∈ₘ ωₘ ∧ Sub k q ∧ Embeds (prod k (num 2)) q := by
  obtain ⟨g,h⟩ := grid_embedding (nat_sub _ hk)
  have w : Injection g (prod k ωₘ) ωₘ := h
  have t : Sub (prod k (num 2)) (prod k ωₘ) := by
    intro x hx
    obtain ⟨_,_,a,b,rfl⟩ := prod_elim hx
    exact op_mem.mpr ⟨a,nat_sub _ (num_nat _) _ b⟩
  obtain ⟨S,s,v⟩ := w.image t
  obtain ⟨f,r⟩ := w.restrict t v
  have e : Image f (prod k (num 2)) S := by
    intro y
    constructor
    · intro hy
      obtain ⟨x,o⟩ := r.2.2 _ hy
      exact ⟨_,(r.1.val o).1,o⟩
    · rintro ⟨_,_,o⟩
      exact (r.1.val o).2
  obtain ⟨n,hn,d⟩ := bounded_kfin (((k_nat _ hk).product (k_nat _ (num_nat 2))).image r.1 e) s
  obtain ⟨j,hj,a,b⟩ := common_bound hk hn
  exact ⟨_,hj,a,r.emb.trans (sub_emb (sub_trans d b))⟩

def SwapLast (a b : M) := ∃ i j k u v, IsOP i j u ∧ IsOP u k a ∧ IsOP i k v ∧ IsOP v j b

theorem swap_last (X Y Z : M) : Embeds (prod (prod X Y) Z) (prod (prod X Z) Y) := by
  have t (x : M) (hx : x ∈ₘ prod (prod X Y) Z) :
      ∃ y, y ∈ₘ prod (prod X Z) Y ∧ SwapLast x y := by
    obtain ⟨u,k,a,b,rfl⟩ := prod_elim hx
    obtain ⟨i,j,c,d,rfl⟩ := prod_elim a
    exact ⟨_,op_mem.mpr ⟨op_mem.mpr ⟨c,b⟩,d⟩,_,_,_,_,_,
      op_spec.mpr rfl,op_spec.mpr rfl,op_spec.mpr rfl,op_spec.mpr rfl⟩
  have u (x y z : M) (p : SwapLast x y) (q : SwapLast x z) : y = z := by
    obtain ⟨_,_,_,_,_,i,j,k,l⟩ := p
    obtain ⟨_,_,_,_,_,m,n,o,r⟩ := q
    obtain ⟨rfl,rfl⟩ := op_inj ((op_spec.mp j).symm.trans (op_spec.mp n))
    obtain ⟨rfl,rfl⟩ := op_inj ((op_spec.mp i).symm.trans (op_spec.mp m))
    rw [op_spec.mp l,op_spec.mp r,op_spec.mp k,op_spec.mp o]
  have flip (x y : M) (p : SwapLast x y) : SwapLast y x := by
    obtain ⟨_,_,_,_,_,i,j,k,l⟩ := p
    exact ⟨_,_,_,_,_,k,l,i,j⟩
  obtain ⟨f,w,e⟩ := graph_of SwapLast (by iu884_formula) t (fun i _ => u i)
  exact ⟨_,w,fun _ _ _ a b => u _ _ _ (flip _ _ ((e _ _).mp a).2)
    (flip _ _ ((e _ _).mp b).2)⟩

theorem two_to_prod (Z : M) : Embeds (tagged Z Z) (prod Z (num 2)) := by
  let P := fun (x y : M) => ∃ i j, IsOP i j x ∧ IsOP j i y
  have t (x : M) (hx : x ∈ₘ tagged Z Z) : ∃ y, y ∈ₘ prod Z (num 2) ∧ P x y := by
    rcases tag_cases.mp hx with ⟨y,a,rfl⟩|⟨y,a,rfl⟩
    · exact ⟨_,op_mem.mpr ⟨a,num_lt (by decide : 0 < 2)⟩,_,_,op_spec.mpr rfl,op_spec.mpr rfl⟩
    · exact ⟨_,op_mem.mpr ⟨a,num_lt (by decide : 1 < 2)⟩,_,_,op_spec.mpr rfl,op_spec.mpr rfl⟩
  have u (x y z : M) (p : P x y) (q : P x z) : y = z := by
    obtain ⟨_,_,a,b⟩ := p
    obtain ⟨_,_,c,d⟩ := q
    obtain ⟨rfl,rfl⟩ := op_inj ((op_spec.mp a).symm.trans (op_spec.mp c))
    exact (op_spec.mp b).trans (op_spec.mp d).symm
  have flip (x y : M) (p : P x y) : P y x := by
    obtain ⟨_,_,a,b⟩ := p
    exact ⟨_,_,b,a⟩
  obtain ⟨f,w,e⟩ := graph_of P (by iu884_formula) t (fun i _ => u i)
  exact ⟨_,w,fun _ _ _ a b => u _ _ _ (flip _ _ ((e _ _).mp a).2)
    (flip _ _ ((e _ _).mp b).2)⟩

theorem two_cost (hk : k ∈ₘ ωₘ) (e : Embeds (prod k (num 2)) q) (d : KFin D)
    (a : Embeds (prod q A) Z) (b : Embeds (prod q B) Z)
    (l : ∀ x, x ∈ₘ D → x ∈ₘ A ∨ x ∈ₘ B) : Embeds (prod k D) Z := by
  have t (Y : M) (w : Embeds (prod q Y) Z) : Embeds (prod (prod k Y) (num 2)) Z :=
    (swap_last _ _ _).trans ((e.mul (self_emb _)).trans w)
  refine cancel_right ((k_nat _ hk).product d) (k_nat _ (num_nat 2))
    ⟨_,num_lt (by decide : 0 < 2)⟩ (Embeds.trans (two_bound ?_ (t _ a) (t _ b)) (two_to_prod _))
  intro x hx
  obtain ⟨u,y,h,hy,rfl⟩ := prod_elim hx
  obtain ⟨i,j,hi,hj,rfl⟩ := prod_elim h
  exact (l _ hj).imp (fun v => op_mem.mpr ⟨op_mem.mpr ⟨hi,v⟩,hy⟩)
    (fun v => op_mem.mpr ⟨op_mem.mpr ⟨hi,v⟩,hy⟩)
end
end InvariantsUniversality.Internal884.Column

/-! ## Unions -/

namespace InvariantsUniversality.Internal884.Column
open ZF
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
noncomputable section

variable {U V W X Y A B D Z k q n p R h G E codes : M}

theorem union_prefix (hk : k ∈ₘ ωₘ) (hq : q ∈ₘ ωₘ) (e : Embeds (prod k (num 2)) q)
    (u : OpenBits ωₘ U) (v : OpenBits ωₘ V) (a : OpenBound ωₘ U (num 1) q)
    (b : OpenBound ωₘ V (num 1) q) (s : Cup U V W) : OpenBound ωₘ W (num 1) k := by
  rw [prefix_cost_iff hk]
  intro m D hm d t
  obtain ⟨F,o,r⟩ := prefix_open (Cyl m D) (by iu884_formula)
    (cylinder_closed (nat_sub _ hm) (ordinal_finite hm))
  have cover (x : M) (hx : Tape x) : x ∈ₘ U ∨ x ∈ₘ V ∨ x ∈ₘ F := by
    by_cases l : Cyl m D x
    · exact or_assoc.mp (.inl ((s _).mp (t _ hx l)))
    · exact .inr (.inr ((r x hx).mpr l))
  obtain ⟨i,hi,g⟩ := finite_subcover u v o cover
  obtain ⟨j,hj,mj,ij⟩ := common_bound hm hi
  obtain ⟨C,c⟩ := separation (power ωₘ) (Cyl m D) (by iu884_formula)
  refine pad_cost hj mj d hk (U:=C) (fun _ hx l => (c _).mpr ⟨power_spec.mpr hx,l⟩) ?_
  intro L l w
  obtain ⟨P,hP,y⟩ := (forced_iff hq).mp a j hj
  obtain ⟨Q,hQ,z⟩ := (forced_iff hq).mp b j hj
  refine two_cost hk e (k_subset (k_nat _ hj).power l) y z ?_
  intro x hx
  have px := power_spec.mp (l _ hx)
  have tx : Tape x := sub_trans px (nat_sub _ hj)
  rcases g _ tx with h|h|h
  · exact .inl ((hP _).mpr ⟨l _ hx,fun _ hy k => h _ hy (k.mono ij)⟩)
  · exact .inr ((hQ _).mpr ⟨l _ hx,fun _ hy k => h _ hy (k.mono ij)⟩)
  · have a' : x ∈ₘ C := w x tx ⟨x,hx,fun y =>
      ⟨fun v => ⟨v,px y v⟩,And.left⟩⟩
    exact ((r _ tx).mp (h _ tx (fun _ _ => Iff.rfl)) ((c _).mp a').2).elim

theorem outer_union {P Q : M → Prop} (hk : k ∈ₘ ωₘ) (hq : q ∈ₘ ωₘ)
    (e : Embeds (prod k (num 2)) q)
    (a : OuterAbove ωₘ P (num 1) q) (b : OuterAbove ωₘ Q (num 1) q) :
    OuterAbove ωₘ (fun x => P x ∨ Q x) (num 1) k := by
  obtain ⟨U,u,s,r⟩ := a
  obtain ⟨V,v,t,l⟩ := b
  obtain ⟨W,y,w⟩ := sep (power ωₘ) (fun x => x ∈ₘ U ∨ x ∈ₘ V) (by iu884_formula)
  have c : Cup U V W := by
    intro x
    exact ⟨fun g => (w x (y _ g)).mp g,fun g =>
      (w x (g.elim (u.1 x) (v.1 x))).mpr g⟩
  refine ⟨W,prefix_open_iff.mpr ⟨y,?_⟩,fun x hx m =>
    (c _).mpr (m.imp (s _ hx) (t _ hx)),union_prefix hk hq e u v r l c⟩
  intro x hx
  rcases (c x).mp hx with m|m
  · obtain ⟨n,hn,q⟩ := u.prefix m
    exact ⟨_,hn,fun _ a b => (c _).mpr (.inl (q _ a b))⟩
  · obtain ⟨n,hn,q⟩ := v.prefix m
    exact ⟨_,hn,fun _ a b => (c _).mpr (.inr (q _ a b))⟩

theorem outer_down {P : M → Prop} (b : OuterAbove ωₘ P (num 1) q)
    (t : Sub k q) : OuterAbove ωₘ P (num 1) k := by
  obtain ⟨U,u,a,e⟩ := b
  exact ⟨_,u,a,fun _ D l m f w => ((sub_emb t).mul (self_emb D)).trans (e _ _ l m f w)⟩

def Failure (p G l z : M) :=
  ¬ z ∈ₘ G ∨ ∃ j r y, j ∈ₘ l ∧ edge p j r ∧ Tape y ∧ Pull r z y ∧ ¬y ∈ₘ G

theorem finite_union_cost (s : Moves p R) (n : ℕ) (hk : k ∈ₘ ωₘ) :
    ∃ q, q ∈ₘ ωₘ ∧ Sub k q ∧ ∀ G,
      OuterAbove ωₘ (fun z => ¬z ∈ₘ G) (num 1) q →
      OuterAbove ωₘ (Failure p G (num n)) (num 1) k := by
  induction n generalizing k with
  | zero =>
    refine ⟨_,hk,sub_self _,?_⟩
    rintro G ⟨U,u,v,l⟩
    refine ⟨_,u,?_,l⟩
    rintro x hx (q|⟨_,_,_,t,_⟩)
    · exact v _ hx q
    · exact (zero _ t).elim
  | succ n ih =>
    obtain ⟨a,ha,t,e⟩ := twice_cost hk
    obtain ⟨b,hb,g,w⟩ := ih ha
    refine ⟨_,hb,sub_trans t g,?_⟩
    intro G q
    have last : OuterAbove ωₘ (fun x => ∃ r y, edge p (num n) r ∧ Tape y ∧
        Pull r x y ∧ ¬y ∈ₘ G) (num 1) a := by
      by_cases l : ∃ r, edge p (num n) r
      · obtain ⟨r,v⟩ := l
        obtain ⟨U,u,m,d⟩ := moved_cost s v (outer_down q g)
        refine ⟨_,u,?_,d⟩
        rintro x hx ⟨r',y,v',k⟩
        obtain rfl := s.1.2.2 _ _ _ v v'
        exact m _ hx ⟨_,k⟩
      · obtain ⟨U,u,_,d⟩ := outer_down q g
        refine ⟨_,u,?_,d⟩
        rintro x hx ⟨r,y,v,_⟩
        exact (l ⟨_,v⟩).elim
    obtain ⟨U,u,m,d⟩ := outer_union hk ha e (w G q) last
    refine ⟨_,u,?_,d⟩
    rintro x hx (o|⟨j,r,y,v,l,z⟩)
    · exact m _ hx (.inl (.inl o))
    rcases (mem_succ _ _).mp v with b|rfl
    · exact m _ hx (.inl (.inr ⟨_,_,_,b,l,z⟩))
    · exact m _ hx (.inr ⟨_,_,l,z⟩)

theorem simultaneous_cost (s : Moves p R) (a : Readout h codes)
    (b : Sub E (power ωₘ)) (hk : k ∈ₘ ωₘ) :
    ∃ q, q ∈ₘ ωₘ ∧ Sub k q ∧ ∀ G, Sub G E → PrefixClosed (fun x => x ∈ₘ G) →
      CodesContinuous codes G → OuterAbove ωₘ (fun z => ¬z ∈ₘ G) (num 1) q →
      ∃ K, Good h E R G K ∧ OuterAbove ωₘ (fun z => ¬z ∈ₘ K) (num 1) k := by
  obtain ⟨q,hq,t,w⟩ := finite_union_cost s 64 hk
  refine ⟨_,hq,t,?_⟩
  intro G g cl ct u
  obtain ⟨K,v,l⟩ := closed_core a b s g cl ct
  obtain ⟨U,o,f,d⟩ := w G u
  refine ⟨_,v,_,o,?_,d⟩
  intro x hx n
  apply f x hx
  by_cases y : x ∈ₘ G
  · right
    have z : ¬∀ i, edge R x i → i ∈ₘ G := fun h => n ((l x).mpr ⟨y,h⟩)
    obtain ⟨i,c⟩ := not_forall.mp z
    have e : edge R x i := Classical.byContradiction fun r => c fun t => (r t).elim
    obtain ⟨_,hi,j,r,hj,v',k'⟩ := (s.2 _ _).mp e
    exact ⟨_,_,_,hj,v',hi,k',fun p => c (fun _ => p)⟩
  · exact .inl y
end
end InvariantsUniversality.Internal884.Column

/-! ## Bounds -/

namespace InvariantsUniversality.Internal884.Column
open ZF
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
noncomputable section

variable {I f p R h G E S c T D K k q A g B n m i j l r : M}

def Bad (g A j x : M) := ∃ a y, IsOP j x a ∧ edge g a y ∧ Diff A x y

theorem bad_cover (u : Moves p R) (v : Covers p m n) (a : FiniteAction p n g)
    (e : edge p j r) (b : ∀ x, x ∈ₘ A ↔ x ∈ₘ power n ∧ Cyl m D x)
    (inv : ∀ x y, x ∈ₘ K → y ∈ₘ K → edge R x y → (Cyl m D x ↔ Cyl m D y))
    {z : M} (hz : Tape z) (d : Bad g A j (cap z n)) :
    ¬ z ∈ₘ K ∨ ∃ y, Tape y ∧ Pull r z y ∧ ¬ y ∈ₘ K := by
  obtain ⟨x,y,o,t,h⟩ := d
  rw [op_spec.mp o] at t
  obtain ⟨hj,w⟩ := Graph.typed (B:=fun r => Bijection r ωₘ ωₘ) u.1 e
  obtain ⟨s,hs,zs⟩ := w.inj.pull z
  obtain ⟨y',_,yy⟩ := w.inj.pull (cap z n)
  have cn (x : M) : cap x n ∈ₘ power n := power_spec.mpr fun _ l => ((mem_cap _ _ _).mp l).2
  obtain rfl := a.1.2.2 _ _ _ t (a.2 _ _ _ _ e (cn _) yy)
  by_cases k : z ∈ₘ K
  · refine .inr ⟨_,hs,zs,?_⟩
    intro l
    apply h
    rw [b,b,and_iff_right (cn _),and_iff_right (cn _)]
    have eq := inv _ _ k l ((u.2 _ _).mpr ⟨hz,hs,j,r,hj,e,zs⟩)
    exact (cyl_same ((cap_agree z n).mono v.1)).symm.trans
      (eq.trans (cyl_same (exact_read u v a e zs t)))
  · exact .inl k

/-- The exceptional word count is bounded uniformly in the cylinder,
the arity, and the letter. Each violation costs one of two bad inputs. -/
theorem bad_weight (u : Moves p R) (hn : n ∈ₘ ωₘ) (v : Covers p m n)
    (a : FiniteAction p n g) (e : edge p j r)
    (b : ∀ x, x ∈ₘ A ↔ x ∈ₘ power n ∧ Cyl m D x)
    (inv : ∀ x y, x ∈ₘ K → y ∈ₘ K → edge R x y → (Cyl m D x ↔ Cyl m D y))
    (hk : k ∈ₘ ωₘ) (hq : q ∈ₘ ωₘ) (l : Embeds (prod k (num 2)) q)
    (d : OuterAbove ωₘ (fun z => ¬z ∈ₘ K) (num 1) q) :
    ∃ W, (∀ x, x ∈ₘ W ↔ x ∈ₘ power n ∧ Bad g A j x) ∧
      Embeds (prod k W) (power n) := by
  obtain ⟨U,_,t,z⟩ := outer_union hk hq l d (moved_cost u e d)
  obtain ⟨W,w⟩ := separation (power n) (Bad g A j) (by iu884_formula)
  refine ⟨W,w,(z n W (nat_sub _ hn) (ordinal_finite hn)
    (fun _ h => ((w _).mp h).1) ?_).trans (unit_left _)⟩
  rintro x hx ⟨y,hy,v'⟩
  have ey : y = cap x n := ZF.ext fun i => (v' i).trans (mem_cap _ _ _).symm
  rw [ey] at hy
  exact t _ hx (bad_cover u v a e b inv hx ((w _).mp hy).2)

def Negative (sign x : M) := ∃ B A j i, Packet x B A j i ∧ A ∈ₘ sign

theorem signed_column_count (hf : Bijection f (prod I ωₘ) ωₘ) (h : Columns f p R)
    (s : Family S) (m : MapOn c S ωₘ) (sign : M) :
    ∃ T D C P N, Tokens S c p T ∧ SquareSum S c D ∧
      (∀ x, x ∈ₘ C ↔ x ∈ₘ T ∧ Negative sign x) ∧
      Squares T C False P ∧ Squares T C True N ∧ KFin P ∧ KFin N ∧
      Embeds P (tagged (Budget D) N) := by
  obtain ⟨T,D,W,t,d,w,_,_,kw,e⟩ := internal_column_contraction hf h s m
  obtain ⟨C,z⟩ := separation T (Negative sign) (by iu884_formula)
  obtain ⟨P,u⟩ := squares_set T C False
  obtain ⟨N,v⟩ := squares_set T C True
  have sub {b : Prop} {X : M} (o : Squares T C b X) : Sub X W := by
    intro i hi
    obtain ⟨_,_,a,g,l,q,_⟩ := (o _).mp hi
    exact (w _).mpr ⟨_,_,a,g,l,q⟩
  refine ⟨_,_,_,_,_,t,d,z,u,v,k_subset kw (sub u),k_subset kw (sub v),
    ((sub_emb (sub u)).trans e).trans ?_⟩
  have rule (x : M) (hx : x ∈ₘ Budget D) :
      ∃ y, y ∈ₘ tagged (Budget D) N ∧ IsOP ∅ₘ x y :=
    ⟨_,tag_cases.mpr (.inl ⟨_,hx,rfl⟩),op_spec.mpr rfl⟩
  obtain ⟨g,mg,q⟩ := graph_of (IsOP ∅ₘ) (by iu884_formula) rule
    (fun _ _ _ _ a b => (op_spec.mp a).trans (op_spec.mp b).symm)
  exact ⟨g,mg,fun _ _ _ a b =>
    (op_inj ((op_spec.mp ((q _ _).mp a).2).symm.trans (op_spec.mp ((q _ _).mp b).2))).2⟩
end
end InvariantsUniversality.Internal884.Column

/-! ## Arity -/

namespace InvariantsUniversality.Internal884.Column
open ZF
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
noncomputable section

variable {A B X Y : M}

theorem finite_iff : KFin A ↔ FiniteM A := by
  refine ⟨?_,finite_kfin⟩
  intro k
  refine kfin_ind k FiniteM (by iu884_formula) (ordinal_finite zero_nat) ?_
  rintro s x t _ _ e ⟨n,g,hn,hg⟩
  by_cases q : x ∈ₘ s
  · have v : t = s := ZF.ext fun i => (e i).trans (or_iff_left_of_imp fun b => b.symm ▸ q)
    rw [v]
    exact ⟨n,g,hn,hg⟩
  let P := fun i y => edge g i y ∨ (i = n ∧ y = x)
  have total (i : M) (hi : i ∈ₘ succ n) : ∃ y, y ∈ₘ t ∧ P i y := by
    rcases (mem_succ _ _).mp hi with l|rfl
    · obtain ⟨y,v⟩ := hg.1.2.1 _ l
      exact ⟨_,(e _).mpr (.inl (hg.1.val v).2),.inl v⟩
    · exact ⟨_,(e _).mpr (.inr rfl),.inr ⟨rfl,rfl⟩⟩
  have u (i : M) (_ : i ∈ₘ succ n) (a b : M) (l : P i a) (p : P i b) : a = b := by
    rcases l with v|⟨rfl,rfl⟩ <;> rcases p with w|⟨d,rfl⟩
    · exact hg.1.2.2 _ _ _ v w
    · exact (mem_irrefl _ (show i ∈ₘ i from d.symm ▸ (hg.1.val v).1)).elim
    · exact (mem_irrefl _ (hg.1.val w).1).elim
    · rfl
  obtain ⟨f,h,w⟩ := graph_of P (by iu884_formula) total u
  refine ⟨_,f,next_nat hn,h,?_,?_⟩
  · intro i j y l p
    rcases ((w _ _).mp l).2 with a|⟨rfl,rfl⟩ <;> rcases ((w _ _).mp p).2 with b|⟨rfl,d⟩
    · exact hg.2.1 _ _ _ a b
    · exact (q (d ▸ (hg.1.val a).2)).elim
    · exact (q (hg.1.val b).2).elim
    · rfl
  · intro y hy
    rcases (e _).mp hy with s|rfl
    · obtain ⟨j,v⟩ := hg.2.2 _ s
      exact ⟨_,(w _ _).mpr ⟨(mem_succ _ _).mpr (.inl (hg.1.val v).1),.inl v⟩⟩
    · exact ⟨_,(w _ _).mpr ⟨successor_mem _,.inr ⟨rfl,rfl⟩⟩⟩

def NextMember (A x y : M) := y ∈ₘ A ∧ x ∈ₘ y ∧ ∀ z, z ∈ₘ y → z ∈ₘ A → ¬x ∈ₘ z

theorem unbounded_emb (ha : Tape A) (h : ¬KFin A) : Embeds ωₘ A := by
  have ht (x : M) (hx : x ∈ₘ ωₘ) : ∃ y, y ∈ₘ ωₘ ∧ NextMember A x y := by
    obtain ⟨B,w⟩ := separation A (fun y => x ∈ₘ y) (by iu884_formula)
    have ne : B ≠ ∅ₘ := by
      intro e
      apply h
      refine k_subset (k_nat _ (next_nat hx)) ?_
      intro y hy
      rcases nat_compare _ (ha _ hy) _ hx with l|l|l
      · exact (mem_succ _ _).mpr (.inl l)
      · exact (mem_succ _ _).mpr (.inr l)
      · exact (zero _ (e ▸ ((w _).mpr ⟨hy,l⟩))).elim
    obtain ⟨y,z,t⟩ := foundation _ ne
    obtain ⟨l,p⟩ := (w _).mp z
    exact ⟨_,ha _ l,l,p,fun _ a b c => t _ a ((w _).mpr ⟨b,c⟩)⟩
  have hu (x : M) (_ : x ∈ₘ ωₘ) (y z : M) (a : NextMember A x y) (b : NextMember A x z) :
      y = z := by
    rcases nat_compare _ (ha _ a.1) _ (ha _ b.1) with l|l|l
    · exact (b.2.2 _ l a.1 a.2.1).elim
    · exact l
    · exact (a.2.2 _ l b.1 b.2.1).elim
  obtain ⟨g,hg,t⟩ := graph_of (NextMember A) (by iu884_formula) ht hu
  obtain ⟨x,hx,a⟩ := ht _ zero_nat
  obtain ⟨f,v⟩ := iter_exists hx hg
  have inc : ∀ i, i ∈ₘ ωₘ → ∀ y, edge f i y → y ∈ₘ A ∧
      ∀ j z, j ∈ₘ i → edge f j z → z ∈ₘ y := by
    refine omega_induction (fun i => ∀ y, edge f i y → y ∈ₘ A ∧
      ∀ j z, j ∈ₘ i → edge f j z → z ∈ₘ y) (by iu884_formula) ?_ ?_
    · intro y hy
      rw [v.1.2.2 _ _ _ hy v.2.1]
      exact ⟨a.1,fun _ _ e => (zero _ e).elim⟩
    intro i hi ih y hy
    obtain ⟨z,hz⟩ := v.1.2.1 _ hi
    obtain ⟨b,q⟩ := hg.2.1 _ (v.1.val hz).2
    obtain ⟨k,l,_⟩ := ((t _ _).mp q).2
    rw [v.1.2.2 _ _ _ hy (v.next hi hz q)]
    refine ⟨k,?_⟩
    intro j w e d
    rcases (mem_succ _ _).mp e with s|rfl
    · exact nat_trans _ (ha _ k) _ l _ ((ih _ hz).2 _ _ s d)
    · rw [v.1.2.2 _ _ _ d hz]
      exact l
  refine ⟨f,⟨?_,v.1.2⟩,?_⟩
  · intro p hp
    obtain ⟨i,y,l,_,q⟩ := v.1.1 _ hp
    exact ⟨_,_,l,(inc _ l y ⟨p,hp,q⟩).1,q⟩
  · intro i j z p q
    have l := (v.1.val p).1
    have k := (v.1.val q).1
    rcases nat_compare _ l _ k with u|u|u
    · exact (mem_irrefl _ ((inc _ k _ q).2 _ _ u p)).elim
    · exact u
    · exact (mem_irrefl _ ((inc _ l _ p).2 _ _ u q)).elim

/-- Up to internal bijection Initial gives exactly the finite and
countable index sets of M, including the empty index set. -/
theorem initial_iff_countable (A : M) :
    (∃ I f, Initial I ∧ Bijection f I A) ↔ Embeds A ωₘ := by
  constructor
  · rintro ⟨I,f,h,b⟩
    exact b.emb_rev.trans (sub_emb h.sub)
  · rintro ⟨f,v⟩
    have g : Injection f A ωₘ := v
    obtain ⟨B,t,l⟩ := g.image (sub_self A)
    obtain ⟨u,w⟩ := g.restrict (sub_self A) l
    by_cases e : KFin B
    · obtain ⟨n,_,hn,b⟩ := finite_iff.mp e
      obtain ⟨_,r,_⟩ := w.inv
      obtain ⟨_,q⟩ := b.then_bij r
      exact ⟨_,_,.inr hn,q⟩
    · obtain ⟨_,q⟩ := internal_bernstein ((unbounded_emb t e).trans w.emb_rev) ⟨_,g⟩
      exact ⟨_,_,.inl rfl,q⟩
end
end InvariantsUniversality.Internal884.Column

/-! ## Trace -/

namespace InvariantsUniversality.Internal884.Column
open ZF
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
noncomputable section

variable {i x p r a b : M}

theorem init_regs (hi : i ∈ₘ ωₘ) : ∃ r, MapOn r ωₘ ωₘ ∧ edge r ∅ₘ i ∧
    ∀ j, j ∈ₘ ωₘ → j ≠ ∅ₘ → edge r j ∅ₘ := by
  let P := fun (j v : M) => (j = ∅ₘ ∧ v = i) ∨ (¬ j = ∅ₘ ∧ v = ∅ₘ)
  have t (j : M) (_ : j ∈ₘ ωₘ) : ∃ v, v ∈ₘ ωₘ ∧ P j v := by
    by_cases a : j = ∅ₘ
    · exact ⟨_,hi,.inl ⟨a,rfl⟩⟩
    · exact ⟨_,zero_nat,.inr ⟨a,rfl⟩⟩
  have u (j : M) (_ : j ∈ₘ ωₘ) (v w : M) (l : P j v) (m : P j w) : v = w := by
    rcases l with ⟨h,rfl⟩|⟨h,rfl⟩ <;> rcases m with ⟨k,rfl⟩|⟨k,rfl⟩
    · rfl
    · exact (k h).elim
    · exact (h k).elim
    · rfl
  obtain ⟨f,m,l⟩ := graph_of P (by iu884_formula) t u
  exact ⟨_,m,(l _ _).mpr ⟨zero_nat,.inl ⟨rfl,rfl⟩⟩,fun _ h e => (l _ _).mpr ⟨h,.inr ⟨e,rfl⟩⟩⟩

def Inst (t i y n : M) := op t (op i (op y n))

theorem ask_program (M : Type u) [lang.Structure M] [ZF M] :
    ∃ p : M, Program p ∧ CodeAt p ∅ₘ (num 4) ∅ₘ (num 1) (num 2) ∧
      CodeAt p (num 1) (num 1) ∅ₘ ∅ₘ ∅ₘ ∧ CodeAt p (num 2) ∅ₘ ∅ₘ ∅ₘ ∅ₘ := by
  let g : Fin 3 → M := fun j => match j.val with
    | 0 => Inst (num 4) ∅ₘ (num 1) (num 2)
    | 1 => Inst (num 1) ∅ₘ ∅ₘ ∅ₘ
    | _ => Inst ∅ₘ ∅ₘ ∅ₘ ∅ₘ
  have t (j : Fin 3) : Instruction (g j) := by
    have e : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases e with rfl|rfl|rfl
    · exact ⟨_,_,_,_,_,_,num_lt (by decide : 4 < 5),zero_nat,num_nat 1,num_nat 2,
        op_spec.mpr rfl,op_spec.mpr rfl,op_spec.mpr rfl⟩
    · exact ⟨_,_,_,_,_,_,num_lt (by decide : 1 < 5),zero_nat,zero_nat,zero_nat,
        op_spec.mpr rfl,op_spec.mpr rfl,op_spec.mpr rfl⟩
    · exact ⟨_,_,_,_,_,_,num_lt (by decide : 0 < 5),zero_nat,zero_nat,zero_nat,
        op_spec.mpr rfl,op_spec.mpr rfl,op_spec.mpr rfl⟩
  obtain ⟨p,k,w⟩ := list_graph Instruction 3 g t
  exact ⟨p,⟨_,num_nat 3,k⟩,
    ⟨_,_,_,w 0,op_spec.mpr rfl,op_spec.mpr rfl,op_spec.mpr rfl⟩,
    ⟨_,_,_,w 1,op_spec.mpr rfl,op_spec.mpr rfl,op_spec.mpr rfl⟩,
    ⟨_,_,_,w 2,op_spec.mpr rfl,op_spec.mpr rfl,op_spec.mpr rfl⟩⟩

theorem one_trace (h : MapOn r ωₘ ωₘ) (u : edge r ∅ₘ i)
    (d : ∀ j, j ∈ₘ ωₘ → j ≠ ∅ₘ → edge r j ∅ₘ) (v : a ∈ₘ ωₘ)
    (t : Step p x (op ∅ₘ r) (op a r)) (k : CodeAt p a b ∅ₘ ∅ₘ ∅ₘ) :
    Runs p x i b := by
  let g : Fin 2 → M := fun j => op (if j.val = 0 then ∅ₘ else a) r
  have hg (j : Fin 2) : Config (g j) := by
    refine ⟨_,_,?_,h,op_spec.mpr rfl⟩
    split
    · exact zero_nat
    · exact v
  obtain ⟨f,m,e⟩ := list_graph Config 2 g hg
  have l : edge f ∅ₘ (op ∅ₘ r) := e 0
  have o : edge f (num 1) (op a r) := e 1
  refine ⟨_,_,f,num_nat 1,mem_succ _,m,⟨_,_,l,op_spec.mpr rfl,u,d⟩,?_,
    ⟨_,_,_,_,_,_,o,op_spec.mpr rfl,k⟩⟩
  intro j n c z hj s q w
  obtain rfl : j = ∅ₘ := ((mem_succ ∅ₘ _).mp hj).resolve_left (zero _)
  rw [succ_eq s] at w
  rw [m.2.2 _ _ _ q l,m.2.2 _ _ _ w o]
  exact t

theorem computes_self (x : M) : Computes x x := by
  obtain ⟨p,h,k,t,w⟩ := ask_program M
  refine ⟨p,h,?_⟩
  intro i hi
  obtain ⟨r,l,u,v⟩ := init_regs hi
  by_cases e : i ∈ₘ x
  · refine .inl ⟨e,one_trace l u v (num_nat 1) ?_ t⟩
    exact ⟨_,_,_,_,_,_,_,_,_,op_spec.mpr rfl,op_spec.mpr rfl,k,u,
      .inr (.inr ⟨rfl,rfl,.inl ⟨e,rfl⟩⟩)⟩
  · refine .inr ⟨e,one_trace l u v (num_nat 2) ?_ w⟩
    exact ⟨_,_,_,_,_,_,_,_,_,op_spec.mpr rfl,op_spec.mpr rfl,k,u,
      .inr (.inr ⟨rfl,rfl,.inr ⟨e,rfl⟩⟩)⟩

theorem degree_contains {d : M} (hx : Tape x) (e : DegreeOf x d) : x ∈ₘ d :=
  (e _).mpr ⟨hx,computes_self x,computes_self x⟩
end
end InvariantsUniversality.Internal884.Column
