import SmallPower1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a K X Y D L N L' N' : ZFSet.{u}}

/-- A component of a separating family. -/
structure Tests (M a D X L N : ZFSet.{u}) : Prop where
  cells : Ranked M X
  bans : L ∈ M
  signs : N ∈ M
  large : BoundedRows M a D X L
  small : BoundedRows M omega D X N
  safe : ∀ p ∈ D, ∀ z ∈ X, pair p z ∈ L → pair p z ∈ N → False

def Dispute (X L N p q : ZFSet.{u}) := ∃ z ∈ X, pair p z ∈ N ∧ pair q z ∈ L

def TaggedCells (X Y : ZFSet.{u}) := prod {∅} X ∪ prod {one} Y

def Joint (M D X Y L R : ZFSet.{u}) := relation D (TaggedCells X Y) (fun p z =>
    ∃ t ∈ M, (z = pair ∅ t ∧ pair p t ∈ L) ∨ (z = pair one t ∧ pair p t ∈ R))

include B in
theorem Ground.tagged (s : Square M K) (x : AtMost M K X) (y : AtMost M K Y) :
    AtMost M K (TaggedCells X Y) := by
  have z := B.transitive B.bits zero_digit
  have o := B.transitive B.bits one_digit
  have t : AtMost M K {∅} := ⟨singleton_in B.space z,B.singleton_bound s z⟩
  have u : AtMost M K {one} := ⟨singleton_in B.space o,B.singleton_bound s o⟩
  exact (t.times B x s).sum B (u.times B y s) s

theorem tagged_cases {z : ZFSet.{u}} (u : z ∈ TaggedCells X Y) :
    (∃ x ∈ X, z = pair ∅ x) ∨ ∃ y ∈ Y, z = pair one y := by
  rcases mem_union.mp u with u|u
  · obtain ⟨_,h,x,m,rfl⟩ := mem_prod.mp u
    exact .inl ⟨x,m,by rw [mem_singleton.mp h]⟩
  obtain ⟨_,h,y,m,rfl⟩ := mem_prod.mp u
  exact .inr ⟨y,m,by rw [mem_singleton.mp h]⟩

theorem tagged_l {x : ZFSet.{u}} (m : x ∈ X) : pair ∅ x ∈ TaggedCells X Y :=
  mem_union.mpr (.inl (pair_mem_prod.mpr ⟨mem_singleton.mpr rfl,m⟩))
theorem tagged_r {y : ZFSet.{u}} (m : y ∈ Y) : pair one y ∈ TaggedCells X Y :=
  mem_union.mpr (.inr (pair_mem_prod.mpr ⟨mem_singleton.mpr rfl,m⟩))

theorem joint_l {x p : ZFSet.{u}} (m : pair p (pair ∅ x) ∈ Joint M D X Y L L') : pair p x ∈ L := by
  obtain ⟨_,_,_,_,⟨e,k⟩|⟨e,_⟩⟩ := rel_mem.mp m
  · exact (pair_inj.mp e).2.symm ▸ k
  exact (zero_ne_one (pair_inj.mp e).1).elim

theorem joint_r {x p : ZFSet.{u}} (m : pair p (pair one x) ∈ Joint M D X Y L L') : pair p x ∈ L' := by
  obtain ⟨_,_,_,_,⟨e,_⟩|⟨e,k⟩⟩ := rel_mem.mp m
  · exact (zero_ne_one (pair_inj.mp e).1.symm).elim
  exact (pair_inj.mp e).2.symm ▸ k

include B in
theorem joint_rows (s : Square M K) (x : BoundedRows M K D X L)
    (y : BoundedRows M K D Y L') :
    BoundedRows M K D (TaggedCells X Y) (Joint M D X Y L L') := by
  intro i j
  obtain ⟨A,m,t,k,f⟩ := x i j
  obtain ⟨C,n,u,l,g⟩ := y i j
  have v := B.tagged s (X := A) (Y := C) ⟨m,k⟩ ⟨n,l⟩
  refine ⟨_,v.1,?_,v.2,?_⟩
  · intro z a
    rcases tagged_cases a with ⟨x,b,rfl⟩|⟨y,b,rfl⟩
    · exact tagged_l (t b)
    exact tagged_r (u b)
  intro z a e
  rcases tagged_cases a with ⟨x,b,rfl⟩|⟨y,b,rfl⟩
  · exact tagged_l (f _ b (joint_l e))
  exact tagged_r (g _ b (joint_r e))


include B in
theorem Tests.combine (s : Square M a) (dm : D ∈ M) (u : Tests M a D X L N)
    (w : Tests M a D Y L' N') :
    Tests M a D (TaggedCells X Y) (Joint M D X Y L L') (Joint M D X Y N N') ∧
    ∀ p ∈ D, ∀ q ∈ D, Dispute X L N p q ∨ Dispute Y L' N' p q →
      Dispute (TaggedCells X Y) (Joint M D X Y L L') (Joint M D X Y N N') p q := by
  have z := B.transitive B.bits zero_digit
  have o := B.transitive B.bits one_digit
  have r := Ranked.sum B (Ranked.mul B (s.rank (singleton_in B.space z) (B.singleton_bound s z)) u.cells)
    (Ranked.mul B (s.rank (singleton_in B.space o) (B.singleton_bound s o)) w.cells)
  have m {F H} (f : F ∈ M) (h : H ∈ M) : Joint M D X Y F H ∈ M := B.rel dm r.1 (by internal_def)
  refine ⟨⟨r,m u.bans w.bans,m u.signs w.signs,joint_rows B s u.large w.large,
    joint_rows B B.omega_square u.small w.small,?_⟩,?_⟩
  · intro p a x b l n
    rcases tagged_cases b with ⟨x,bx,rfl⟩|⟨x,bx,rfl⟩
    · exact u.safe p a x bx (joint_l l) (joint_l n)
    exact w.safe p a x bx (joint_r l) (joint_r n)
  intro p i q j k
  rcases k with ⟨x,t,a,b⟩|⟨x,t,a,b⟩
  · have m := B.transitive u.cells.1 t
    exact ⟨_,tagged_l t,rel_mem.mpr ⟨i,tagged_l t,x,m,.inl ⟨rfl,a⟩⟩,
      rel_mem.mpr ⟨j,tagged_l t,x,m,.inl ⟨rfl,b⟩⟩⟩
  have m := B.transitive w.cells.1 t
  exact ⟨_,tagged_r t,rel_mem.mpr ⟨i,tagged_r t,x,m,.inr ⟨rfl,a⟩⟩,
    rel_mem.mpr ⟨j,tagged_r t,x,m,.inr ⟨rfl,b⟩⟩⟩

include B in
theorem Tests.bound (v : StepBound M omega a) (r : Ranked M D) (h : Tests M a D X L N)
    (e : ∀ p ∈ D, ∀ q ∈ D, p ≠ q → Dispute X L N p q) : Below M D a :=
  Wide.bound B v ⟨h.cells,r,h.bans,h.signs,h.large,h.small,h.safe,e⟩ v.next.1

end IU1634.Internal
