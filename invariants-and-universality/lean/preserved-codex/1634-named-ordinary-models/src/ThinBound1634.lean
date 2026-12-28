import ThinMerge1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c t p A R D S q C U E T X Y w z : ZFSet.{u}} {P : Plain M a b c}

def TopRow (M w z : ZFSet.{u}) := ∃ p ∈ M, ∃ y ∈ M, ∃ u ∈ M, w = pair p y ∧ y = pair z u
def TopBelow (M b w z : ZFSet.{u}) :=
  ∃ x ∈ M, ∃ y ∈ M, TopRow M w x ∧ TopRow M z y ∧ RowLe M b x y

theorem top_unique (k : TopRow M w z) (l : TopRow M w X) : z = X := by
  obtain ⟨_,_,_,_,_,_,rfl,rfl⟩ := k
  obtain ⟨_,_,_,_,_,_,e,rfl⟩ := l
  exact (pair_inj.mp (pair_inj.mp e).2).1

theorem top_raw (k : TopRow M (Raw p A R D S) z) : pair A R = z := by
  obtain ⟨_,_,_,_,_,_,e,rfl⟩ := k
  exact (pair_inj.mp (pair_inj.mp e).2).1

theorem below_raw (l : TopBelow M b (Raw p A R D S) (Raw q C U E T)) : Locks b A R C U := by
  obtain ⟨_,_,_,_,u,v,k⟩ := l
  rw [← top_raw u,← top_raw v] at k
  exact row_pair k

include B in
theorem Form.topRow (h : Form P p A R D S) : TopRow M (Raw p A R D S) (pair A R) :=
  ⟨_,P.add.down P.add.carrier_mem h.add,_,
    B.space.pairing (B.space.pairing h.outer h.top) (B.space.pairing h.inner h.thin),
    _,B.space.pairing h.inner h.thin,rfl,rfl⟩

include B in
theorem Form.below (h : Form P p A R D S) (k : Form P q C U E T) (u : Locks b A R C U) :
    TopBelow M b (Raw p A R D S) (Raw q C U E T) :=
  ⟨_,B.space.pairing h.outer h.top,_,B.space.pairing k.outer k.top,h.topRow B,k.topRow B,
    _,h.outer,_,h.top,_,k.outer,_,k.top,rfl,rfl,u⟩

def ComparableTops (M b Y : ZFSet.{u}) :=
  ∀ x ∈ Y, ∀ y ∈ Y, TopBelow M b x y ∨ TopBelow M b y x

include B in
theorem thin_bound (v : Levels M l a b c t) (ym : Y ∈ M) (d : AntichainIn P.full Y)
    (norm : ∀ y ∈ Y, Normal M y) (comp : ComparableTops M b Y) :
    Below M Y a := by
  have k := v.steps B
  have s := k.2.1.base
  have sz := plain_size B v P
  have r := Ranked.subset B ((k.2.2.square B).rank sz.1 sz.2) ym d.1
  obtain ⟨_,_,_,u,f⟩ := add_tests B P v ym d.1
  obtain ⟨_,_,_,x,m⟩ := grid_tests B v ym d.1
  obtain ⟨_,_,_,y,n⟩ := pair_tests B v ym d.1
  obtain ⟨z,e⟩ := u.combine B s ym x
  obtain ⟨t,q⟩ := z.combine B s ym y
  apply t.bound B k.1 r
  intro w a z j ne
  obtain ⟨p,A,R,D,S,rfl,h⟩ := to_form P (d.1 a)
  obtain ⟨q',C,U,E,T,rfl,l⟩ := to_form P (d.1 j)
  have c := (comp _ a _ j).imp below_raw below_raw
  have i := (h.normal B).mp (norm _ a)
  have i' := (l.normal B).mp (norm _ j)
  by_contra no
  have nc := fun g => no (q _ a _ j (.inl (e _ a _ j (.inl (f _ a _ j _ _ (h.lead B) (l.lead B) g)))))
  have ng : GridAgrees D S E T := by
    by_contra g
    exact no (q _ a _ j (.inl (e _ a _ j (.inr (m _ _ _ _ _ _ _ _ _ _ a j h l g)))))
  have nl : SharedLocks b D S E T := by
    by_contra g
    exact no (q _ a _ j (.inr (n _ _ _ _ _ _ _ _ _ _ a j h l i i' c g)))
  rcases c with c|c
  · obtain ⟨w,t,u⟩ := h.merge B l v c ng nl nc
    exact ne (congrArg Subtype.val (d.2 ⟨_,h.mem⟩ ⟨_,l.mem⟩ a j w t u))
  obtain ⟨w,t,u⟩ := l.merge B h v c ng.symm nl.symm
    (fun ⟨x,r,s,i,j,l,g,n⟩ => nc ⟨x,s,r,j,i,g,l,Ne.symm n⟩)
  exact ne (congrArg Subtype.val (d.2 ⟨_,h.mem⟩ ⟨_,l.mem⟩ a j w u t))

end IU1634.Internal
