import TierSize1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c t K H X Y : ZFSet.{u}}

def AtMost (M c X : ZFSet.{u}) := X ∈ M ∧ Below M X c

include B
theorem Square.self (h : Square M c) : AtMost M c c := ⟨h.mem,B.idBound h.mem⟩

theorem StepBound.smaller (h : StepBound M b c) : AtMost M c b :=
  ⟨h.base.mem,B.below_sub h.base.mem h.mem (fun _ e => h.next.2.1.1.1 _ h.next.1 _ e)⟩

theorem AtMost.subset (h : AtMost M c X) (m : c ∈ M) (hy : Y ∈ M) (s : Y ⊆ X) :
    AtMost M c Y := ⟨hy,B.compose hy m (B.below_sub hy h.1 s) h.2⟩

theorem AtMost.times (h : AtMost M c X) (k : AtMost M c Y) (d : Square M c) :
    AtMost M c (prod X Y) :=
  ⟨B.space.prod h.1 k.1,d.mul B h.1 k.1 h.2 k.2⟩

theorem AtMost.sum (h : AtMost M c X) (k : AtMost M c Y) (d : Square M c) :
    AtMost M c (X ∪ Y) := ⟨B.space.union h.1 k.1,d.sum B h.1 k.1 h.2 k.2⟩

theorem AtMost.up (h : AtMost M b X) (d : StepBound M b c) :
    AtMost M c X := ⟨h.1,B.compose h.1 d.mem h.2 (d.smaller B).2⟩

theorem row_size (u : StepBound M b c) (v : StepBound M K H)
    (l : AtMost M b K) :
    ∃ Y, AtMost M c Y ∧ ∀ x, Row M c b H x → x ∈ Y := by
  have r := u.square B
  have s := r.self B
  have t := u.smaller B
  have p := s.times B t r
  obtain ⟨D,m,g,n⟩ := u.small_sets B s.1 s.2 l.1 l.2
  obtain ⟨R,j,k,e⟩ := u.small_sets B p.1 p.2 l.1 l.2
  have x : AtMost M c D := ⟨m,g⟩
  refine ⟨prod D R,x.times B ⟨j,k⟩ r,?_⟩
  rintro _ ⟨d,dm,y,ym,rfl,z⟩
  obtain ⟨i,a,b⟩ := tier_size B v (r.rank s.1 s.2) (r.rank t.1 t.2) dm ym z
  exact pair_mem_prod.mpr ⟨n d dm z.1 i,e _ ym a b⟩

theorem locked_size (v : Levels M l a b c t) {P : InternalForcing M}
    (h : IsLocked M c b a P) : AtMost M c P.carrier := by
  obtain ⟨r,s,u⟩ := v.steps B
  have z := s.square B
  obtain ⟨X,m,x⟩ := row_size B u s (s.smaller B)
  obtain ⟨Y,n,y⟩ := row_size B u r ⟨B.nat,z.omega_le B⟩
  refine AtMost.subset B (m.times B n (u.square B)) u.mem P.carrier_mem ?_
  intro p a
  obtain ⟨i,j,rfl,l,k,_⟩ := (h.cond _).mp a
  exact pair_mem_prod.mpr ⟨x _ l,y _ k⟩

theorem plain_size (v : Levels M l a b c t) (D : Plain M a b c) :
    AtMost M c D.full.carrier := by
  obtain ⟨_,s,u⟩ := v.steps B
  have m : AtMost M b D.add.carrier := ⟨D.add.carrier_mem,s.cohen_size B D.reals⟩
  rw [D.last.carrier]
  exact (m.up B u).times B (locked_size B v D.q) (u.square B)

end IU1634.Internal
