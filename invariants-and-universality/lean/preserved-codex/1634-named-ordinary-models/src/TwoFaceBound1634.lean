import FaceCharts1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {s K F x y z D S : ZFSet.{u}}

def Smallest (M K : ZFSet.{u}) (f : ZFSet.{u} → Prop) :=
  ∃ A ∈ M, A ⊆ K ∧ Below M A omega ∧ ∀ x ∈ K, f x → x ∈ A

include B in
theorem union_smallest {f g : ZFSet.{u} → Prop}
    (p : Smallest M K f) (q : Smallest M K g) : Smallest M K (fun x => f x ∨ g x) := by
  obtain ⟨A,m,d,a,l⟩ := p
  obtain ⟨C,n,e,b,r⟩ := q
  exact ⟨A ∪ C,B.space.union m n,fun _ h => (mem_union.mp h).elim (fun w => d w) (fun w => e w),
    B.omega_square.sum B m n a b,fun x u t => mem_union.mpr
      (t.elim (fun h => .inl (l x u h)) (fun h => .inr (r x u h)))⟩

include B in
theorem Charts.preimage (h : Charts M s K F) (hx : x ∈ K)
    {f : ZFSet.{u} → Prop} (k : Smallest M s f) :
    Smallest M K (fun z => ∃ j, Loc M F x z j ∧ f j) := by
  obtain ⟨A,m,_,b,l⟩ := k
  have fm := h.mem
  have xm := B.transitive h.high hx
  let D := ZFSet.sep (fun z => ∃ j ∈ M, j ∈ A ∧ Loc M F x z j) K
  have dm : D ∈ M := B.sep h.high (by unfold Loc; internal_def)
  have r : relation D A (Loc M F x) ∈ M := B.rel dm m (by unfold Loc; internal_def)
  refine ⟨D,dm,fun _ e => (mem_sep.mp e).1,B.compose dm B.nat
    ⟨_,r,⟨fun _ e => (mem_sep.mp e).1,?_⟩,?_⟩ b,?_⟩
  · intro z u
    obtain ⟨_,j,_,i,t⟩ := mem_sep.mp u
    exact ⟨_,rel_mem.mpr ⟨u,i,t⟩,fun _ e => h.unique (rel_mem.mp e).2.2 t⟩
  · exact fun _ _ _ u v => h.reflect (rel_mem.mp u).2.2 (rel_mem.mp v).2.2
  rintro z u ⟨j,t,p⟩
  have a := l _ (h.range t) p
  exact mem_sep.mpr ⟨u,_,B.transitive m a,a,t⟩

def Leg (M F x y z : ZFSet.{u}) :=
  ∃ i ∈ M, ∃ j ∈ M, Loc M F x y i ∧ Loc M F x z j ∧ Within i j

def Wedge (M F x y z : ZFSet.{u}) := Leg M F x y z ∨ Leg M F y x z

include B in
theorem leg_small (v : StepBound M omega s) (h : Charts M s K F)
    (hx : x ∈ K) (y) : Smallest M K (Leg M F x y) := by
  have empty := B.transitive B.nat omega_zero
  by_cases t : ∃ i, Loc M F x y i
  · obtain ⟨i,o⟩ := t
    have a := (cardinal_closed B.space v.mem v.next.1 v.next.2.1).2 _ (h.range o)
    have m := B.transitive v.mem a
    have k : Smallest M s (Within i) :=
      ⟨_,m,fun _ e => v.next.2.1.1.1 _ a _ e,B.short v.next B.nat v.mem a,
        fun _ _ e => mem_insert_iff.mpr e.symm⟩
    obtain ⟨D,dm,d,b,c⟩ := h.preimage B hx k
    refine ⟨D,dm,d,b,?_⟩
    rintro z u ⟨j,_,n,_,l,t,p⟩
    exact c z u ⟨n,t,h.unique l o ▸ p⟩
  exact ⟨∅,empty,fun _ e => (notMem_empty _ e).elim,B.below_sub empty B.nat
    (fun _ e => (notMem_empty _ e).elim),fun _ _ ⟨i,_,_,_,e,_⟩ => (t ⟨i,e⟩).elim⟩

include B in
theorem wedge_small (v : StepBound M omega s) (h : Charts M s K F)
    (hx : x ∈ K) (hy : y ∈ K) : Smallest M K (Wedge M F x y) :=
  union_smallest B (leg_small B v h hx y) (leg_small B v h hy x)

end IU1634.Internal
