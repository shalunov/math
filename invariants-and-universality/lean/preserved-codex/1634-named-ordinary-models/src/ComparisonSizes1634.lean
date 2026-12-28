import LockedCardinal1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c t X O H τ r : ZFSet.{u}}

include B
theorem AtMost.fin (m : AtMost M b X) (v : StepBound M a b) :
    AtMost M b (IU1634.Internal.fin M X) := by
  refine ⟨fin_in B.space B.nat m.1,v.subsets B m.1 (fin_in B.space B.nat m.1)
    B.nat (v.base.omega_le B) m.2 ?_⟩
  intro x t
  obtain ⟨s,u,z⟩ := fin_mem.mp t
  exact ⟨s,B.finite_bound u (finite_domain z)⟩

theorem records_size (v : StepBound M a b) : AtMost M b (records M b) := by
  have d := v.square B
  have w : AtMost M b omega := ⟨B.nat,d.omega_le B⟩
  have g : AtMost M b digits := ⟨B.bits,d.digits_le B⟩
  have k := d.self B
  have p := ((k.times B w d).times B g d).fin B v
  have t := (g.times B (w.times B g d) d).fin B v
  have o := (w.times B (w.times B t d) d).fin B v
  have n := (w.times B (w.times B (k.times B k d) d) d).fin B v
  exact p.times B (o.times B n d) d

theorem graph_size (u : StepBound M omega a) (v : StepBound M a b) :
    ∃ X, AtMost M b X ∧ ∀ g, GraphCode M b a g → g ∈ X := by
  have d := v.square B
  have k := d.self B
  have q := k.times B k d
  obtain ⟨D,m,s,n⟩ := v.countable B k.1 k.2
  obtain ⟨R,r,t,e⟩ := v.countable B q.1 q.2
  have dm : AtMost M b D := ⟨m,s⟩
  refine ⟨_,dm.times B ⟨r,t⟩ d,?_⟩
  rintro _ ⟨x,xm,y,ym,rfl,l,h,z,_⟩
  have i := u.reduce B xm h
  refine pair_mem_prod.mpr ⟨(n x).mpr ⟨xm,l,i⟩,(e y).mpr ⟨ym,?_,?_⟩⟩
  · intro p j
    obtain ⟨_,a,_,b,rfl⟩ := mem_prod.mp (z j)
    exact pair_mem_prod.mpr ⟨l a,l b⟩
  exact B.compose ym B.nat (B.below_sub ym (B.space.prod xm xm) z)
    (B.omega_square.mul B xm xm i i)

theorem atoms_size (d : Square M b) : AtMost M b (atoms b) := by
  have k := d.self B
  have s {i} (h : i ∈ digits.{u}) : AtMost M b {i} :=
    ⟨singleton_in B.space (B.transitive B.bits h),B.singleton_bound d (B.transitive B.bits h)⟩
  exact ((s zero_digit).times B (k.times B k d) d).sum B ((s one_digit).times B k d) d

variable (v : Levels M l a b c t) {D : Plain M a b c} (J : Comparison D O H)
include v
theorem stage_size : AtMost M c J.graph.carrier := by
  obtain ⟨x,y,z⟩ := v.steps B
  have d := z.square B
  obtain ⟨X,m,k⟩ := graph_size B x y
  have u := (d.self B).times B ((atoms_size B (y.square B)).up B z) d
  obtain ⟨Y,n,b,h⟩ := z.countable B u.1 u.2
  have w := (locked_size B v D.q).times B ((m.up B z).times B ⟨n,b⟩ d) d
  refine w.subset B z.mem J.graph.carrier_mem ?_
  intro p t
  obtain ⟨_,i,g,hg,r,⟨rm,s,l⟩,rfl,_⟩ := (J.stage.cond _).mp t
  exact pair_mem_prod.mpr ⟨i,pair_mem_prod.mpr
    ⟨k g hg,(h _).mpr ⟨rm,s,x.reduce B rm l⟩⟩⟩

theorem comparison_size : AtMost M c J.full.carrier := by
  obtain ⟨_,s,u⟩ := v.steps B
  have m : AtMost M b D.add.carrier := ⟨D.add.carrier_mem,s.cohen_size B D.reals⟩
  rw [J.ending.carrier]
  exact (stage_size B v J).times B (m.up B u) (u.square B)

theorem continuation_size (A : Continuation J τ r) : AtMost M c A.full.carrier := by
  obtain ⟨_,s,u⟩ := v.steps B
  have m := (stage_size B v J).times B ((records_size B s).up B u) (u.square B)
  refine m.subset B u.mem A.full.carrier_mem ?_
  rw [A.pair.carrier]
  exact fun _ h => (mem_sep.mp h).1

end IU1634.Internal
