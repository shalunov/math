import IU11122DyadicCell

set_option maxHeartbeats 14000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L Q T X Y Z U H S W I J R₀ τ σ eMap : V.obj}
variable {m α β δ γ π ρ θ : V.obj} {A₀ B₀ C₀ D₀ M₀ N₀ : N V}

theorem measure_remove (pr : Probability V.toSets x b μ) (ma : V.mem a b) (mc : V.mem c b)
    (eq : Stronger V.toSets μ a c) : V.sub (V.app μ a) (V.app μ c) := by
  obtain ⟨t,ht,zt⟩ := eq
  have mt := pr.1.2.2.1 _ _ _ ma mc ht
  obtain ⟨r,hr⟩ := difference V.laws a t
  have mr := pr.1.2.2.1 _ _ _ ma mt hr
  have sub : V.sub r c := by
    intro i m
    have h := (hr i).mp m
    exact Classical.byContradiction fun no => h.2 ((ht i).mpr ⟨h.1,no⟩)
  have dis : Disjoint V.toSets t r := fun i h m => ((hr i).mp m).2 h
  have un : UnionOf V.toSets t r a := by
    intro i; rw [hr i,ht i];tauto
  have h := pr.2.2.2.2.2.1 _ _ _ mt mr dis un
  have same : V.app μ a = V.app μ r := by
    rcases h with ⟨_,e⟩|⟨f,e⟩|⟨ne,_⟩
    · exact e.symm
    · exact e.symm.trans (zt.trans f.symm)
    exact (ne zt).elim
  rw [same]
  exact measure_mono pr mr mc sub

theorem measure_same (pr : Probability V.toSets x b μ) (ma : V.mem a b) (mc : V.mem c b)
    (h : Stronger V.toSets μ a c) (k : Stronger V.toSets μ c a) :
    V.app μ a = V.app μ c :=
  sub_eq (V := V) (measure_remove pr ma mc h) (measure_remove pr mc ma k)

/-- The point removed from the prefix cylinder is its zero tail.
The point added at its upper end is the next zero tail, unless this
is the last cylinder. Both statements describe actual set differences. -/
def BoundaryAdjustment (V : ZFCModel.{0}) (x b μ : V.obj) (n a D : N V) (u r t : V.obj) :=
  NullPath V x b μ u ∧ TailCode V x n a false u ∧
  Diff V.toSets r t (V.singleton u) ∧
  (a+1 < D → ∃ v, NullPath V x b μ v ∧ TailCode V x n (a+1) false v ∧
    Diff V.toSets t r (V.singleton v)) ∧
  (a+1 = D → Diff V.toSets t r V.empty)

def CellLaw (V : ZFCModel.{0}) (j x b μ S c F ν : V.obj) (n a D : N V) :=
  ∃ e t r u s z,
    V.mem e c ∧ Cell V S a D e ∧ V.mem t b ∧ Pre V.toSets x F e t ∧
    V.mem r b ∧ Branch V x u n.val r ∧
    V.Product V.one n.val s ∧ FiniteSubset V.toSets s j ∧
    V.Map z s V.two ∧ Cylinder V.toSets x s z r ∧
    BoundaryAdjustment V x b μ n a D u r t ∧
    V.app ν e = V.app μ t ∧ V.app μ t = V.app μ r ∧ Weight 1 D (V.app ν e)

variable (fair : FairProduct V.toSets V.one j x b μ)
include fair

theorem boundary_adjust (ev : BinaryEval V x d S F) {a n : N V}
    (cu : TailCode V x n a false u)
    (ce : Cell V S a (ev.dy.width n) e) (pre : Pre V.toSets x F e t) (br : Branch V x u n.val r) :
    BoundaryAdjustment V x b μ n a (ev.dy.width n) u r t := by
  have delta := cell_delta ev cu.2.1 ce pre br
  refine ⟨⟨cu.1,branch_null fair ev.dy cu.1⟩,cu,?_,?_,?_⟩
  · intro v
    exact (singleton_iff V.laws _ _).trans
      ((show v = u ↔ TailCode V x n a false v from
        ⟨fun h => h.symm ▸ cu,fun cv => tail_unique fair cv cu⟩).trans (delta v).1.symm)
  · intro h
    obtain ⟨v,cv,nv⟩ := tail_exists fair ev.dy n (a+1) h false
    refine ⟨v,⟨cv.1,nv⟩,cv,fun w => ?_⟩
    exact (singleton_iff V.laws _ _).trans
      ((show w = v ↔ TailCode V x n (a+1) false w from
        ⟨fun h => h.symm ▸ cv,fun cw => tail_unique fair cw cv⟩).trans (delta w).2.symm)
  intro eq v
  refine iff_of_false (V.laws.empty_spec _) ?_
  intro m
  obtain ⟨_,⟨_,hf,he⟩,_⟩ := (delta v).2.mp m
  exact (digit_bound hf ev.dy n).ne (he.trans eq)

theorem dyadic_cell_law (ev : BinaryEval V x d S F) (rc : Rays V S c)
    (law : PushLaw V x b μ c F ν) (n a : N V) (ha : a < ev.dy.width n) :
    CellLaw V j x b μ S c F ν n a (ev.dy.width n) := by
  obtain ⟨e,me,ce⟩ := cell_event rc a (ev.dy.width n)
  obtain ⟨t,mt,pre⟩ := (binary_meas fair ev rc).2 _ me
  obtain ⟨u,cu,_⟩ := tail_exists fair ev.dy n a ha false
  obtain ⟨r,mr,br⟩ := branch_event fair cu.1 n.num
  obtain ⟨s,ps⟩ := V.cartesian V.one n.val
  obtain ⟨z,mz,cz⟩ := branch_cylinder fair cu.1 n.num ps
  have adj := boundary_adjust fair ev cu ce pre br
  have pr := fair.2.2.2.1
  have rt : Stronger V.toSets μ r t := ⟨_,adj.2.2.1,adj.1.2.2.1⟩
  have tr : Stronger V.toSets μ t r := by
    rcases (step_le.mpr ha).eq_or_lt with h|h
    · exact ⟨_,adj.2.2.2.2 h,pr.2.2.2.1⟩
    obtain ⟨v,nv,_,dv⟩ := adj.2.2.2.1 h
    exact ⟨_,dv,nv.2.2.1⟩
  have eq := measure_same pr mt mr tr rt
  have push := law e t me mt pre
  exact ⟨e,t,r,u,s,z,me,ce,mt,pre,mr,br,ps,branch_fin fair n.num ps,mz,(cz _).mp br,adj,
    push,eq,by rw [push,eq];exact branch_weight fair ev.dy cu.1 n mr br⟩

end
end IU11122
