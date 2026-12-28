import ClosedPreservation1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b X Y Z I : ZFSet.{u}}

include B in
theorem StepBound.bounded_past (v : StepBound M a b) (inf : omega ∈ b) (hz : Z ∈ M)
    (hy : Y ∈ M) (k : Below M Y a) (sub : Y ⊆ PastRows M X Z b) :
    ∃ i ∈ b, Y ⊆ PastRows M X Z i := by
  have o := v.next.2.1.1
  let L := relation Y b (fun y i => pair i y ∈ Z)
  have lm : L ∈ M := B.rel hy v.mem (by internal_def)
  have r := v.square B
  obtain ⟨F,fm,f,s⟩ := Ranked.pick B (r.rank v.mem (B.idBound v.mem)) hy lm (by
    intro y u
    obtain ⟨_,j,_,a,h⟩ := mem_sep.mp (sub u)
    exact ⟨j,a,rel_mem.mpr ⟨u,a,h⟩⟩)
  let H := relation Y b (fun y i => ∃ j ∈ M, pair y j ∈ F ∧ (i ∈ j ∨ i = j))
  have hm : H ∈ M := B.rel hy v.mem (by internal_def)
  have rows : BoundedRows M a Y b H := by
    intro y u
    obtain ⟨j,p,_⟩ := f.2 y u
    have t := (cardinal_closed B.space v.mem inf v.next.2.1).2 j (pair_mem_prod.mp (f.1 p)).2
    refine ⟨_,B.transitive v.mem t,fun _ z => o.1 _ t _ z,
      B.short v.next v.base.mem v.mem t,?_⟩
    intro i _ z
    obtain ⟨_,_,_,_,p',e⟩ := rel_mem.mp z
    rw [func_single f p' p] at e
    exact mem_insert_iff.mpr e.symm
  have rank := Ranked.mul B (r.rank v.mem (B.idBound v.mem))
    (v.base.rank v.base.mem (B.idBound v.base.mem))
  have no : ∃ i ∈ b, ¬ ∃ y ∈ Y, pair y i ∈ H := by
    by_contra t
    exact v.next.2.1.2 _ v.next.1 (v.base.union B v.mem hy hm rank k rows v.mem
      (fun _ e => e) (fun i j => Classical.byContradiction (fun n => t ⟨i,j,n⟩)))
  obtain ⟨i,j,avoid⟩ := no
  refine ⟨i,j,fun y u => ?_⟩
  obtain ⟨x,t,_⟩ := f.2 _ u
  obtain ⟨_,p,g⟩ := rel_mem.mp (s t)
  have xm := B.transitive v.mem p
  have l := (o.2.2 _ p _ j).resolve_right (fun e => avoid ⟨_,u,rel_mem.mpr
    ⟨u,j,x,xm,t,e.elim (fun a => .inr a.symm) Or.inl⟩⟩)
  exact mem_sep.mpr ⟨(mem_sep.mp (sub u)).1,x,xm,l,g⟩

include B in
theorem Square.past_rows (v : Square M b) (r : Ranked M X)
    (m : Z ∈ M) (i : I ∈ M) (s : I ⊆ b) (k : BoundedRows M b I X Z) :
    Below M (PastRows M X Z I) b := by
  refine v.union B r.1 i m (Ranked.mul B r (v.rank v.mem (B.idBound v.mem)))
    (B.below_sub i v.mem s) k (B.past r.1 m i) (fun _ t => (mem_sep.mp t).1) ?_
  intro x t
  obtain ⟨_,j,_,l,g⟩ := mem_sep.mp t
  exact ⟨j,l,g⟩

end IU1634.Internal
