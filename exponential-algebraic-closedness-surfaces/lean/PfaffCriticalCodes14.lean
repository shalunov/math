module
public import PfaffFrontierThin14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Strata14
open EAC.ResultI.Count.HP.Uniform Uniform.SurfaceSigns Uniform.Generic14 Uniform.SurfaceCount
variable {I J:Type} {d p m n N:ℕ}

theorem tag_ranks_cross (Q:J→TConstraint I d) (g:(I→ℝ)→Space p→Space d) (q r:I→ℝ) {v w:Space p}
    (hv:DifferentiableAt ℝ (g q) v) (hw:DifferentiableAt ℝ (g r) w)
    (same:tag Q g q v=tag Q g r w) {L:Type} [Fintype L] (f:L→J) :
    TrueRank Q (g q) q f v=TrueRank Q (g r) r f w := by
  apply rank_of_tests (fun j=>SurfaceSigns.part (((Q j).instanceAt q).integral∘g q) v)
    (fun j=>SurfaceSigns.part (((Q j).instanceAt r).integral∘g r) w) f
  intro k t
  rw [show (fun j=>SurfaceSigns.part (((Q j).instanceAt q).integral∘g q) v)∘t =
    (fun j=>SurfaceSigns.part ((((Q∘t) j).instanceAt q).integral∘g q) v) from rfl,
    show (fun j=>SurfaceSigns.part (((Q j).instanceAt r).integral∘g r) w)∘t =
    (fun j=>SurfaceSigns.part ((((Q∘t) j).instanceAt r).integral∘g r) w) from rfl,li_pull_iff _ _ _ _ hv,li_pull_iff _ _ _ _ hw]
  let mat (s:I→ℝ) (u:Space p):Matrix (Fin k.val) (Fin p) ℝ:=fun i j=>pullRow (Q (t i)) g s u j
  change LinearIndependent ℝ (mat q v).row ↔ LinearIndependent ℝ (mat r w).row
  rw [←gram_test,←gram_test]
  exact decide_eq_decide.mp (congrFun same ⟨k,t⟩)

variable {Q:labels m n→TConstraint I d} (a:Patch I (labels m n) d N Q)

def Patch.accept (j:Fin n) (s:Key a.width (labels m n)→Bool) : Prop :=
  ∃q x, x∈a.dom q ∧ tag Q a.map q x=s ∧ a.R q j x

theorem Patch.code_correct (hn:0<N) (q:I→ℝ) {x} (hx:x∈a.dom q) (j:Fin n) :
    a.accept j (tag Q a.map q x) ↔ a.R q j x := by
  classical
  constructor
  · rintro ⟨r,y,hy,same,red⟩
    have pos:(N:WithTop ℕ∞)≠0:=by exact_mod_cast hn.ne'
    have dx:=(a.sm q x hx).differentiableAt pos
    have dy:=(a.sm r y hy).differentiableAt pos
    unfold R fn at red ⊢
    rw [joint_rank _ _ _ _ dx,joint_rank _ _ _ _ dx]
    rw [joint_rank _ _ _ _ dy,joint_rank _ _ _ _ dy] at red
    rw [tag_ranks_cross Q a.map r q dy dx same _,tag_ranks_cross Q a.map r q dy dx same _] at red
    exact red
  intro h;exact ⟨q,x,hx,rfl,h⟩

theorem Patch.critical_format (hn:0<N) (j:Fin n) :
    Format false (fun q=>{x∈a.dom q|a.R q j x}) := by
  classical
  apply format_of;intro α U q v hq hv
  have bank:=Form.all (fun k (s:{s:Key a.width (labels m n)→Bool//a.accept j s})=>
      ¬tag Q a.map (q k) (v k)=s.1) (fun s=>(evalFormat (tag_format Q a.defMap s.1) hq hv).neg)
  apply ((evalFormat a.defDom hq hv).conj bank.neg).congr
  intro k
  constructor
  · rintro ⟨hd,h⟩
    obtain ⟨s,h⟩:=Classical.not_forall.mp h
    exact ⟨hd,(a.code_correct hn _ hd j).mp ((not_not.mp h).symm ▸ s.2)⟩
  rintro ⟨hd,h⟩
  exact ⟨hd,fun no=>no ⟨_,(a.code_correct hn _ hd j).mpr h⟩ rfl⟩

theorem covered_frontier [Fintype J] (a:J→Patch I (labels m n) d N Q) (hn:0<N)
    (q:I→ℝ) {Y:Set (Space n)} (closed:IsClosed Y) (cover:Y=⋃i,(a i).output q) :
    frontier Y ⊆ ⋃i,⋃j,(a i).critical q j := by
  classical
  intro z hz
  obtain ⟨inY,notopen⟩:=hz
  rw [closed.closure_eq] at inY
  obtain ⟨i,x,⟨hx,hzero⟩,rfl⟩:=mem_iUnion.mp (cover ▸ inY)
  obtain onto|⟨j,red⟩:=(a i).alt hn q hx
  · exfalso;apply notopen;apply mem_interior_iff_mem_nhds.mpr
    obtain ⟨A⟩:=(a i).level hn q hx (Sum.inl : Fin m→labels m n)
    have nh:=open_on_level A hn (joint_smooth _ _ _ _ ((a i).sm q x hx)) onto ((a i).op q|>.mem_nhds hx)
    apply mem_of_superset nh
    rintro _ ⟨t,⟨ht,eq⟩,rfl⟩
    rw [cover];exact mem_iUnion.mpr ⟨i,t,⟨ht,eq.trans hzero⟩,rfl⟩
  exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,x,⟨⟨hx,hzero⟩,red⟩,rfl⟩⟩

end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Strata14
end
