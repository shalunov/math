module
public import ProgramProjection14
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Topology.Maps.Proper.Basic
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Block
open EAC.ResultI.Count.HP.Uniform.SurfaceSigns
variable {J:Type} [Fintype J]
def Signs (F:J→ℝ×ℝ→ℝ) (z:ℝ×ℝ) := fun j=>sgn3 (F j z)
def feasible (F:J→ℝ×ℝ→ℝ) (a b:ℝ) (q:J→Fin 3) := {x|∃t∈Icc a b,Signs F (x,t)=q}
def VerticalRegular (F:ℝ×ℝ→ℝ) (x t:ℝ) := ∃d:ℝ,d≠0 ∧ HasStrictDerivAt (fun z=>F (x,z)) d t
theorem sign_const {Z:Type} [TopologicalSpace Z] {f:Z→ℝ} {z:Z} (c:ContinuousAt f z) (ne:f z≠0) :
    ∀ᶠ w in 𝓝 z, sgn3 (f w)=sgn3 (f z) := by
  rcases ne.lt_or_gt with hn|hp
  · filter_upwards [c.eventually_lt continuousAt_const hn] with w h
    simp [sgn3,hn,h]
  filter_upwards [continuousAt_const.eventually_lt c hp] with w h
  simp [sgn3,not_lt.mpr h.le,not_lt.mpr hp.le,h.ne',hp.ne']
/-- At a simple vertical zero, negative and positive vertical samples are
present in EVERY neighbourhood of the witness. The sign of the slope and
its magnitude are irrelevant. -/
theorem both_samples {f:ℝ→ℝ} {t d:ℝ} (df:HasStrictDerivAt f d t) (nd:d≠0) (zero:f t=0)
    {U:Set ℝ} (hu:U∈𝓝 t) : (∃s∈U,f s<0) ∧ ∃s∈U,0<f s := by
  have im := image_mem_map (m:=f) hu
  rw [df.map_nhds_eq nd,zero] at im
  obtain ⟨l,u,hl,sub⟩:=mem_nhds_iff_exists_Ioo_subset.mp im
  obtain ⟨p,lp,p0⟩:=exists_between hl.1
  obtain ⟨r,r0,ru⟩:=exists_between hl.2
  obtain ⟨s,hs,es⟩:= sub (show p∈Ioo l u from ⟨lp,p0.trans hl.2⟩)
  obtain ⟨v,hv,ev⟩:= sub (show r∈Ioo l u from ⟨hl.1.trans r0,ru⟩)
  exact ⟨⟨s,hs,es.trans_lt p0⟩,v,hv,r0.trans_eq ev.symm⟩
/-- Any specified sign of the pivot, including zero, is realized on all
sufficiently nearby vertical slices, while every other sign is preserved. -/
theorem pivot_tile {F:J→ℝ×ℝ→ℝ} (hF:∀j,Continuous (F j)) (j:J) {x t a b:ℝ}
    (inside:t∈Ioo a b) (zero:F j (x,t)=0) (reg:VerticalRegular (F j) x t)
    (q:J→Fin 3) (others:∀k,k≠j→F k (x,t)≠0 ∧ sgn3 (F k (x,t))=q k) :
    x∈interior (feasible F a b q) := by
  have localAll : ∀ᶠ z:ℝ×ℝ in 𝓝 (x,t),∀k,k≠j→sgn3 (F k z)=q k := by
    apply eventually_all.mpr;intro k
    by_cases h:k=j
    · exact Eventually.of_forall (fun _ ne=>(ne h).elim)
    exact (sign_const (hF k).continuousAt (others k h).1).mono fun _ he _=>he.trans (others k h).2
  obtain ⟨U,hU,V,hV,maps⟩:=mem_nhds_prod_iff.mp localAll
  obtain ⟨lo,hi,ht,inc⟩:=mem_nhds_iff_exists_Ioo_subset.mp (inter_mem hV (Ioo_mem_nhds inside.1 inside.2))
  obtain ⟨d,nd,df⟩:=reg
  obtain ⟨⟨l,hl,neg⟩,r,hr,pos⟩:=both_samples df nd zero (Ioo_mem_nhds ht.1 ht.2)
  have span : uIcc l r ⊆ Ioo lo hi := Set.ordConnected_Ioo.uIcc_subset hl hr
  have line (v:ℝ) : Continuous (fun w:ℝ=>F j (w,v)) := (hF _).comp (continuous_id.prodMk continuous_const)
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [hU,(line l).continuousAt.eventually_lt continuousAt_const neg,continuousAt_const.eventually_lt (line r).continuousAt pos] with y hy yl yr
  have get : ∃v∈uIcc l r,sgn3 (F j (y,v))=q j := by
    have span0 : (0:ℝ)∈uIcc (F j (y,l)) (F j (y,r)) := by rw [uIcc_of_le (yl.trans yr).le];exact ⟨yl.le,yr.le⟩
    have hf : Continuous (fun w:ℝ=>F j (y,w)) := (hF j).comp (continuous_const.prodMk continuous_id)
    obtain ⟨v,hv,eq⟩:=intermediate_value_uIcc (f:=fun w=>F j (y,w)) hf.continuousOn span0
    have tag := q j;generalize e:q j=o;fin_cases o
    · exact ⟨l,left_mem_uIcc,by simp [sgn3,yl]⟩
    · exact ⟨v,hv,by simp [sgn3,eq]⟩
    exact ⟨r,right_mem_uIcc,by simp [sgn3,not_lt.mpr yr.le,yr.ne']⟩
  obtain ⟨v,hv,sg⟩:=get
  have good:=inc (span hv)
  refine ⟨v,⟨good.2.1.le,good.2.2.le⟩,funext fun k=>?_⟩
  by_cases e:k=j
  · simpa [e,Signs] using sg
  exact maps (show (y,v)∈U ×ˢ V from ⟨hy,good.1⟩) k e
end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Block
