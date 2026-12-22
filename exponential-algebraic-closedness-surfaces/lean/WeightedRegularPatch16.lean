module
public import WeightedPuncturedPhysical16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function
open scoped Classical
namespace EAC.ResultI.Weighted15.Divisor16
def smoothGerm (F:PhysPlane→ℂ)(q:PhysPlane):Prop:=
  ∃(φ:ℂ→PhysPlane)(τ:PhysPlane→ℂ),φ (τ q)=q ∧AnalyticAt ℂ φ (τ q) ∧AnalyticAt ℂ τ q ∧
    (∀ᶠz in 𝓝 (τ q),F (φ z)=0∧τ (φ z)=z) ∧∀ᶠy in 𝓝 q,F y=0→φ (τ y)=y
structure CurvePatch (F:PhysPlane→ℂ) where
  φ:ℂ→PhysPlane
  τ:PhysPlane→ℂ
  D:Set ℂ
  O:Set PhysPlane
  od:IsOpen D
  oo:IsOpen O
  φa:AnalyticOnNhd ℂ φ D
  τa:AnalyticOnNhd ℂ τ O
  reads:∀z∈D,F (φ z)=0 ∧τ (φ z)=z
  lands:MapsTo τ O D
  back:∀y∈O,F y=0→φ (τ y)=y
theorem make_patch {F:PhysPlane→ℂ}{q:PhysPlane}(sm:smoothGerm F q):∃B:CurvePatch F,q∈B.O:=by
  obtain ⟨φ,τ,ctr,pa,ta,go,back⟩:=sm
  let D:=interior {z|AnalyticAt ℂ φ z ∧ F (φ z)=0 ∧ τ (φ z)=z}
  have d:τ q∈D:=mem_interior_iff_mem_nhds.mpr (pa.eventually_analyticAt.and go)
  let O:=interior {y|AnalyticAt ℂ τ y ∧(F y=0→φ (τ y)=y) ∧τ y∈D}
  have o:q∈O:=mem_interior_iff_mem_nhds.mpr (ta.eventually_analyticAt.and (back.and (ta.continuousAt.eventually (isOpen_interior.mem_nhds d))))
  exact ⟨⟨φ,τ,D,O,isOpen_interior,isOpen_interior,fun _ h=>(interior_subset (s:={z|AnalyticAt ℂ φ z ∧ F (φ z)=0 ∧ τ (φ z)=z}) h).1,
    fun _ h=>(interior_subset (s:={y|AnalyticAt ℂ τ y ∧(F y=0→φ (τ y)=y)∧τ y∈D}) h).1,
    fun _ h=>(interior_subset (s:={z|AnalyticAt ℂ φ z ∧ F (φ z)=0 ∧ τ (φ z)=z}) h).2,
    fun _ h=>(interior_subset (s:={y|AnalyticAt ℂ τ y ∧(F y=0→φ (τ y)=y)∧τ y∈D}) h).2.2,
    fun _ h=>(interior_subset (s:={y|AnalyticAt ℂ τ y ∧(F y=0→φ (τ y)=y)∧τ y∈D}) h).2.1⟩,o⟩
theorem CurvePatch.germ {F:PhysPlane→ℂ}(B:CurvePatch F){q:PhysPlane}(mem:q∈B.O)(root:F q=0):smoothGerm F q:=by
  have d:=B.lands mem
  exact ⟨B.φ,B.τ,B.back q mem root,B.φa _ d,B.τa q mem,Filter.mem_of_superset (B.od.mem_nhds d) (fun z hz=>B.reads z hz),
    Filter.mem_of_superset (B.oo.mem_nhds mem) (fun z hz=>B.back z hz)⟩
theorem regular_open {F:PhysPlane→ℂ}:∃U:Set PhysPlane,IsOpen U∧∀q,F q=0→(smoothGerm F q↔q∈U):=by
  refine ⟨⋃B:CurvePatch F,B.O,isOpen_iUnion (fun B=>B.oo),?_⟩
  intro q fq;constructor
  · intro s;obtain ⟨B,m⟩:=make_patch s;exact mem_iUnion.mpr ⟨B,m⟩
  · intro m;obtain ⟨B,mb⟩:=mem_iUnion.mp m;exact B.germ mb fq
theorem punctured_regular {F:PhysPlane→ℂ}{p:PhysPlane}(A:FullPointNormalization F p):
    ∀ᶠq in 𝓝 p,F q=0→q=p ∨ smoothGerm F q:=by
  let e:=framedHomeo p A.dir A.nonzero
  have ctr:e (0,0)=p:=by change lineFrame p A.dir (0,0)=p;simp [lineFrame]
  have back:e.symm p=(0,0):=e.symm_apply_eq.mpr ctr.symm
  have top:∀ᶠq in 𝓝 p,(e.symm q).2∈ball 0 A.atlas.R:=by
    have h:Tendsto (Prod.snd ∘ e.symm) (𝓝 p) (𝓝 (0:ℂ)):=by simpa only [comp_apply,back] using ((continuous_snd.comp e.symm.continuous).continuousAt (x:=p)).tendsto
    exact h.eventually (ball_mem_nhds _ A.atlas.Rpos)
  filter_upwards [A.complete_germ (fun _=>univ) (fun _=>univ_mem),top] with q read intq;intro fq
  rcases read fq with atp|⟨i,z,zm,_,rfl⟩;exact Or.inl atp
  have eq:e.symm (A.branch i z)=A.atlas.φ i z:=e.symm_apply_apply _
  obtain ⟨τ,ct,ta,le,ri⟩:=A.punctured_chart i zm (eq ▸ intq)
  right;refine ⟨A.branch i,τ,?_,?_,ta,?_,ri⟩
  · rw [ct]
  · rw [ct];exact A.analytic_br i z zm.1
  · rw [ct];filter_upwards [le,(isOpen_ball.mem_nhds zm.1 : rootDisc A.atlas.h (A.atlas.e i)∈𝓝 z)] with u ld m
    exact ⟨A.branch_reads i m,ld⟩
end EAC.ResultI.Weighted15.Divisor16
end
