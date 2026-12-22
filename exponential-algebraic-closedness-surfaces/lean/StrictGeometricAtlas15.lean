module
public import StrictWeightCharts15
public import StrictGaugeFlux15
@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory
namespace EAC.ResultI.StrictCone.Atlas15
variable {I M:Type} [Fintype I] [TopologicalSpace M] [CompactSpace M] {d n:ℕ}
theorem flux_germ (P:Matrix (Fin (d+1)) (Fin n) ℂ) {g h:Fin n→E d→ℂ} {ψ η:E d→ℂ} {x:E d}
    (p:ψ=ᶠ[𝓝 x]η) (q:∀k,g k=ᶠ[𝓝 x]h k):testedFlux ψ P g x=testedFlux η P h x:=by
  have fi {r:ℕ} (Q:Matrix (Fin r) (Fin n) ℂ):invariantForm Q g x=invariantForm Q h x:=by
    ext v; simp only [invariantForm_apply,fun i=>(q i).fderiv_eq (𝕜:=ℂ),fun i=>(q i).eq_of_nhds]
  simp only [testedFlux,dZ,cofactorFlux,logHeight,fi (fun (a:Fin d) i=>P a.succ i),fi P,p.fderiv_eq (𝕜:=ℝ),
    fun i=>(q i).fderiv_eq (𝕜:=ℂ),fun i=>(q i).eq_of_nhds]

/-- Common coordinates of a log form may differ by a monomial unit gauge
annihilated by P; all compatibilities below are actual local function germs. -/
structure RegularCharts (e:I→Chart M d) (R:Set M) (P:Matrix (Fin (d+1)) (Fin n) ℂ)
    (g:I→Fin n→E d→ℂ) : Prop where
  op : IsOpen R
  full : ∀i,∀ᵐ x ∂volume,x∈(e i).target→(e i).symm x∈R
  trans : ∀i j x,x∈common (e i) (e j) R→DifferentiableAt ℂ ((e j) ∘ (e i).symm) x
  charts : ∀i j x,x∈common (e j) (e i) R→let φ := (e i) ∘ (e j).symm
    (∀l,DifferentiableAt ℂ (g i l) (φ x) ∧ g i l (φ x)≠0) ∧
    ∃k,∃A:Rows n k,∃h:Fin k→E d→ℂ,P*castOrders A=0 ∧
      (∀a,DifferentiableAt ℂ (h a) x ∧ h a x≠0) ∧
      ∀l,g j l=ᶠ[𝓝 x] gauge A h (fun v=>g i v ∘ φ) l

def from_weights (e:I→Chart M d) (R:Set M) (P:Matrix (Fin (d+1)) (Fin n) ℂ)
    (g:I→Fin n→E d→ℂ) (rc:RegularCharts e R P g)
    (ρ:I→M→ℂ) (co:∀i,Continuous (ρ i)) (bd:∀i m,‖ρ i m‖≤1) (su:∀m,∑i,ρ i m=1)
    (sub:∀i,tsupport (ρ i)⊆(e i).source)
    (reg:∀i j x,x∈(e j).target→DifferentiableAt ℝ (ρ i ∘ (e j).symm) x) : FluxAtlas P g := by
  let W:=fun k i:I=>weight (e i) (ρ k)
  have wz (i:I) (x:E d) (hx:x∉(e i).target):W i i=ᶠ[𝓝 x] fun _=>0:=by
    apply zero_near_of_not_tsupport
    intro q; obtain ⟨m,hm,rfl⟩:=(weight_compact (e i) (ρ i) (sub i)).1 q
    exact hx ((e i).map_source (sub i hm))
  have pop (i:I) (x:E d) (hx:x∈(e i).target):(fun y=>∑j,W j i y)=ᶠ[𝓝 x]fun _=>1:=by
    filter_upwards [(e i).open_target.mem_nhds hx] with y hy
    simpa [W,weight,hy] using su ((e i).symm y)
  have df (j i:I) (x:E d) (hx:x∈(e i).target):DifferentiableAt ℝ (W j i) x:=
    (reg j i x hx).congr_of_eventuallyEq (weight_at (e i) (ρ j) hx)
  refine ⟨W,(fun i j=>common (e i) (e j) R),(fun i j=>(e j) ∘ (e i).symm),?_,
    (fun i j=>common_image (e i) (e j) R),(fun i j=>common_inj (e i) (e j) R),rc.trans,
    (fun k i=>weight_ae (e i) _ (co k)),?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun i j=>(common_open (e i) (e j) rc.op).measurableSet
  · intro k i;apply Eventually.of_forall;intro x;by_cases hi:x∈(e i).target <;> simp [W,weight,hi,bd]
  · intro i;apply Eventually.of_forall;intro x nx
    exact (pop i x (by by_contra no;exact nx (flux_of_zero (wz i x no)))).eq_of_nhds
  · intro i;apply Eventually.of_forall;intro x nz
    have hx:x∈(e i).target:=by by_contra no;exact nz (weight_zero _ _ no)
    exact ⟨fun j=>df j i x hx,pop i x hx⟩
  · intro i j;filter_upwards [rc.full i] with x r
    intro no;by_cases hi:x∈(e i).target
    · have nj:(e i).symm x∉(e j).source:=fun hj=>no ⟨hi,hj,r hi⟩
      have nz:ρ j ((e i).symm x)=0:=Function.notMem_support.mp
        (fun h=>nj (sub j (subset_tsupport _ h)))
      simp [W,weight,hi,nz]
    rw [flux_of_zero (wz i x hi),mul_zero]
  · intro i j;filter_upwards [rc.full j] with x r
    intro no;by_cases hj:x∈(e j).target
    · have nsub:(e j).symm x∉tsupport (ρ i):=fun h=>no ⟨hj,sub i h,r hj⟩
      have zz:= (weight_at (e j) (ρ i) hj).trans
        ((zero_near_of_not_tsupport nsub).comp_tendsto ((e j).continuousAt_symm hj))
      rw [flux_of_zero zz,mul_zero]
    rw [show W j j x=0 from weight_zero _ _ hj,zero_mul]
  · intro i j x hx;exact (weight_transport (e i) (e j) (ρ j) hx.1 hx.2.1).eq_of_nhds
  · intro i j x hx
    let φ: E d→E d := (e i) ∘ (e j).symm
    obtain ⟨dd,k,A,h,kill,hh,hg⟩:=rc.charts i j x hx
    have dh: DifferentiableAt ℂ φ x:= rc.trans j i x hx
    have dz:=weight_transport (e i) (e j) (ρ i) hx.1 hx.2.1
    rw [flux_germ P dz hg,testedFlux_gauge _ P A kill h _ x (fun a=>(dd a).1.comp x dh) (fun a=>(hh a).1)
      (fun a=>(dd a).2) (fun a=>(hh a).2)]
    exact testedFlux_change _ P (g i) φ x (df i i _ ((e i).map_source hx.2.1)) (fun a=>(dd a).1) dh
end EAC.ResultI.StrictCone.Atlas15
end
