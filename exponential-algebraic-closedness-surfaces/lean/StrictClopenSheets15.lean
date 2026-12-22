module
public import TropicalComponentSyntax15
public import StrictAnalyticImplicit14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Phase15
open EAC.ResultI.Count Count.HP Count.HP.Geo Count.HP.Uniform Count.HP.Uniform.Component15 Count.HP.Uniform.SurfaceCount StrictCone
variable {d n:ℕ} {I J T:Type} [TopologicalSpace T]

/-- A continuous actual sheet can be isolated WITHOUT giving it a formula.
The simple-root condition is required only where candidate and actual values meet;
the candidate variety need not globally be finite etale, a covering, or connected. -/
theorem sheet_clopen (b:T→Vec d) (g h:T→ℂ) (bc:Continuous b) (gc:Continuous g) (hc:Continuous h)
    (P:(Vec d × ℂ) → ℂ) (gr:∀x,P (b x,g x)=0) (hr:∀x,P (b x,h x)=0)
    (regular:∀x,g x=h x→AnalyticAt ℂ P (b x,h x) ∧∃a:ℂ,a≠0 ∧HasDerivAt (fun y=>P (b x,y)) a (h x)):
    IsClopen {x | g x=h x}:=by
  refine ⟨isClosed_eq gc hc,isOpen_iff_mem_nhds.mpr (fun x eq=>?_)⟩
  obtain ⟨an,a,nz,der⟩:=regular x eq
  obtain ⟨f,_,_,_,uniq⟩:=analytic_simple_branch an (hr x) der nz
  have t₁:Tendsto (fun y=>(b y,g y)) (𝓝 x) (𝓝 (b x,h x)):=eq ▸ (bc.prodMk gc).continuousAt.tendsto
  have t₂:=(bc.prodMk hc).continuousAt (x:=x) |>.tendsto
  filter_upwards [t₁.eventually uniq,t₂.eventually uniq] with y eg eh
  exact (eg (gr y)).symm.trans (eh (hr y))

theorem vector_clopen [Finite J] (b:T→Vec d) (gc:J→T→ℂ) (hs:J→T→ℂ)
    (P:J→(Vec d × ℂ) → ℂ) (bc:Continuous b) (gcont:∀j,Continuous (gc j)) (hcont:∀j,Continuous (hs j))
    (gr:∀j x,P j (b x,gc j x)=0) (hr:∀j x,P j (b x,hs j x)=0)
    (regular:∀j x,gc j x=hs j x→AnalyticAt ℂ (P j) (b x,hs j x) ∧
        ∃a:ℂ,a≠0 ∧ HasDerivAt (fun y=>P j (b x,y)) a (hs j x)):
    IsClopen {x |∀j,gc j x=hs j x}:=by
  convert isClopen_iInter_of_finite (fun j=>sheet_clopen b (gc j) (hs j) bc (gcont j) (hcont j) (P j) (gr j) (hr j) (regular j)) using 1
  ext x;simp

theorem coded_sheet [NeZero n] [Fintype I] [Finite J] {Z:(I→ℝ)→Set (Space n)} (hz:Format false Z)
    (x:I→ℝ) (bound:∀z∈Z x,inBox z) (b:Z x→Vec d) (g h:J→Z x→ℂ)
    (P:J→(Vec d × ℂ) → ℂ) (bc:Continuous b) (gc:∀j,Continuous (g j)) (hc:∀j,Continuous (h j))
    (gr:∀j y,P j (b y,g j y)=0) (hr:∀j y,P j (b y,h j y)=0)
    (regular:∀j y,g j y=h j y→AnalyticAt ℂ (P j) (b y,h j y) ∧
        ∃a:ℂ,a≠0 ∧HasDerivAt (fun t=>P j (b y,t)) a (h j y)):
    Format false (fun _:Fin 0→ℝ=>Subtype.val '' (Set.ofPred (fun z : Z x => ∀ j, g j z = h j z))) :=by
  obtain ⟨N,K,D,bank⟩:=clopen_description hz
  obtain ⟨R,q,eq⟩:=bank x bound _ (vector_clopen b g h P bc gc hc gr hr regular)
  change group D R q = Subtype.val '' (Set.ofPred (fun z : Z x => ∀ j,g j z=h j z)) at eq
  rw [←eq]
  exact evalFormat (group_format D R) (fun i=>c (q i)) (fun i=>.var (.inr ⟨_,⟨i,rfl⟩,rfl⟩))
end EAC.ResultI.Phase15
end
