module
public import StrictPulseFrozen15
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Phase15
open EAC.ResultI.Count Count.HP Count.HP.Geo Count.HP.Uniform StrictCone StrictCone.Freeze15
variable {n k a d:ℕ} {V:Set (Point n)}
def negHead (v:Space k):Space (k+1):=Fin.cons 0 (fun i=> -v i)
theorem negative_weights {G:ℝ→Space k} (cg:unaryCurve G):unaryCurve (fun t=>negHead (G t)):=by
  intro i α U x t y hx ht hy
  cases i using Fin.cases with
  | zero=>exact Uniform.eq (c 0) hy
  | succ i=>
    apply plug (F:=fun _:Fin 0→ℝ=>fun t=>G t i) (cg i) hx ht (fun a v=> -v=y a)
    apply Uniform.eq _ (w hy)
    simpa only [zero_sub] using Uniform.sub (c 0) (fresh true U)
theorem physical_re_curve (w:WeightedContact V) (A:Rows k n) (b:Space 2) (cf:CodedPhysical w b) (K:ℝ)
    (g:ℝ→Space 2) (cg:unaryCurve g) (gb:∀ᶠ R in atTop,inBox (g R)):
    ∃G:ℝ→Space (k+1),unaryCurve G ∧ G=ᶠ[atTop]fun R=>negHead (realY w A (pathArg w.b K b R (g R))):=by
  let f:=fun z=>fun i=>Complex.I*addMap A (jointPhysical w z) i
  have code:CodedPuncturedAt f (Freeze15.center b):=coded_transform cf.2
    (fun _ y=>fun i=>Complex.I*addMap A y i) (fun _ yf i=>(Expr.const _).mul (add_terms A yf i))
  let D:Correction k 2 2:=⟨w.b,by have:=w.pos;have:=w.gap;omega,K,b,0,0,id,⟨1,fun _=>0,fun _ i=>Fin.elim0 i,fun _ i=>Fin.elim0 i⟩⟩
  obtain ⟨F,idf,hf⟩:=D.lift code g cg gb (1:Rows k k)
  refine ⟨fun R=>negHead (fun i=>(F R i).im),negative_weights hf,idf.mono (fun R e=>?_)⟩
  apply congrArg negHead;funext i
  simp only [e,add_one];change (Complex.I*addMap A (jointPhysical w (D.arg R (g R))) i).im=_
  simp [Complex.mul_im,realY,D,Correction.arg]
theorem corrected_lead {M:ℕ} (mp:0<M) (C:ℝ) (r:Space k) (Y:ℝ→Space k) (hit:∀ᶠ R in atTop,nearRay M C r R (Y R)):
    ∀i,Tendsto (fun R:ℝ=>Y R i/R^M) atTop (𝓝 (r i)):=by
  intro i;apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (.of_forall fun _=>dist_nonneg) _ (width_zero M mp C)
  filter_upwards [hit,eventually_gt_atTop (0:ℝ)] with R ok rp
  have power:0<R^M:=pow_pos rp M
  rw [Real.dist_eq,show Y R i/R^M-r i=(Y R i-R^M*r i)/R^M by field_simp,abs_div,abs_of_pos power,div_le_iff₀ power,mul_comm (width M C R) (R^M),scaled_width M C R rp]
  exact ok i
end EAC.ResultI.Phase15
end
