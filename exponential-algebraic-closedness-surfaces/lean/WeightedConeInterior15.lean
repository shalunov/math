module
public import WeightedConeCoefficient15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ENNReal Classical
namespace EAC.ResultI.Weighted15

theorem cone_small_inner_ball {s:ℕ} (σ:Set (Fin s→ℝ))
    (scale:∀(t:ℝ),0<t→∀x∈σ,t • x∈σ) (inh:(interior σ).Nonempty)
    {R:ℝ} (rp:0<R):
    ∃(a:Fin s→ℝ) (c:ℝ),0<c ∧ ‖a‖+c≤R ∧ ball a (2*c)⊆σ:=by
  obtain ⟨x,hx⟩:=inh
  obtain ⟨r,rp',ballin⟩:=Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  let l:=R/(‖x‖+r+1)
  have pos:0<‖x‖+r+1:=by positivity
  have lp:0<l:=div_pos rp pos
  have leq:l*(‖x‖+r+1)=R:=div_mul_cancel₀ _ pos.ne'
  refine ⟨l • x,l*r/4,by positivity,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos lp];nlinarith [mul_nonneg lp.le rp'.le]
  · intro y hy
    have h:‖y-l•x‖<2*(l*r/4):=by simpa [mem_ball,dist_eq_norm] using hy
    have pre:l⁻¹•y∈ball x r:=by
      rw [mem_ball,dist_eq_norm,show l⁻¹•y-x=l⁻¹•(y-l•x) by rw [smul_sub,smul_smul,inv_mul_cancel₀ lp.ne',one_smul],
        norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr lp),←div_eq_inv_mul,div_lt_iff₀ lp]
      nlinarith [mul_pos lp rp']
    simpa [smul_smul,mul_inv_cancel₀ lp.ne'] using scale l lp _ (ballin pre)

def imPart {d:ℕ} (z:Vec d):Fin d→ℝ:=fun i=>(z i).im

theorem strip_im_bound {d:ℕ} (R:ℝ) {c ε:ℝ} (cp:0≤c) (ep:0≤ε) {w:Vec d}
    (hw:w∈stripBox Finset.univ R c ε):
    ‖imPart w‖≤c*ε ∧ ‖w-thin Finset.univ 0 w‖≤c*ε:=by
  have ib (i:Fin d):|(w i).im|≤c*ε:=by
    have h:=hw i (mem_univ i)
    simpa [stripRect,abs_le] using (show -(c*ε)≤(w i).im ∧ (w i).im≤c*ε from by simpa [stripRect] using h.2)
  have bb:=mul_nonneg cp ep
  constructor
  · exact (pi_norm_le_iff_of_nonneg bb).mpr fun i=>ib i
  · apply (pi_norm_le_iff_of_nonneg bb).mpr;intro i
    have re:((w-thin Finset.univ 0 w) i).re=0:=by simp [thin,thinCoord,Pi.sub_apply]
    rw [←Complex.abs_im_eq_norm.mpr re]
    simpa [thin,thinCoord,Pi.sub_apply] using ib i

end EAC.ResultI.Weighted15
end
