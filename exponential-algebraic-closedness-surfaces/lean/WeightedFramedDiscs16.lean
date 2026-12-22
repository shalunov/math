module
public import WeightedPlaneDiscs16
public import WeightedTrueProjection16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Classical
namespace EAC.ResultI.Weighted15.Divisor16
def unframe (p v q:ℂ × ℂ):ℂ × ℂ:=
  if v.2=0 then (q.2-p.2,(q.1-p.1)/v.1) else (q.1-p.1-(q.2-p.2)/v.2*v.1,(q.2-p.2)/v.2)
theorem unframe_analytic (p v q:ℂ × ℂ):AnalyticAt ℂ (unframe p v) q:=by
  change AnalyticAt ℂ (fun z=>unframe p v z) q
  by_cases e:v.2=0
  · simpa only [unframe,if_pos e,div_eq_mul_inv] using
      (AnalyticAt.prod (analyticAt_snd.sub analyticAt_const) ((analyticAt_fst.sub analyticAt_const).mul analyticAt_const) :
        AnalyticAt ℂ (fun z:ℂ × ℂ=>(z.2-p.2,(z.1-p.1)*v.1⁻¹)) q)
  · simpa only [unframe,if_neg e,div_eq_mul_inv] using
      (AnalyticAt.prod ((analyticAt_fst.sub analyticAt_const).sub (((analyticAt_snd.sub analyticAt_const).mul analyticAt_const).mul analyticAt_const)) ((analyticAt_snd.sub analyticAt_const).mul analyticAt_const) :
        AnalyticAt ℂ (fun z:ℂ × ℂ=>(z.1-p.1-(z.2-p.2)*v.2⁻¹*v.1,(z.2-p.2)*v.2⁻¹)) q)
theorem frame_right (p v:ℂ × ℂ)(vn:v≠0)(q:ℂ × ℂ):lineFrame p v (unframe p v q)=q:=by
  rcases p with ⟨a,b⟩;rcases v with ⟨c,d⟩;rcases q with ⟨x,y⟩
  by_cases dz:d=0
  · subst d;have cz:c≠0:=fun e=>vn (Prod.ext e rfl)
    simp [lineFrame,unframe,mate,cz]
  · simp [lineFrame,unframe,mate,dz,Prod.ext_iff];ring
def framedHomeo (p v:ℂ × ℂ)(vn:v≠0):(ℂ × ℂ) ≃ₜ (ℂ × ℂ) where
  toFun:=lineFrame p v
  invFun:=unframe p v
  right_inv:=frame_right _ _ vn
  left_inv q:=(lineFrame_bijective p v vn).1 (frame_right p v vn _)
  continuous_toFun:=continuous_iff_continuousAt.mpr fun z=>(lineFrame_analytic p v z).continuousAt
  continuous_invFun:=continuous_iff_continuousAt.mpr fun z=>(unframe_analytic p v z).continuousAt
theorem normalized_plane_germ {F:ℂ × ℂ → ℂ}{p:ℂ × ℂ}(an:AnalyticAt ℂ F p)
    (zero:F p=0)(non:¬F=ᶠ[𝓝 p] 0):∃v:ℂ × ℂ,∃ne:v≠0,
      Nonempty (DiscAtlas (F ∘ framedHomeo p v ne) 0 0):=by
  obtain ⟨v,vn,vert⟩:=transverse_line an zero non
  have pivot:lineFrame p v (0,0)=p:=by simp [lineFrame]
  refine ⟨v,vn,original_disc_atlas ?_ ?_ ?_⟩
  · change AnalyticAt ℂ (F ∘ lineFrame p v) (0,0)
    exact (pivot ▸ an).comp (lineFrame_analytic p v (0,0))
  · change F (lineFrame p v (0,0))=0;rw [pivot,zero]
  · change ¬(fun z:ℂ=>F (lineFrame p v (0,z))) =ᶠ[𝓝 0] (fun _=>0)
    change ¬(fun z:ℂ=>F (lineFrame p v (0,z))) =ᶠ[𝓝 0] (0:ℂ→ℂ)
    simpa only [lineFrame,zero_smul,add_zero] using vert
end EAC.ResultI.Weighted15.Divisor16
end
