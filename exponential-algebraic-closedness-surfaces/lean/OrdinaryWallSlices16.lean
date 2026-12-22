module
public import OrdinaryNormalJump16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Module MeasureTheory
open scoped Classical
namespace EAC.ResultI.StrictCone.Newton16
variable {d:ℕ}
def axis (i:Fin (d+1)):WeightCone (d+1):=Pi.single i 1
theorem insert_split (i:Fin (d+1))(t:ℝ)(y:WeightCone d):
    i.insertNth t y=i.insertNth 0 y+t • axis i:=by
  funext k;induction k using i.succAboveCases <;> simp [axis,Pi.single_apply]

def wallLift (f:Cut (d+1))(i:Fin (d+1))(v:WeightCone d)(t:ℝ):WeightCone (d+1):=
   i.insertNth ((t-f (i.insertNth 0 v))/f (axis i)) v
theorem wallLift_read (f:Cut (d+1))(i:Fin (d+1))(tr:f (axis i)≠0)(v:WeightCone d)(t:ℝ):
    f (wallLift f i v t)=t:=by
  unfold wallLift;rw [insert_split,map_add,map_smul,smul_eq_mul];field_simp;ring
theorem wallLift_cont (f:Cut (d+1))(i:Fin (d+1)):
    Continuous (fun z:WeightCone d×ℝ=>wallLift f i z.1 z.2):=by
  unfold wallLift;fun_prop (disch:=simp)

theorem wall_coordinates (f:Cut (d+1))(i:Fin (d+1))(tr:f (axis i)≠0)
    (G:WeightCone (d+1)→ℝ)(hi:Integrable G):
    (∫x,G x)=|((f (axis i))⁻¹)| * ∫y:WeightCone d,∫s:ℝ,G (wallLift f i y s):=by
  let E:=MeasurableEquiv.piFinSuccAbove (fun _:Fin (d+1)=>ℝ) i
  have mp:MeasurePreserving E.symm (volume.prod volume) volume:=(volume_preserving_piFinSuccAbove (fun _:Fin (d+1)=>ℝ) i).symm
  have ie:=mp.integrable_comp_of_integrable hi
  have idp (z:ℝ×WeightCone d):E.symm z=i.insertNth z.1 z.2:=by simp [E,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv]
  calc _=∫z:ℝ×WeightCone d,G (E.symm z) ∂volume.prod volume:=(mp.integral_comp' G).symm
       _=∫y:WeightCone d,∫s:ℝ,G (i.insertNth s y):=by simpa only [Function.comp_apply,idp] using integral_prod_symm (G∘E.symm) ie
       _=_:=by
         rw [←integral_const_mul];apply integral_congr_ae;apply ae_of_all;intro y
         let c:=f (axis i);let b:=f (i.insertNth 0 y)
         let H:=fun s=>G (wallLift f i y s)
         have eq (s:ℝ):G (i.insertNth s y)=H (c*s+b):=by
           dsimp [H,wallLift,c,b];rw [show (f (axis i)*s+f (i.insertNth 0 y)-f (i.insertNth 0 y))/f (axis i)=s by field_simp;ring]
         simp_rw [eq]
         have scale:=Measure.integral_comp_mul_left (fun s:ℝ=>H (s+b)) c
         rw [show (∫s:ℝ,H (s+b))=∫s:ℝ,H s from integral_add_right_eq_self H b] at scale
         simpa only [smul_eq_mul] using scale

theorem layer_coordinates (f:Cut (d+1))(i:Fin (d+1))(tr:f (axis i)≠0)
    (t:ℝ)(tp:0<t)(χ:ℝ→ℝ)(g:WeightCone (d+1)→ℝ)
    (hi:Integrable (fun x=>t⁻¹*χ (f x/t)*g x)):
    (∫x,t⁻¹*χ (f x/t)*g x)=|((f (axis i))⁻¹)| * ∫y:WeightCone d,∫s:ℝ,χ s*g (wallLift f i y (t*s)):=by
  rw [wall_coordinates f i tr _ hi];congr 1;apply integral_congr_ae;apply ae_of_all;intro y
  simp only [wallLift_read f i tr]
  let H:=fun s:ℝ=>t⁻¹*χ (s/t)*g (wallLift f i y s)
  have sc:=Measure.integral_comp_mul_left H t
  have eq (s:ℝ):H (t*s)=t⁻¹*(χ s*g (wallLift f i y (t*s))):=by simp [H,tp.ne',mul_assoc]
  simp_rw [eq] at sc
  rw [integral_const_mul,abs_of_pos (inv_pos.mpr tp),smul_eq_mul] at sc
  exact (mul_left_cancel₀ (inv_ne_zero tp.ne') sc).symm
end EAC.ResultI.StrictCone.Newton16
end
