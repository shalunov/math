module
public import WeightedPhysicalPullback16
public import WeightedWallCoefficient15
@[expose] public section
noncomputable section
open Set Filter Topology Function MeasureTheory
open scoped Classical ComplexConjugate ContDiff
namespace EAC.ResultI.Weighted15.Flat16
open StrictCone
variable {n:ℕ}
theorem slot_zero (t:Bool)(i:Fin n){f:Vec n→ℂ}(s:Smooth f)(c:HasCompactSupport f): (∫x,derivSlot t i f x)=0:=by
  have a(v:Vec n):(∫x,dir v f x)=0:=by
    have z:=StrictCone.compact_test_parts (μ:=volume) f (fun _=>1) v c (s.of_le (by simp)) contDiff_const
    simpa [dir] using z.symm
  have b(v:Vec n):Integrable (dir v f) volume:=((dir_smooth v s).continuous).integrable_of_hasCompactSupport (c.fderiv_apply ℝ v)
  have w(q:ℂ)(v:Vec n):(∫x,wop q v f x)=0:=by
    simp only [wop,integral_div,integral_add (b v) ((b _).const_mul q),integral_const_mul,a,mul_zero,add_zero,zero_div]
  cases t
  · simpa only [derivSlot,if_false,Bool.false_eq_true,dz_wop] using w (-Complex.I) (axis i)
  · simpa only [derivSlot,if_true,db_wop _ s] using w Complex.I (axis i)
theorem slot_parts (t:Bool)(i:Fin n){f g:Vec n→ℂ}(s:Smooth f)(h:Smooth g)(c:HasCompactSupport f):
    (∫x,f x*derivSlot t i g x)= -(∫x,derivSlot t i f x*g x):=by
  have z:=slot_zero t i (s.mul h) c.mul_right
  rw [derivSlot_mul t i s h,integral_add] at z
  · linear_combination z
  · exact ((derivSlot_smooth t i s).continuous.mul h.continuous).integrable_of_hasCompactSupport (derivSlot_compact t i c).mul_right
  · exact (s.continuous.mul (derivSlot_smooth t i h).continuous).integrable_of_hasCompactSupport c.mul_right
theorem twice (i j:Fin n){f g:Vec n→ℂ}(s:Smooth f)(h:Smooth g)(c:HasCompactSupport f):
    (∫x,f x*leviCoeff i j g x)=(∫x,leviCoeff i j f x*g x):=by
  have p:=slot_parts false i s (derivSlot_smooth true j h) c
  have q:=slot_parts true j (derivSlot_smooth false i s) h (derivSlot_compact false i c)
  rw [←derivSlot_comm false true i j s] at q
  change _= -(∫x,derivSlot false i f x*derivSlot true j g x) at p
  rw [q,neg_neg] at p;exact p
end EAC.ResultI.Weighted15.Flat16
end
