module
public import WeightedAffineSliceFubini16
public import WeightedOldGateCost16
@[expose] public section
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 800000
open Set Filter Topology Metric Function MeasureTheory Complex
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16.AffineSlice
theorem four_good {bad:Set ℂ}(count:bad.Countable):∃c:ℂ,c∉bad∧c+1∉bad∧c-1∉bad∧c+I∉bad:=by
  let Z:=bad∪((fun c:ℂ=>c+1)⁻¹' bad)∪((fun c:ℂ=>c-1)⁻¹' bad)∪((fun c:ℂ=>c+I)⁻¹' bad)
  have cc:Z.Countable:=((count.union (count.preimage (add_left_injective 1))).union (count.preimage (fun _ _ h=>sub_left_inj.mp h))).union (count.preimage (add_left_injective I))
  obtain ⟨c,no⟩:=nonempty_compl.mpr (show Z≠univ from fun eq=>((measure_ball_pos volume (0:ℂ) zero_lt_one).not_ge (by rw [←show volume (univ:Set ℂ)=0 from eq ▸ cc.measure_zero volume];exact measure_mono (subset_univ _))))
  exact ⟨c,fun a=>no (Or.inl (Or.inl (Or.inl a))),fun a=>no (Or.inl (Or.inl (Or.inr a))),fun a=>no (Or.inl (Or.inr a)),fun a=>no (Or.inr a)⟩
def bil (χ:Plane→ℝ)(p a b:Plane):ℝ:=fderiv ℝ (fderiv ℝ χ) p a b+fderiv ℝ (fderiv ℝ χ) p (I • a) (I • b)
def cross (χ:Plane→ℝ)(p a b:Plane):ℝ:=bil χ p a b+bil χ p b a
theorem split_hermitian (χ:Plane→ℝ)(p a b:Plane)(x y:ℂ):
    curveLevi χ p (x • a+y • b)=‖x‖^2*curveLevi χ p a+‖y‖^2*curveLevi χ p b+
      (x.re*y.re+x.im*y.im)*cross χ p a b+(x.im*y.re-x.re*y.im)*cross χ p (I • a) b:=by
  have flip(t:ℂ)(v:Plane):I •(t • v)=(-t.im) • v+t.re • (I • v):=by rw [smul_smul,split_smul (I*t) v];simp
  unfold curveLevi cross bil;rw [smul_add,flip x a,flip y b,split_smul x a,split_smul y b];simp only [smul_smul,I_mul_I,neg_one_smul,
    map_add,map_smul,map_neg,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.neg_apply,smul_eq_mul,
    ←Complex.normSq_eq_norm_sq,Complex.normSq_apply];ring
def read (c:ℂ)(v:Plane):ℂ:=v.1+c*v.2
def coeff (c:ℂ)(χ:Plane→ℝ)(p:Plane):Fin 4→ℝ:=
    let a:Plane:=(1,0);let b:Plane:=(-c,1)
    let A:=curveLevi χ p a;let B:=curveLevi χ p b;let C:=cross χ p a b;let D:=cross χ p (I • a) b
    ![A-B,B/2+C/4-D/4,B/2-C/4-D/4,D/2]
def steps (c:ℂ):Fin 4→ℂ:=![c,c+1,c-1,c+I]
theorem read_levis (c:ℂ)(χ:Plane→ℝ)(p v:Plane):
    curveLevi χ p v=∑j:Fin 4,coeff c χ p j*‖read (steps c j) v‖^2:=by
  let a:Plane:=(1,0);let b:Plane:=(-c,1)
  let x:=read c v;let y:=v.2
  have de:x • a+y • b=v:=by apply Prod.ext <;> simp [x,y,a,b,read,smul_eq_mul] <;> ring
  have p1:read (c+1) v=x+y:=by unfold x y read;ring
  have m1:read (c-1) v=x-y:=by unfold x y read;ring
  have pi:read (c+I) v=x+I*y:=by unfold x y read;ring
  calc curveLevi χ p v=curveLevi χ p (x • a+y • b):=congrArg _ de.symm
       _=_:=by
         rw [split_hermitian,Fin.sum_univ_four]
         let A:=curveLevi χ p a;let B:=curveLevi χ p b;let C:=cross χ p a b;let D:=cross χ p (I • a) b
         change _=(A-B)*‖x‖^2+(B/2+C/4-D/4)*‖read (c+1) v‖^2+(B/2-C/4-D/4)*‖read (c-1) v‖^2+(D/2)*‖read (c+I) v‖^2
         rw [p1,m1,pi];dsimp only [A,B,C,D]
         simp only [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.I_mul_re,Complex.I_mul_im]
         ring
end EAC.ResultI.Weighted15.Divisor16.AffineSlice
end
