module
public import StrictPhysicalLevel15
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Phase15
open Count.HP StrictCone StrictCone.Freeze15
variable {d n k:ℕ} {V:Set (Point n)}
theorem unplot (b:Space d) (t:ℝ) (x:Space (d+k)):
    unpack (plotPoint b t⁻¹ (leftL d k x))=chartIn b (t,x):=by
  apply Prod.ext
  · change 1/((t⁻¹:ℝ):ℂ)=(t:ℂ);simp
  · rfl
theorem weighted_realization (w:WeightedContact V) (A:Rows k n) (b:Space 2) (z:ℝ×Space (2+k)) (nt:z.1≠0)
    (zero:physicalGap (fastSheet w A) b z=0):
    let arg:=plotPoint b z.1⁻¹ (leftL 2 k z.2)
    ∀i,(augmented b w.b A arg (jointPhysical w arg) i).re=z.1⁻¹^w.b*z.2 i:=by
  intro arg i
  have nz:(z.1:ℂ)≠0:=Complex.ofReal_ne_zero.mpr nt
  have u:unpack arg=chartIn b z:=unplot b _ _
  have time:arg 0=(z.1:ℂ):=congrArg Prod.fst u
  cases i using Fin.addCases with
  | left i=>
    simp only [augmented,Fin.append_left,time]
    have coord:arg i.succ=imagCenter b i+(z.2 (Fin.castAdd k i):ℂ):=rfl
    rw [coord,add_sub_cancel_left,←Complex.ofReal_pow,real_part_div,Complex.ofReal_re,div_eq_inv_mul,inv_pow]
  | right i=>
    have eq:addMap A (jointPhysical w arg)=((z.1:ℂ)^w.b)⁻¹ • fastSheet w A (chartIn b z):=by
      unfold jointPhysical;rw [show (unpack arg).1=(z.1:ℂ) from time,fast_eq _ _ _ nz]
      rw [u];rfl
    have value:(fastSheet w A (chartIn b z) i).re=z.2 (Fin.natAdd 2 i):=by
      have e:=congrFun zero i
      change z.2 (Fin.natAdd 2 i)-(fastSheet w A (chartIn b z) i).re=0 at e
      exact (sub_eq_zero.mp e).symm
    simp only [augmented,Fin.append_right,eq,Pi.smul_apply,smul_eq_mul]
    rw [←Complex.ofReal_pow,←Complex.ofReal_inv,Complex.re_ofReal_mul,value,inv_pow]
end EAC.ResultI.Phase15
end
