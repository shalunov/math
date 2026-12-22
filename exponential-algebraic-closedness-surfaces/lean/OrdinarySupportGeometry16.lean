module
public import OrdinaryTrueLocus16
public import WeightedComponentAction15
@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped Classical ENNReal
namespace EAC.ResultI.StrictCone.Newton16
open Weighted15 Fan EAC.Tropical Ordinary16 Toric16.General16 Normal14
variable {n d e:ℕ}{W:Set (Point n)}{X:Set (Vec n)}{L:Layout W d}
def rotateTail (x:Vec (n+1)):Vec n:=(-Complex.I) • tailVec x
def footprint (x:Vec (n+1)):Vec n×ℝ:=(rotateTail x,timeIm x)
theorem footprint_cont:Continuous (footprint (n:=n)):=((continuous_pi (fun i:Fin n=>continuous_apply i.succ)).const_smul (-Complex.I)).prodMk timeIm.continuous
theorem shear_foot (v:WeightCone n)(x:Vec (n+1)):
    realVector (phase (timeShear v) x)=realVector (rotateTail x)+timeIm x •v:=by
  rw [phase_re];ext k;change (x k.succ).im+v k*(x 0).im=(-Complex.I*x k.succ).re+(x 0).im*v k
  simp [Complex.mul_re];ring
theorem tilt_bound (A:Rows 2 n)(v:WeightCone n)(nz:realRows A v≠0):
    ∃c:ℝ,0≤c ∧ ∀x:Vec (n+1),realVector (phase (timeShear v) x)∈(realRows A).ker→|timeIm x|≤c*‖tailVec x‖:=by
  let a:WeightCone n→L[ℝ]WeightCone 2:=(realRows A).toContinuousLinearMap
  have vp:0<‖a v‖:=norm_pos_iff.mpr nz
  refine ⟨‖a‖/‖a v‖,div_nonneg (norm_nonneg _) vp.le,?_⟩
  intro x inc
  let u:=realVector (rotateTail x)
  have ub:‖u‖≤‖tailVec x‖:=by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr;intro k
    change |(-Complex.I*x k.succ).re|≤_
    simpa [Complex.mul_re] using (Complex.abs_im_le_norm (x k.succ)).trans (norm_le_pi_norm (tailVec x) k)
  have eq:a (u+timeIm x •v)=0:=by change realRows A (realVector (rotateTail x)+timeIm x •v)=0;rw [←shear_foot];exact inc
  rw [map_add,map_smul] at eq
  have id:timeIm x • a v= -(a u):=eq_neg_of_add_eq_zero_right eq
  have bd:|timeIm x| *‖a v‖≤‖a‖*‖tailVec x‖:=by
    calc _=‖timeIm x •a v‖:=(norm_smul ..).symm
         _=‖a u‖:=by rw [id,norm_neg]
         _≤_ :=(a.le_opNorm u).trans (mul_le_mul_of_nonneg_left ub (norm_nonneg _))
  apply (le_div_iff₀ vp).mpr at bd
  convert bd using 1 <;> ring
theorem Catalogue.support_world (C:Catalogue L)(m:Model W e)(ih:Fin d)(hx:ClosedPrime X)(dim:¬AtLeast X id 3)
    (cone:∀x∈X,∀c:ℂ,c≠0→c • x∈X)(no:¬OrdinarySheet W X):
    ∃D:Set (WeightCone n),IsOpen D ∧ Dense D ∧ ∃T:Set (Vec n),T.Finite ∧ ∀v∈D,∃c:ℝ,0≤c ∧
    (∀x∈C.traceLocus (cylinder X) (timeShear v),|timeIm x|≤c*‖tailVec x‖) ∧
    (∀x∈closure (C.traceLocus (cylinder X) (timeShear v)∩{y|timeIm y≠0}), timeIm x=0→tailVec x≠0→tailVec x∈weightedSat (fun _=>1) T):=by
  choose N ind plane using fun j:↥L.jets=>L.integralPlane j.val j.property
  let B:=Finset.univ.image N
  have ni:∀A∈B,Indep A:=by intro A ha;obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp ha;exact ind j
  obtain ⟨D,op,den,T,tf,lim⟩:=finite_zero_wall hx dim cone m.closed m.irred no B ni
  let D':=⋂j:↥L.jets,(↑(realRows (N j)).ker:Set (WeightCone n))ᶜ
  have nk(j:↥L.jets):(realRows (N j)).ker≠⊤:=by
    obtain ⟨x,hit⟩:=real_rank (N j) (ind j) (fun _=>1)
    intro top;have z:realRows (N j) x=0:=show x∈(realRows (N j)).ker from top ▸ Submodule.mem_top
    have bad:=congrFun (hit.symm.trans z) 0;norm_num at bad
  have op':IsOpen D':=isOpen_iInter_of_finite fun j=>(realRows (N j)).ker.closed_of_finiteDimensional.isOpen_compl
  have den':Dense D':=dense_iInter_of_isOpen (fun j=>(realRows (N j)).ker.closed_of_finiteDimensional.isOpen_compl) (fun j=>dense_compl_space _ (nk j))
  refine ⟨D∩D',op.inter op',den.inter_of_isOpen_left den' op,T,tf,?_⟩
  rintro v ⟨vd,vj⟩
  choose c cn bounds using fun j:↥L.jets=>tilt_bound (N j) v (mem_iInter.mp vj j)
  refine ⟨∑j,c j,Finset.sum_nonneg (fun j _=>cn j),?_,?_⟩
  · rintro x ⟨xs,hit⟩;obtain ⟨i,ci⟩:=mem_iUnion.mp hit
    let j:=i.val.2
    have live:=C.patch_regular m ih i.val.1 j i.property (N j) (plane j) (C.bank_carrier i ▸ ci)
    exact (bounds j x (regular_ker (N j) live)).trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum (f:=c) (fun j _=>cn j) (Finset.mem_univ j)) (norm_nonneg _))
  intro x cl zero nz
  let S:=⋃j:↥B,offWall W X j.val v
  have z:footprint x∈closure S:=by
    refine closure_minimal ?_ (isClosed_closure.preimage footprint_cont) cl
    rintro y ⟨⟨ys,hit⟩,nt⟩;obtain ⟨i,ci⟩:=mem_iUnion.mp hit
    let j:=i.val.2
    have jb:N j∈B:=Finset.mem_image.mpr ⟨j,Finset.mem_univ j,rfl⟩
    apply subset_closure;apply mem_iUnion.mpr;refine ⟨⟨N j,jb⟩,cone _ ys _ (neg_ne_zero.mpr Complex.I_ne_zero),nt,?_⟩
    change realVector (rotateTail y)+timeIm y • v∈closure (RegularFlat W (N j))
    rw [←shear_foot];exact C.patch_regular m ih i.val.1 j i.property (N j) (plane j) (C.bank_carrier i ▸ ci)
  have xs:tailVec x∈X:=by
    have ct:Continuous (Weighted15.tailVec (n:=n)):=continuous_pi (fun i=>continuous_apply i.succ)
    apply closure_minimal (t:=Weighted15.tailVec ⁻¹' X) _ ((StrictCone.prime_usual_closed hx).preimage ct) cl
    intro y hy;exact hy.1.1
  change (rotateTail x,timeIm x)∈closure S at z;rw [zero] at z
  have rn:rotateTail x≠0:=smul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) nz
  obtain ⟨a,at_,t,tn,eq⟩:=lim v vd (rotateTail x) (cone _ xs _ (neg_ne_zero.mpr Complex.I_ne_zero)) rn z
  refine ⟨a,at_,Complex.I*t,mul_ne_zero Complex.I_ne_zero tn,?_⟩
  have ee:=congrArg (fun u:Vec n=>Complex.I •u) eq
  simp only [rotateTail,smul_smul,mul_neg,Complex.I_mul_I,neg_neg,one_smul] at ee
  funext k;simpa only [Weighted15.weightScale,Pi.smul_apply,smul_eq_mul,pow_one] using congrFun ee k
end EAC.ResultI.StrictCone.Newton16
end
