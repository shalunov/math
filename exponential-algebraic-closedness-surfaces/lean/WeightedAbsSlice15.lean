module
public import WeightedAbsIdentity15
public import WeightedAbsVariation15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ComplexConjugate
namespace EAC.ResultI.Weighted15.Fan
variable {n:ℕ} {I J:Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

theorem displaced_abs_hessian {S:Set (Vec n)} (pr:ClosedPrime S) (up:¬AtLeast S id 3) (π:Vec n→Vec 2)
    (cl:CycleClosed (cylinder S) (cylProjection π)) (f:Vec (n+1)→ℂ) (fs:Smooth f) (fc:HasCompactSupport f)
    (A:I→Vec n→L[ℂ]ℂ) (B:J→Vec n→L[ℂ]ℂ) (a:I→ℝ) (b:J→ℝ)
    {ε δ:ℝ} (ep:0<ε) (e1:ε≤1) (dp:0<δ) (d1:δ≤1):
    hessTest (cylinder S) (cylProjection π) timeAbs f (wall (displace A a) ε) (wall (displace B b) δ)=
       (1/2:ℂ)*(∫t:ℝ,leviAction S π emptyRows emptyRows (f∘timePair (t:ℂ)) (wall A ε) (wall B δ)):=by
  let V:=cylinder S;let σ:=cylProjection π;let A':=displace A a;let B':=displace B b
  let H:=wall A' ε;let G:=wall B' δ;let p:=fun i:Fin (n+1)=>fun _:Fin 1=>(X i:Normal14.BP (n+1))
  have cp:ClosedPrime V:=cylinder_prime pr
  have cu:¬AtLeast V id 4:=cylinder_dim_upper up
  have test (i j:Fin (n+1)):Tendsto (fun m=>leviAction V σ (p i) (p j) (fun y=>absWall (width m) y*leviCoeff i j f y) H G) atTop
      (𝓝 (leviAction V σ (p i) (p j) (fun y=>timeAbs y*leviCoeff i j f y) H G)):=by
    obtain ⟨C,cn,bd⟩:=abs_test_approximation cp cu σ cl (p i) (p j) A' B' _ (leviCoeff_smooth i j fs).continuous (leviCoeff_compact i j fc)
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le (g:=fun _:ℕ=>(0:ℝ)) tendsto_const_nhds (by simpa using width_lim.mul_const C)
      (fun _=>norm_nonneg _) (fun m=>bd ε δ _ ep e1 dp d1 (width_pos m))
  have lhs:Tendsto (fun m=>hessTest V σ (absWall (width m)) f H G) atTop (𝓝 (hessTest V σ timeAbs f H G)):=
    tendsto_finsetSum _ (fun j _=>tendsto_finsetSum _ (fun i _=>test i j))
  have rhs:=(displaced_slice S pr up π f fs.continuous fc A B a b ε δ absKernel absKernel_smooth.continuous absKernel_integrable absKernel_unit width width_pos width_lim).const_mul (1/2:ℂ)
  apply tendsto_nhds_unique lhs (rhs.congr fun m=>?_)
  exact (abs_smooth_identity cp cu cl f H G fs (wall_smooth ..) (wall_smooth ..) fc (width_pos m)).symm
end EAC.ResultI.Weighted15.Fan
end
