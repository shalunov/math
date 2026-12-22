module
public import WeightedActionDilation15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ComplexConjugate
namespace EAC.ResultI.Weighted15.Fan
variable {n r:ℕ} {I J:Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
def width (m:ℕ):ℝ:=1/((m:ℝ)+1)
theorem width_pos (m:ℕ):0<width m:=by unfold width;positivity
theorem width_lim:Tendsto width atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
def wallCurrent (S:Set (Vec n)) (π:Vec n→Vec ((r+1)+1)) (p q:Fin r→Normal14.BP n)
    (f:Vec n→ℂ) (A:I→Vec n→L[ℂ]ℂ) (B:J→Vec n→L[ℂ]ℂ):ℂ:=
  limUnder atTop (fun m:ℕ=>leviAction S π p q f (wall A (width m)) (wall B (width m)))

theorem wall_current_limit (S:Set (Vec n)) (pr:ClosedPrime S) (up:¬AtLeast S id (((r+1)+1)+1))
    (π:Vec n→Vec ((r+1)+1)) (cl:CycleClosed S π) (p q:Fin r→Normal14.BP n)
    (f:Vec n→ℂ) (fs:Smooth f) (fc:HasCompactSupport f) (A:I→Vec n→L[ℂ]ℂ) (B:J→Vec n→L[ℂ]ℂ)
    (a b:ℕ→ℝ) (ap:∀m,0<a m) (bp:∀m,0<b m) (al:Tendsto a atTop (𝓝 0)) (bl:Tendsto b atTop (𝓝 0)):
    Tendsto (fun m=>leviAction S π p q f (wall A (a m)) (wall B (b m))) atTop (𝓝 (wallCurrent S π p q f A B)):=by
  obtain ⟨L,⟨C,cn,bd⟩,_⟩:=wall_exact_limit S pr up π cl p q f fs fc A B
  have all (a b:ℕ→ℝ) (ap:∀m,0<a m) (bp:∀m,0<b m) (al:Tendsto a atTop (𝓝 0)) (bl:Tendsto b atTop (𝓝 0)):
      Tendsto (fun m=>leviAction S π p q f (wall A (a m)) (wall B (b m))) atTop (𝓝 L):=by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le (g:=fun _:ℕ=>(0:ℝ)) tendsto_const_nhds (by simpa using (al.add bl).mul_const C)
      (fun _=>norm_nonneg _) (fun m=>bd _ _ (ap m) (bp m))
  unfold wallCurrent;rw [(all width width width_pos width_pos width_lim width_lim).limUnder_eq]
  exact all _ _ ap bp al bl

/-- Actual homogeneity of the limiting mixed current, even on singular fibers
and for disparate Newton-wall widths. Factors belonging to residual holomorphic
or antiholomorphic coordinate rows are retained. -/
theorem wall_current_dilation {S T:Set (Vec n)} (pr:ClosedPrime S) (pr':ClosedPrime T) (up:¬AtLeast S id (((r+1)+1)+1)) (up':¬AtLeast T id (((r+1)+1)+1))
    {π ρ:Vec n→Vec ((r+1)+1)} (cl:CycleClosed S π) (cl':CycleClosed T ρ)
    (s:Fin n→ℝ) (nz:∀i,(s i:ℂ)≠0) (U:Vec ((r+1)+1)≃L[ℂ]Vec ((r+1)+1))
    (mem:∀x,coordDil (fun k=>(s k:ℂ)) x∈T↔x∈S) (sq:∀x∈S,ρ (coordDil (fun k=>(s k:ℂ)) x)=U (π x))
    (p q:Fin r→Normal14.BP n) (c d:Fin r→ℂ)
    (hp:∀i x,eval (coordDil (fun k=>(s k:ℂ)) x) (p i)=c i*eval x (p i))
    (hq:∀i x,eval (coordDil (fun k=>(s k:ℂ)) x) (q i)=d i*eval x (q i))
    (A:I→Vec n→L[ℂ]ℂ) (B:J→Vec n→L[ℂ]ℂ) (a b:ℝ) (ap:0<a) (bp:0<b)
    (hA:∀i x,A i (coordDil (fun k=>(s k:ℂ)) x)=(a:ℂ)*A i x) (hB:∀i x,B i (coordDil (fun k=>(s k:ℂ)) x)=(b:ℂ)*B i x)
    (f:Vec n→ℂ) (fs:Smooth f) (fc:HasCompactSupport f):
    wallCurrent T ρ p q f A B=((a:ℂ)*b*(∏i,c i)*conj (∏i,d i))*wallCurrent S π p q (fun x=>f (coordDil (fun k=>(s k:ℂ)) x)) A B:=by
  let X:=coordEquiv (fun k=>(s k:ℂ)) nz
  let c₀:ℂ:=(a:ℂ)*b*(∏i,c i)*conj (∏i,d i)
  have smooth:Smooth (f∘X):=fs.comp (X.toContinuousLinearMap.restrictScalars ℝ).contDiff
  have compact:HasCompactSupport (f∘X):=fc.comp_homeomorph X.toHomeomorph
  have old:=wall_current_limit S pr up π cl p q (f∘X) smooth compact A B width width width_pos width_pos width_lim width_lim
  have new:=wall_current_limit T pr' up' ρ cl' p q f fs fc A B (fun m=>a*width m) (fun m=>b*width m)
    (fun m=>mul_pos ap (width_pos m)) (fun m=>mul_pos bp (width_pos m)) (by simpa using width_lim.const_mul a) (by simpa using width_lim.const_mul b)
  refine tendsto_nhds_unique new ((old.const_mul c₀).congr fun m=>?_ )
  exact (wall_action_dilation s nz U mem sq p q c d hp hq A B a b ap bp hA hB _ _ (width_pos m) (width_pos m) f).symm
end EAC.ResultI.Weighted15.Fan
end
