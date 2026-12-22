module
public import WeightedPencilOldCharge16
public import WeightedProjectedFirstControl16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory Real
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16.AffineSlice
open Phase15 Count.HP.Path.Relative Count.HP.Path.Relative.Slab StrictCone StrictCone.Freeze15 Block16 Leaf16 Leaf16.First EACJensen16.OldGrowth
variable {n k:ℕ}{V:Set (Point n)}{K:Type}[Field K][Algebra ℂ K]{q:(Point n→ℂ)→ₐ[ℂ]K}
theorem shadow_meas {U:Set Plane}(op:IsOpen U){p:Plane→ℂ}(pc:ContinuousOn p U)(z:ℝ){ψ:Plane→ℝ}(sm:Measurable ψ)(su:tsupport ψ⊆U):
    Measurable (fun x=>if ‖p x‖≤z then ENNReal.ofReal (ψ x) else 0):=by
  let E:=depthRegion U p z
  have eq:(fun x=>if ‖p x‖≤z then ENNReal.ofReal (ψ x) else 0)=E.indicator (fun x=>ENNReal.ofReal (ψ x)):=by
    funext x;by_cases inU:x∈U
    · by_cases d:‖p x‖≤z <;>simp [E,depthRegion,inU,d]
    · have n:ψ x=0:=image_eq_zero_of_notMem_tsupport (fun g=>inU (su g))
      simp [E,depthRegion,inU,n]
  exact eq ▸ (ENNReal.measurable_ofReal.comp sm).indicator (depthRegion_meas op pc z)
theorem integrated_split (w:WeightedContact V)(A:Rows k n)(F:LaurentOver (baseRing q (noneRows n)) k)(M:Presentation n k)
    (h:Ring w)(v:Fin 2→ℝ)(R Q:ℝ)(c t:ℂ)(m:ℕ){U T:Set Plane}(op:IsOpen U)(tu:T⊆U)(rad:T⊆closedBall (planeCenter v) R)
    (ψ:Plane→ℝ)(pm:Measurable ψ)(cap:∀p∈T,1≤ψ p)(su:tsupport ψ⊆U)
    (af:AnalyticOnNhd ℂ (printedPlane w (noneRows n) A F t) U)
    (act:∀p∈U,¬printedPlane w (noneRows n) A F t=ᶠ[𝓝 p]0)
    (apr:ContinuousOn (fun p:Plane=>atom w c (vecClock (t,p)) h 0) U)
    (hit:∀p∈T,‖ambientRead A M t (jointPhysical w (vecClock (t,p)))‖≤exp (-Q*lineScale w.a t)):
    let P:=printedPlane w (noneRows n) A F t
    let prior:=fun p:Plane=>atom w c (vecClock (t,p)) h 0
    pencilMass c P T≤(∫⁻u,firstBadMass w A F M h v R Q c u t m)+
      ∫⁻u,fullTestedMass (equation (shear c) u) P (fun p=>if ‖prior p‖≤exp (-(m:ℝ)*depth t) then ENNReal.ofReal (ψ p) else 0):=by
  intro P prior
  let η:=fun p=>if ‖prior p‖≤exp (-(m:ℝ)*depth t) then ENNReal.ofReal (ψ p) else 0
  have su':support η⊆U:=by intro x hx;by_contra no;have z:=image_eq_zero_of_notMem_tsupport (fun ht=>no (su ht));exact hx (by simp [η,z])
  have mm:=full_test_meas (shear c) op af (fun x m _=>act x m) (shadow_meas op apr _ pm su) su'
  change pencilMass c P T≤(∫⁻u,firstBadMass w A F M h v R Q c u t m)+∫⁻u,fullTestedMass (equation (shear c) u) P η
  rw [←lintegral_add_right' (fun u=>firstBadMass w A F M h v R Q c u t m) mm]
  exact lintegral_mono (fun u=>split_charge w A F M h v R Q c u t m tu rad ψ cap su af hit)
end EAC.ResultI.Weighted15.Divisor16.AffineSlice
end
