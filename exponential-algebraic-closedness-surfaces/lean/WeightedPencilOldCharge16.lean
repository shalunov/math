module
public import WeightedPencilOrders16
@[expose] public section
noncomputable section
set_option maxHeartbeats 700000
open Set Filter Topology Algebra Metric Real Function MeasureTheory
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16.AffineSlice
open Phase15 Count.HP.Path.Relative Count.HP.Path.Relative.Slab StrictCone StrictCone.Freeze15 Block16 Leaf16 Leaf16.First Leaf16.Clock EACJensen16.Raw16 EACJensen16.OldGrowth
variable {n k:ℕ}{V:Set (Point n)}{K:Type}[Field K][Algebra ℂ K]{q:(Point n→ℂ)→ₐ[ℂ]K}
theorem split_charge (w:WeightedContact V)(A:Rows k n)(F:LaurentOver (baseRing q (noneRows n)) k)(M:Presentation n k)
    (h:Ring w)(v:Fin 2→ℝ)(R Q:ℝ)(c u t:ℂ)(m:ℕ){U T:Set Plane}(tu:T⊆U)(rad:T⊆closedBall (planeCenter v) R)
    (ψ:Plane→ℝ)(cap:∀p∈T,1≤ψ p)(su:tsupport ψ⊆U)(af:AnalyticOnNhd ℂ (printedPlane w (noneRows n) A F t) U)
    (hit:∀p∈T,‖ambientRead A M t (jointPhysical w (vecClock (t,p)))‖≤exp (-Q*lineScale w.a t)):
    let P:=printedPlane w (noneRows n) A F t
    let prior:=fun p:Plane=>atom w c (vecClock (t,p)) h 0
    fullTestedMass (equation (shear c) u) P (T.indicator (fun _=>1))≤
      firstBadMass w A F M h v R Q c u t m+
      fullTestedMass (equation (shear c) u) P (fun p=>if ‖prior p‖≤exp (-(m:ℝ)*depth t) then ENNReal.ofReal (ψ p) else 0):=by
  intro P prior
  let g:=pencilLift c u;let Z:=firstBadSet w A F M h v R Q c u t m
  let o:=fun s=>(analyticOrderAt (P∘g) s).toNat
  let η:=fun p=>if ‖prior p‖≤exp (-(m:ℝ)*depth t) then ENNReal.ofReal (ψ p) else 0
  have us:support η⊆U:=by intro p hp;apply su;apply subset_tsupport;intro z;apply hp;simp [η,z]
  rw [pencil_count (shear c) u af _ ((support_indicator_subset ..).trans tu),pencil_count (shear c) u af η us]
  change (∑'s,T.indicator (fun _=>(1:ℝ≥0∞)) (g s)*(o s:ℝ≥0∞))≤(∑'s:Z,(o s.val:ℝ≥0∞))+∑'s,η (g s)*(o s:ℝ≥0∞)
  rw [tsum_subtype Z (fun s:ℂ=>(o s:ℝ≥0∞)),←ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum;intro s
  by_cases ins:g s∈T
  · rw [indicator_of_mem ins,one_mul]
    by_cases old:‖prior (g s)‖≤exp (-(m:ℝ)*depth t)
    · apply le_trans _ (le_add_left le_rfl)
      have one:1≤η (g s):=by rw [show η (g s)=ENNReal.ofReal (ψ (g s)) from if_pos old];exact ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (cap _ ins)
      simpa only [one_mul] using mul_le_mul_left one (o s:ℝ≥0∞)
    · by_cases nz:0<o s
      · have root:P (g s)=0:=by
          by_contra hno
          have az:=((af _ (tu ins)).comp (ana_graph (shear c) u s)).analyticOrderAt_eq_zero.mpr hno
          change analyticOrderAt (P∘g) s=0 at az
          simp [o,az] at nz
        have mem:s∈Z:=⟨rad ins,nz,root,(lt_of_not_ge old).le,hit _ ins⟩
        rw [indicator_of_mem mem];exact le_add_right le_rfl
      · simp [Nat.eq_zero_of_not_pos nz]
  · simp [indicator_of_notMem ins]
end EAC.ResultI.Weighted15.Divisor16.AffineSlice
end
