module
public import ECCountMovingWidth16
@[expose] public section
noncomputable section
set_option maxHeartbeats 750000
open Set Filter Topology Metric Real MeasureTheory
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab StrictCone StrictCone.Freeze15 Block16 Leaf16
variable {n k:ℕ}{V:Set (Point n)}
theorem original_sparse_mass (w:WeightedContact V)(v:Fin 2→ℝ)(vi:imagCenter v∈w.O):
    ∃r>0,∀{χ:Plane→ℝ},ContDiff ℝ 2 χ→HasCompactSupport χ→∀β:ℝ,0≤β→∃L≥0,
    ∀(T U:Set Plane),MeasurableSet T→tsupport χ⊆T→T⊆ball (planeCenter v) r→
    ∀{k:ℕ}(e:Fin k↪Fin n),(∀i,scaleWeights w (e i)=w.b)→∀(S:Finset (Row k))(ne:S.Nonempty){d N C:ℕ},
    (∀u∈S,(∑j,|u j|)*((d+1:ℕ):ℤ)≤(C:ℤ)*N)→
    ∀(f g:ℂ→Vec 2→ℂ)(B:∀Y,PatchBank (vectorRead f Y) (regularCurve (vectorRead f Y) U)),
    (∀ᶠY:ℝ in atTop,(B Y).area T≤ENNReal.ofReal (β*Y^w.a))→
    (∀ᶠY:ℝ in atTop,fullTestedMass (vectorRead f Y) (vectorRead g Y) (fun x=>ENNReal.ofReal (χ x))≠⊤)→
    originalMassLimit w (selectRows e*w.U) S ne f g U B χ→
    ∀ε>0,∀ᶠY:ℝ in atTop,fullTestedMass (vectorRead f Y) (vectorRead g Y) (fun x=>ENNReal.ofReal (χ x))≤
      ENNReal.ofReal ((L*C*N/(d+1)+ε)*(Y^w.a*Y^w.b)):=by
  obtain ⟨r,rp,c,cp,all⟩:=source_width_collar w v vi
  refine ⟨r,rp,?_⟩;intro χ sc hc β bp
  obtain ⟨h,hp,lev⟩:=spatial_levi_bound sc hc
  refine ⟨c*h*β,by positivity,?_⟩;intro T U tm su sub k e wt S ne d N C wid f g B area fin mass ε ep
  let H:=sourceHeight w (selectRows e*w.U) S ne
  let M(Y:ℝ):=fullTestedMass (vectorRead f Y) (vectorRead g Y) (fun x=>ENNReal.ofReal (χ x))
  let I(Y:ℝ):=∫x,H Y ((B Y).point x)*curveLevi χ ((B Y).point x) ((B Y).vel x) ∂(B Y).paramVolume
  have limit:Tendsto (fun Y:ℝ=>((2*Real.pi)*(M Y).toReal/Y^w.b-I Y)/Y^w.a) atTop (𝓝 0):=mass
  filter_upwards [all,area,fin,limit.eventually (eventually_lt_nhds ep),eventually_gt_atTop (0:ℝ)] with Y bound ar mf small yp
  let k₀:ℝ:=c*C*N/(d+1)
  have kp:0≤k₀:=by dsimp [k₀];positivity
  have ib:=((B Y).bounded_action tm su hp kp lev (H Y) (fun x m=>bound e wt S ne wid x (sub m))).trans (mul_le_mul_right ar _)
  rw [←ENNReal.ofReal_mul (mul_nonneg kp hp)] at ib
  have ii:I Y≤k₀*h*(β*Y^w.a):=(le_abs_self _).trans ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp ib)
  have ineq:= (div_lt_iff₀ (pow_pos yp w.a)).mp small
  have ud:2*Real.pi*(M Y).toReal/Y^w.b < ε*Y^w.a + k₀*h*(β*Y^w.a):=by linarith
  have comb := (div_lt_iff₀ (pow_pos yp w.b)).mp ud
  have one:1≤2*Real.pi:=by linarith [Real.two_le_pi]
  have mm:(M Y).toReal≤2*Real.pi*(M Y).toReal:=by simpa only [one_mul] using mul_le_mul_of_nonneg_right one (M Y).toReal_nonneg
  change M Y≤_
  change M Y≠⊤ at mf
  rw [←ENNReal.ofReal_toReal mf]
  apply ENNReal.ofReal_le_ofReal
  apply (mm.trans comb.le).trans_eq
  dsimp [k₀];ring
end EAC.ResultI.Weighted15.Divisor16
end
