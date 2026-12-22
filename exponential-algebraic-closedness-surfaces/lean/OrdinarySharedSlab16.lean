module
public import OrdinarySlabMass16
public import OrdinaryPositiveMean16
@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory CompactlySupportedContinuousMap
open scoped Classical ENNReal CompactlySupported
namespace EAC.ResultI.StrictCone.Newton16
open Weighted15 Fan EAC.Tropical Ordinary16 Toric16.General16 Normal14
variable {n d:ℕ}{W:Set (Point (d+2))}{L:Layout W d}{X:Set (Vec (d+2))}
theorem compact_test_mass {p:ℕ}(K V:Set (Vec p))(kc:IsCompact K)(vo:IsOpen V)(sub:K⊆V):
    ∃g:C_c(Vec p,ℝ), tsupport g⊆V ∧ (∀x,0≤g x) ∧ ∀μ:Measure (Vec p), IsFiniteMeasureOnCompacts μ →
      μ K ≤ ENNReal.ofReal (∫x,g x ∂μ):=by
  obtain ⟨f,one,comp,sup,unit⟩:=exists_continuousMap_one_of_isCompact_subset_isOpen kc vo sub
  refine ⟨⟨f,comp⟩,sup,fun x=>(unit x).1,?_⟩
  intro μ fin;letI:=fin
  change μ K ≤ ENNReal.ofReal (∫x,f x ∂μ)
  rw [ofReal_integral_eq_lintegral_ofReal (f.continuous.integrable_of_hasCompactSupport comp) (ae_of_all _ (fun x=>(unit x).1))]
  calc _=∫⁻_ in K,(1:ℝ≥0∞) ∂μ:=by simp
       _≤∫⁻x in K,ENNReal.ofReal (f x) ∂μ:=setLIntegral_mono' kc.measurableSet (fun x hx=>by rw [show f x=1 from one hx];simp)
       _≤_:=setLIntegral_le_lintegral _ _
def safeRegion (n:ℕ):Set (Vec (n+1)):={z|tailVec z≠0 ∧ timeIm z≠0}
theorem safeRegion_open (n:ℕ):IsOpen (safeRegion n):=by
  apply IsOpen.inter
  · exact isOpen_ne_fun (continuous_pi (fun i=>continuous_apply i.succ)) continuous_const
  · exact isOpen_ne_fun timeIm.continuous continuous_const
theorem quarter_subset_safe {K:Set (Vec (n+1))}{S:Set (Vec n)}
    (h:∀z∈K,tailVec z∈S ∧ tailVec z≠0 ∧ (z 0).re≠0):quarter (n+1) '' K⊆safeRegion n:=by
  rintro _ ⟨z,zk,rfl⟩
  obtain ⟨_,nz,nt⟩:=h z zk
  refine ⟨?_,?_⟩
  · change Complex.I • tailVec z≠0;exact smul_ne_zero Complex.I_ne_zero nz
  · change (Complex.I*z 0).im≠0;simpa [Complex.mul_im] using nt
/-- A genuinely positive time-diagonal of every common Gram realization,
on a compact support avoiding both the cone vertex and the zero time wall. -/
theorem Catalogue.shared_positive_slab (C:Catalogue L)(m:Model W d)(ih:Fin d)(hx:ClosedPrime X)(dim:¬AtLeast X id 3)
    (cone:∀x∈X,∀c:ℂ,c≠0→c • x∈X)(gd:GoodDirection W X)(D:Set (WeightCone (d+2)))(den:Dense D):
    ∃(A:Rows 2 (d+2))(i:Occupied C.occ),Indep A ∧ Dominant X (addMap A) ∧ i.val.2.val.range=(realRows A).ker ∧
    ∃v∈D,∃g:C_c(Vec ((d+2)+1),ℝ), tsupport g⊆safeRegion (d+2) ∧ (∀z,0≤g z) ∧
    ∀(T:TraceBank (cylinder X) (cylinderLinear (integralRows A).toContinuousLinearMap))
      (U:Ultrafilter ℕ), (U:Filter ℕ)≤atTop → ∀G:GramBank U C A (timeShear v) T, 0<∫x,G.diag 0 x *g x ∂G.μ:=by
  obtain ⟨A,i,hi,dom,jp,v,vd,K,kc,ks,r,rp,c,cp,low⟩:=C.displaced_energy m ih hx dim gd D den
  let J:=quarter ((d+2)+1) '' K
  obtain ⟨g,sup,nn,gm⟩:=compact_test_mass J (safeRegion _) (kc.image (quarter _).continuous) (safeRegion_open _) (quarter_subset_safe ks)
  refine ⟨A,i,hi,dom,jp,v,vd,g,sup,nn,?_⟩;intro T U late G
  let w:=min 1 (c*volume (ball (1:ℂ) r))
  have wf:w≠⊤:=(min_le_left ..).trans_lt (by simp : (1:ℝ≥0∞)<⊤) |>.ne
  have wp:0<w:=lt_min one_pos (ENNReal.mul_pos cp.ne' (measure_ball_pos volume _ rp).ne')
  apply G.positive_tail late (.inl (0,0,(0:Fin 4))) g nn (ENNReal.toReal_pos wp.ne' wf)
  filter_upwards [low,self_mem_nhdsWithin] with ε h (ep:0<ε)
  let μ:=measureRow C A (timeShear v) T ε (projRow 0)
  have lb:w≤μ J:=by
    calc w≤c*volume (ball (1:ℂ) r):=min_le_right .. 
         _=∫⁻(_t:ℂ) in ball (1:ℂ) r,c:=by rw [setLIntegral_const]
         _≤∫⁻t in ball (1:ℂ) r,∫⁻u,sliceTrace X A v K (fun z=>ENNReal.ofReal (C.coefficient i (commonQ C A i) ε z)) t u:=setLIntegral_mono' measurableSet_ball h
         _≤_:= (setLIntegral_le_lintegral _ _).trans (C.slab_mass X A i jp v K kc cone T ε)
  have fin:=measureRow_finite (cylinder_prime hx) (cylinder_dim_upper dim) C A (timeShear v) T ep (projRow 0)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (lb.trans (gm μ fin))).trans (le_of_eq (ENNReal.toReal_ofReal (integral_nonneg nn)))
end EAC.ResultI.StrictCone.Newton16
end
