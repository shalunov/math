module
public import OrdinaryFullStrip16
public import WeightedPrescribedAtlas15
public import WeightedCylinderJacobian15
@[expose] public section
noncomputable section
open Set Filter Topology Metric Module MeasureTheory MvPolynomial
open scoped Classical ENNReal
namespace EAC.ResultI.StrictCone.Newton16
open EAC.Tropical Ordinary16 Toric16.General16 Normal14 Weighted15 Density Freeze15
variable {d e n:ℕ} {S:Set (Vec n)} {π:Vec n→Vec e}
theorem frame_point_mass (w:Vec n→ℝ≥0∞)(K:Set (Vec n)){u:Vec e}
    (hf:Nonempty (FiberFrame S π u)){z:Vec n}(zs:z∈S)(zu:π z=u)(zk:z∈K):
    w z≤frameTrace S π (mask K (fun g v=>w (g v)*detDensity (π∘g) v^2)) u:=by
  rw [frameTrace,dif_pos hf]
  let F:=Classical.choice hf
  have h:=F.good.self_of_nhds
  obtain ⟨i,hit⟩:z∈range (fun j=>F.g j u):=h.2.2 ▸ ⟨zs,zu⟩
  have eq:π∘F.g i=ᶠ[𝓝 u]id:=by
    filter_upwards [F.good] with y hy
    exact (show F.g i y∈S∩π ⁻¹' {y} from hy.2.2 ▸ ⟨i,rfl⟩).2
  have jac:detDensity (π∘F.g i) u=1:=by
    rw [detDensity,eq.fderiv_eq,fderiv_id];change ENNReal.ofReal ‖LinearMap.det (LinearMap.id (R:=ℂ) (M:=Vec e))‖=1;simp
  have one:mask K (fun g v=>w (g v)*detDensity (π∘g) v^2) (F.g i) u=w z:=by
    simp only [mask,hit,if_pos zk,jac,one_pow,mul_one]
  let G:=fun j:F.J=>mask K (fun g v=>w (g v)*detDensity (π∘g) v^2) (F.g j) u
  calc w z=G i:=one.symm
       _≤∑j,G j:=Finset.single_le_sum (f:=G) (fun j _=>bot_le) (Finset.mem_univ i)
theorem frame_ae_rows (S:Set (Vec n))(pr:ClosedPrime S)(dim:¬AtLeast S id (e+1))
    (A:Rows e n)(dom:Dominant S (addMap A)): ∀ᵐu:Vec e,Nonempty (FiberFrame S (addMap A) u):=by
  let P:=fun i=>rowPolynomial (A i)
  have eq:(fun x:Vec n=>fun i=>eval x (P i))=addMap A:=by funext x i;exact eval_row _ _
  obtain ⟨D,nd,_,ok⟩:=prescribed_projection_atlas S pr dim P (eq ▸ dom)
  rw [eq] at ok;filter_upwards [generic_polynomial_ae _ (fun _=>volume) D nd] with u hu using ok u hu
def sliceTrace (S:Set (Vec n))(A:Rows 2 n)(v:WeightCone n)(K:Set (Vec (n+1)))
    (w:WeightCone n→ℝ≥0∞)(t:ℂ)(u:Vec 2):ℝ≥0∞:=
  frameTrace S (addMap A) (mask ((timePair t) ⁻¹' K)
    (fun g b=>w (realVector (g b+t • liftWeight v))*detDensity (addMap A∘g) b^2)) u
/-- Lower bound from one physical sheet in the actual, degree-weighted
trace, independent of the other sheets and their multiplicities. -/
theorem slice_area_lower (A:Rows 2 n)(v:WeightCone n)(K:Set (Vec (n+1)))(w:WeightCone n→ℝ≥0∞)(t:ℂ)
    (hf:∀ᵐu:Vec 2,Nonempty (FiberFrame S (addMap A) u))(s:Vec 2→Vec n)
    (Ω:Set (Vec 2))(om:MeasurableSet Ω)(c:ℝ≥0∞)
    (inside:∀y∈Ω,let x:=chartAt A s v y t
      x∈S ∧ addMap A x=shiftBase A v y t ∧ timePair t x∈K ∧ c≤w (realVector (displaced A s v y t))):
    c*volume Ω≤∫⁻u,sliceTrace S A v K w t u:=by
  let T:=fun u:Vec 2=>u+t • integralRows A (liftWeight v)
  have tp:MeasurePreserving T (volume:Measure (Vec 2)) volume:=measurePreserving_add_right _ _
  have ms:MeasurableSet (T ⁻¹' Ω):=tp.measurable om
  have low:∀ᵐu:Vec 2, u∈T ⁻¹' Ω→c≤sliceTrace S A v K w t u:=by
    filter_upwards [hf] with u fu hu
    obtain ⟨xs,px,kin,lb⟩:=inside (T u) hu
    have same:shiftBase A v (T u) t=u:=add_sub_cancel_right _ _
    exact lb.trans (frame_point_mass (fun x=>w (realVector (x+t • liftWeight v))) _ fu xs (px.trans same) kin)
  calc _=∫⁻(_u:Vec 2) in T ⁻¹' Ω,c:=by rw [setLIntegral_const,tp.measure_preimage om.nullMeasurableSet]
       _≤∫⁻u in T ⁻¹' Ω,sliceTrace S A v K w t u:=lintegral_mono_ae ((ae_restrict_iff' ms).mpr low)
       _≤_:=setLIntegral_le_lintegral _ _
end EAC.ResultI.StrictCone.Newton16
end
