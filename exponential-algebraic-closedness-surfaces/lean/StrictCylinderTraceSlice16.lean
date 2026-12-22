module
public import StrictFourAbsIdentity16
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ContDiff ComplexConjugate
namespace EAC.ResultI.StrictCone.Newton16
open Weighted15 Weighted15.Fan
variable {n:ℕ}
def spaceIndex (i:Fin (n+1)):Normal14.BP n:=Fin.cases 0 (fun j=>X j) i
theorem freeze_indices (S:Set (Vec n))(π:Vec n→Vec 2)(p q:Fin 2→Fin (n+1))(t:ℂ)(h:Vec n→ℂ):
    cycleCoeff S π (fun i=>slicePoly t (X (p i))) (fun i=>slicePoly t (X (q i))) h=
    cycleCoeff S π (spaceIndex ∘ p) (spaceIndex ∘ q) h:=by
  have eq (i:Fin (n+1))(nz:i≠0):slicePoly t (X i)=spaceIndex i:=by
    refine Fin.cases (fun ne=>(ne rfl).elim) (fun j _=>?_) i nz;exact slice_X_succ _ _
  by_cases hp:∃i,p i=0
  · obtain ⟨i,hi⟩:=hp
    rw [cycleCoeff_constRow _ _ _ _ _ (.inl ⟨i,t,by simp [hi]⟩),
        cycleCoeff_constRow _ _ _ _ _ (.inl ⟨i,0,by simp [hi,spaceIndex]⟩)]
  by_cases hq:∃i,q i=0
  · obtain ⟨j,hj⟩:=hq
    rw [cycleCoeff_constRow _ _ _ _ _ (.inr ⟨j,t,by simp [hj]⟩),
        cycleCoeff_constRow _ _ _ _ _ (.inr ⟨j,0,by simp [hj,spaceIndex]⟩)]
  congr 1
  · exact funext (fun i=>eq _ (fun z=>hp ⟨_,z⟩))
  · exact funext (fun i=>eq _ (fun z=>hq ⟨_,z⟩))
def roomTrace (S:Set (Vec n))(π:Vec n→Vec 2)(p q:Fin 2→Fin (n+1))(h:Vec (n+1)→ℂ)(t:ℂ):ℂ:=
  cycleCoeff S π (spaceIndex ∘ p) (spaceIndex ∘ q) (h∘timePair t)
theorem roomTrace_compact (S:Set (Vec n))(π:Vec n→Vec 2)(p q:Fin 2→Fin (n+1))
    (h:Vec (n+1)→ℂ)(hc:HasCompactSupport h):HasCompactSupport (roomTrace S π p q h):=by
  apply HasCompactSupport.of_support_subset_isCompact (hc.image (continuous_apply (0:Fin (n+1))))
  intro t hx;by_contra out
  have no (z:Vec n):h (timePair t z)=0:=image_eq_zero_of_notMem_tsupport fun mem=>out ⟨_,mem,rfl⟩
  exact hx (by simp [roomTrace,Function.comp_def,no,cycleCoeff_zero])
/-- For each mixed spatial minor, an actual cylinder trace with a normalized
thin time kernel converges to the real time trace, including singular fibres. -/
theorem room_trace_slice {S:Set (Vec n)}(pr:ClosedPrime S)(up:¬AtLeast S id 3)(π:Vec n→Vec 2)
    (p q:Fin 2→Fin (n+1))(h:Vec (n+1)→ℂ)(hc:Continuous h)(hs:HasCompactSupport h):
    Tendsto (fun m=>cycleCoeff (cylinder S) (cylProjection π) (Fin.cons (X 0) (X∘p)) (Fin.cons (X 0) (X∘q))
      (fun y=>(thinKernel absKernel (width m) (timeIm y):ℂ)*h y))
      atTop (𝓝 (∫x:ℝ,roomTrace S π p q h (x:ℂ))):=by
  let J:=roomTrace S π p q h
  have jc:Continuous J:=slice_continuous S pr up π _ _ h hc hs
  have z:=thin_limit absKernel absKernel_smooth.continuous absKernel_integrable absKernel_unit J jc (roomTrace_compact S π p q h hs) width width_pos width_lim
  apply z.congr;intro m
  let k:=thinKernel absKernel (width m)
  have kc:Continuous k:=continuous_const.mul (absKernel_smooth.continuous.comp (continuous_id.div_const _))
  let f:=fun (y:Vec (n+1))=>(k (timeIm y):ℂ)*h y
  have cf:Continuous f:=(Complex.continuous_ofReal.comp (kc.comp timeIm.continuous)).mul hc
  rw [cycleCoeff_time S π (X∘p) (X∘q) f (coeffForm_integrable _ (cylinder_prime pr) (cylinder_dim_upper up) _ _ _ _ cf hs.mul_left)]
  apply integral_congr_ae;apply ae_of_all;intro t
  change k t.im • J t=cycleCoeff S π (fun j=>slicePoly t (X (p j))) (fun j=>slicePoly t (X (q j))) (f∘timePair t)
  rw [freeze_indices]
  change k t.im • cycleCoeff S π _ _ _=cycleCoeff S π _ _ (fun x=>(k t.im:ℂ)*(h∘timePair t) x)
  rw [cycleCoeff_const_mul,Complex.real_smul]
end EAC.ResultI.StrictCone.Newton16
end
