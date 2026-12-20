module

public import SKOriginalDrivenMatrix
public import SKClosedGraphCoordinate
public import SKRealSpectralHeat
public import SKFockCompactCoupled

@[expose] public section


noncomputable section
open Set Filter Finset
open scoped InnerProductSpace lp

namespace SK.PhysicalRenewal.Mehl
variable {J : Type*} [Fintype J]

private theorem graphWeight_one_le {Ω : J→ℝ} (hΩ : ∀j,0<Ω j) (q : J→ℕ) :
    1≤freeGraphWeight Ω q := by
  unfold freeGraphWeight
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => mul_nonneg (hΩ j).le (by positivity))

theorem graphInv_bound {Ω : J→ℝ} (hΩ : ∀j,0<Ω j) (q : J→ℕ) :
    |(freeGraphWeight Ω q)⁻¹|≤1 := by
  have h := graphWeight_one_le hΩ q
  rw [abs_of_nonneg (inv_nonneg.mpr (by linarith))]
  exact inv_le_one_of_one_le₀ h

/-- Genuine bounded inverse of the undriven number graph in a single
spin sector. It acts on every untruncated occupation coordinate. -/
def finiteBathGraphInv {Ω : J→ℝ} (hΩ : ∀j,0<Ω j) : FiniteBathFock J →L[ℝ] FiniteBathFock J :=
  realDiagonal (fun q => (freeGraphWeight Ω q)⁻¹) 1 zero_le_one (graphInv_bound hΩ)

theorem finiteBathGraphInv_at {Ω : J→ℝ} (hΩ : ∀j,0<Ω j) (x : FiniteBathFock J) (q : J→ℕ) :
    finiteBathGraphInv hΩ x q = (freeGraphWeight Ω q)⁻¹*x q := rfl

private theorem graphInv_weighted_coherent {Ω : J→ℝ} (hΩ : ∀j,0<Ω j) (z : J→ℝ) :
    finiteBathGraphInv hΩ (weightedFockCoherent (freeGraphWeight Ω) (freeGraph_coherent_mem hΩ) z) =
      finiteFockCoherent z := by
  apply lp.ext
  funext q
  rw [finiteBathGraphInv_at,finiteFockCoherent_at]
  change (freeGraphWeight Ω q)⁻¹*(freeGraphWeight Ω q*finiteFockAmplitude z q) = _
  have hpos : 0<freeGraphWeight Ω q := zero_lt_one.trans_le (graphWeight_one_le hΩ q)
  rw [←mul_assoc,inv_mul_cancel₀ hpos.ne',one_mul]

variable [DecidableEq J]

omit [DecidableEq J] in
private theorem weighted_coherent_bath {Ω : J→ℝ} (hΩ : ∀j,0<Ω j) (s : Bool) (z : J→ℝ) :
    originalSpinPlace s (weightedFockCoherent (freeGraphWeight Ω) (freeGraph_coherent_mem hΩ) z -
      finiteFockCoherent z) = SKFock.bathAction Ω (originalCoherentDom hΩ s z) := by
  apply lp.ext
  funext q
  rw [originalSpinPlace_at]
  change (if q.1=s then
      freeGraphWeight Ω q.2*finiteFockAmplitude z q.2-finiteFockAmplitude z q.2 else 0) =
    SKFock.energy Ω q*originalCoherentSection s z q
  rw [originalCoherent_coeff]
  by_cases hs : q.1=s
  · simp only [if_pos hs,one_mul,freeGraphWeight,SKFock.energy]
    ring
  · simp [hs]

private theorem weighted_coherent_inner {Ω : J→ℝ} (hΩ : ∀j,0<Ω j) (z w : J→ℝ) :
    ⟪finiteFockCoherent z,weightedFockCoherent (freeGraphWeight Ω) (freeGraph_coherent_mem hΩ) w -
      finiteFockCoherent w⟫_ℝ = (∑ j,Ω j*z j*w j)*Real.exp (∑ j,z j*w j) := by
  calc
    _ = ⟪originalCoherentSection false z,
      originalSpinPlace false (weightedFockCoherent (freeGraphWeight Ω) (freeGraph_coherent_mem hΩ) w -
        finiteFockCoherent w)⟫_ℝ := by
      unfold originalCoherentSection
      rw [originalSpinPlace_inner,if_pos rfl]
    _ = _ := by
      rw [weighted_coherent_bath hΩ,original_coherent_bath_inner hΩ,if_pos rfl,one_mul]

/-- Exact graph inclusion in the literal original diagonal Hamiltonian on
all physically displaced number-domain vectors. This proves genuine
operator identity on those vectors, not merely a coherent test matrix. -/
theorem original_driven_graph {Ω : J→ℝ} (hΩ : ∀j,0<Ω j) (g : J→ℝ) (s : Bool)
    (u : FiniteBathFock J) :
    ∃ x : SKFock.bathDomain Ω, (x:SKFock.Fock J)=displacedSpin Ω g s (finiteBathGraphInv hΩ u) ∧
      SKFock.coupled Ω hΩ 0 g x =
        displacedSpin Ω g s (u-(1+physicalElastic Ω g) • finiteBathGraphInv hΩ u) := by
  let W := (fockWeyl (physicalSpinShift Ω g s)).toContinuousLinearEquiv.toContinuousLinearMap
  let P := originalSpinPlaceL (J:=J) s
  let D := finiteBathGraphInv hΩ
  let T := P.comp (W.comp D)
  let S := P.comp (W.comp (ContinuousLinearMap.id ℝ (FiniteBathFock J) -
    (1+physicalElastic Ω g) • D))
  apply closed_graph_of_dense_coordinate (SKFock.original_selfAdjoint Ω hΩ 0 g).isClosed T S
    (weightedFockCoherent (freeGraphWeight Ω) (freeGraph_coherent_mem hΩ)) (finiteFock_freeGraph_dense hΩ) _ u
  intro z
  let c := weightedFockCoherent (freeGraphWeight Ω) (freeGraph_coherent_mem hΩ) z
  have hc : D c=finiteFockCoherent z := graphInv_weighted_coherent hΩ z
  apply (LinearPMap.mem_graph_iff _).mpr
  refine ⟨displacedSpinDom hΩ g s z,?_,?_⟩
  · change _ = displacedSpin Ω g s (D c)
    rw [hc,displacedSpinDom_coe]
  · let a := SKFock.coupled Ω hΩ 0 g (displacedSpinDom hΩ g s z)
    let d := displacedSpin Ω g s (c-(1+physicalElastic Ω g) • finiteFockCoherent z)
    change a = displacedSpin Ω g s (c-(1+physicalElastic Ω g) • D c)
    rw [hc]
    change a=d
    have h0 (r : Bool) (w : J→ℝ) :
        ⟪a-d,displacedSpin Ω g r (finiteFockCoherent w)⟫_ℝ=0 := by
      rw [show ⟪a-d,displacedSpin Ω g r (finiteFockCoherent w)⟫_ℝ =
        ⟪displacedSpin Ω g r (finiteFockCoherent w),a-d⟫_ℝ from real_inner_comm _ _,inner_sub_right]
      change ⟪displacedSpin Ω g r (finiteFockCoherent w),
        SKFock.coupled Ω hΩ 0 g (displacedSpinDom hΩ g s z)⟫_ℝ -
        ⟪displacedSpin Ω g r (finiteFockCoherent w),d⟫_ℝ=0
      rw [original_displaced_number_matrix,show d=displacedSpin Ω g s
        (c-(1+physicalElastic Ω g) • finiteFockCoherent z) by rfl,displacedSpin_inner]
      split
      · have hh : c-(1+physicalElastic Ω g) • finiteFockCoherent z =
            (c-finiteFockCoherent z)-physicalElastic Ω g • finiteFockCoherent z := by
          rw [add_smul,one_smul]
          abel
        rw [hh,inner_sub_right,real_inner_smul_right,finiteFock_gram,
          show c=weightedFockCoherent (freeGraphWeight Ω) (freeGraph_coherent_mem hΩ) z by rfl,
          weighted_coherent_inner hΩ]
        ring
      · simp
    exact sub_eq_zero.mp (displacedSpin_coherent_total Ω g (a-d) h0)

/-- Explicit, exact displaced occupation modes of the original physical
diagonal Hamiltonian, with no finite occupation cut. -/
theorem original_driven_mode {Ω : J→ℝ} (hΩ : ∀j,0<Ω j) (g : J→ℝ)
    (s : Bool) (q : J→ℕ) :
    ∃ x : SKFock.bathDomain Ω,
      (x:SKFock.Fock J)=displacedSpin Ω g s (lp.single 2 q 1) ∧
      SKFock.coupled Ω hΩ 0 g x =
        ((∑ j,Ω j*(q j : ℝ))-physicalElastic Ω g) • displacedSpin Ω g s (lp.single 2 q 1) := by
  let e : FiniteBathFock J := lp.single 2 q 1
  let t := freeGraphWeight Ω q
  have hD : finiteBathGraphInv hΩ (t • e)=e := by
    apply lp.ext
    funext r
    rw [finiteBathGraphInv_at,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
    by_cases h : r=q
    · subst r
      have ht : 0<t := zero_lt_one.trans_le (graphWeight_one_le hΩ q)
      change t⁻¹*(t*e q)=e q
      rw [←mul_assoc,inv_mul_cancel₀ ht.ne',one_mul]
    · have h0 : e r=0 := lp.single_apply_ne _ _ _ h
      simp [h0]
  obtain ⟨x,hx,ha⟩ := original_driven_graph hΩ g s (t • e)
  rw [hD] at hx ha
  refine ⟨x,hx,?_⟩
  rw [ha,←sub_smul]
  unfold displacedSpin
  rw [map_smul,map_smul]
  congr 1
  unfold t freeGraphWeight
  ring

#print axioms original_driven_graph
#print axioms original_driven_mode
end SK.PhysicalRenewal.Mehl
