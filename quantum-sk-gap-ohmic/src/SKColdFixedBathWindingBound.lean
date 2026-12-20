module
public import SKColdPhysicalCenteredWinding

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ENNReal Classical
namespace SKCold.Winding

/-- Uniform total physical renewal mass in the strict-bath regime, and
its actual centered geometry. The h factor is already in the kernel. -/
theorem physicalRenewal_uniform_mass_centered {Γ : ℝ} (hΓ : 0<Γ) {K : ℝ → ℝ}
    (hI : Integrable K) (he : Function.Even K) (hn : ∀ t,0≤K t)
    (hm : AntitoneOn K (Ici (0:ℝ))) (hs : (∫ t,K t)<Γ) :
    ∃ h₀ : ℝ, 0<h₀ ∧ ∃ B : ℝ≥0∞, B≠∞ ∧
      ∀ h : ℝ, 0<h → h≤h₀ → Centered (physicalRenewal Γ K h) ∧ mass (physicalRenewal Γ K h)≤B := by
  obtain ⟨h₀,hh₀,_h₀1,A,ρ,hA,hρ,hM⟩ := physical_strict_mesh_margin hΓ hI he hn hm hs
  have hρf : (1-ρ : ℝ≥0∞)⁻¹≠∞ := ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hρ).ne'
  refine ⟨h₀,hh₀,A*(1-ρ)⁻¹,ENNReal.mul_ne_top hA hρf,?_⟩
  intro h hh hfine
  let F := physicalFree Γ h
  let Q := physicalBath K h
  let P := latticeConv Q F
  obtain ⟨hF,hP⟩ := hM h hh hfine
  have hFf := ne_top_of_le_ne_top hA hF
  have hPf := ne_top_of_le_ne_top (hρ.trans (by norm_num : (1:ℝ≥0∞)<∞)).ne hP
  have hQf : mass Q≠∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (physicalBath_mass hh hI he hn hm)
  have hQc : Centered Q := sample_centered hh fun _ ha _ hb hab=>ENNReal.ofReal_le_ofReal (hm ha hb hab)
  have hFc : Centered F := sample_centered hh ((freeProfile_anti hΓ).antitoneOn _)
  refine ⟨centered_renewal hFc (centered_conv hQc hFc hQf hFf) hFf hPf,?_⟩
  change mass (renewalKernel F P)≤A*(1-ρ)⁻¹
  unfold mass renewalKernel
  rw [ENNReal.tsum_comm]
  change (∑' n : ℕ,mass (convolutionSteps F P n))≤A*(1-ρ)⁻¹
  calc
    _ ≤ ∑' n : ℕ,A*ρ^n := ENNReal.tsum_le_tsum (fun n => by
      rw [mass_convolutionSteps]
      exact mul_le_mul' hF (pow_le_pow_left' hP n))
    _ = _ := by rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric]

private theorem centered_anti_nonneg {F : ℤ → ℝ≥0∞} (hF : Centered F)
    {x y : ℤ} (hx : 0≤x) (hxy : x≤y) : F y≤F x := by
  have hy : 0≤y := hx.trans hxy
  have h : (x.toNat:ℤ)≤(y.toNat:ℤ) := by
    simpa only [Int.toNat_of_nonneg hx,Int.toNat_of_nonneg hy] using hxy
  exact (by simpa only [Int.toNat_of_nonneg hx,Int.toNat_of_nonneg hy]
    using hF.2 (show x.toNat≤y.toNat by exact_mod_cast h))

/-- For the even cyclic mesh r=2q, all *nonzero* winding images fit
into two disjoint preceding signed half-period block rays. The estimate
uses only total mass and radial decrease of the actual renewal majorant:
no premise on the eventual line output. -/
theorem nonzeroWinding_halfPeriod_mass {h β : ℝ} {q : ℕ} (hh : 0<h)
    (hq : 0<q) (hβ : β=h*((2*q:ℕ):ℝ)) (z : ℤ) (hz : |(z:ℝ)|≤q)
    (F : ℤ → ℝ≥0∞) (hF : Centered F) :
    ENNReal.ofReal (β/2)*
      ((∑' k : ℕ,F (z+((2*q:ℕ):ℤ)*((k+1:ℕ):ℤ))/ENNReal.ofReal h) +
       (∑' k : ℕ,F (z-((2*q:ℕ):ℤ)*((k+1:ℕ):ℤ))/ENNReal.ofReal h)) ≤ mass F := by
  have hβq : β/2=h*q := by rw [hβ]; push_cast; ring
  have hh₁ : (0:ℝ)<h*((1:ℕ):ℝ) := by simpa only [Nat.cast_one,mul_one] using hh
  have hZl : -(q:ℤ)≤z := by exact_mod_cast (abs_le.mp hz).1
  have hZu : z≤(q:ℤ) := by exact_mod_cast (abs_le.mp hz).2
  have hQ (k : ℕ) : ((q*(k+1):ℕ):ℤ)≤(2*(q:ℤ))*(k+1)-(q:ℤ) := by
    push_cast
    nlinarith [show (0:ℤ)≤(q:ℤ)*(k:ℤ) by positivity]
  have hIdx (k : ℕ) : ((1+q*k+(q-1):ℕ):ℤ)=((q*(k+1):ℕ):ℤ) := by
    push_cast [Nat.cast_sub (show 1≤q from hq)]
    ring
  have hPos (k : ℕ) : F (z+((2*q:ℕ):ℤ)*((k+1:ℕ):ℤ)) ≤ F ((1+q*k+(q-1):ℕ):ℤ) := by
    rw [hIdx]
    apply centered_anti_nonneg hF (by positivity)
    push_cast
    have hj := hQ k
    push_cast at hj
    linarith
  have hNeg (k : ℕ) : F (z-((2*q:ℕ):ℤ)*((k+1:ℕ):ℤ)) ≤ F (-((1+q*k+(q-1):ℕ):ℤ)) := by
    rw [←hF.1 (z-((2*q:ℕ):ℤ)*((k+1:ℕ):ℤ)),hF.1 (((1+q*k+(q-1):ℕ):ℤ)),hIdx]
    apply centered_anti_nonneg hF (by positivity)
    push_cast
    have hj := hQ k
    push_cast at hj
    linarith
  have hf (a b : ℝ≥0∞) (hab : a≤b) : a/ENNReal.ofReal h≤b/ENNReal.ofReal h := by
    rw [div_eq_mul_inv,div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hab zero_le
  have hp := ENNReal.tsum_le_tsum (fun k => hf _ _ (hPos k))
  have hn := ENNReal.tsum_le_tsum (fun k => hf _ _ (hNeg k))
  exact (mul_le_mul_of_nonneg_left (add_le_add hp hn) zero_le).trans
    ((twoRayTerminalBlocks hh hq (Nat.succ_pos 0) hβq hh₁ hh₁ F hF).trans (tail_le_mass _ _ _))

end SKCold.Winding
end
#print axioms SKCold.Winding.physicalRenewal_uniform_mass_centered
#print axioms SKCold.Winding.nonzeroWinding_halfPeriod_mass
