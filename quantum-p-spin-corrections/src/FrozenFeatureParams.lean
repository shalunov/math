module

public import FrozenFeatureTail

@[expose] public section

noncomputable section
open Filter Set
open scoped Topology
namespace Paper3.FrozenUpper

def defectRate (β Γ s A u d θ : ℝ) (k : ℕ) : ℝ :=
  2*β*A/(Real.sqrt k)+u*d+Real.log (activeMass β Γ u) + (k:ℝ)*High.h d/θ +
    cost (β*(s+2/Real.sqrt k)) θ

theorem rem_strict_cap {β s : ℝ} (hβ : 2*a<β) (hs : 0<s) (hs' : s<1) :
    rem (β*s) < rem β := by
  have hβ0 : 0<β := by linarith [a_pos]
  have hcap : 0<β*s := mul_pos hβ0 hs
  have hstr : β*s<β := by nlinarith only [mul_lt_mul_of_pos_left hs' hβ0]
  unfold rem
  rw [if_neg (not_le.mpr hβ)]
  by_cases h₁ : β*s≤2*a
  · rw [if_pos h₁,← a_sq]
    have h₀ := pow_le_pow_left₀ hcap.le h₁ 2
    have hh := mul_lt_mul_of_pos_right hβ a_pos
    nlinarith only [h₀,hh]
  · rw [if_neg h₁]
    exact sub_lt_sub_right (mul_lt_mul_of_pos_right hstr a_pos) _

/-- Select fixed slack parameters in the N-first regime, in the order k, u, then d. -/
theorem strict_defect_parameters {β Γ s A : ℝ} (hβ : 2*a<β) (hs : 0<s) (hs' : s<1) :
    ∃ θ k u d, 0<θ ∧ θ≤1 ∧ 0<k ∧ 0<u ∧ 0<d ∧ d<1/2 ∧ defectRate β Γ s A u d θ k < rem β := by
  have hβ0 : 0<β := by linarith [a_pos]
  obtain ⟨θ,hθ,hθ',hopt⟩ := (rem_min (mul_pos hβ0 hs)).1
  let gap := rem β - rem (β*s)
  have hg : 0<gap := sub_pos.mpr (rem_strict_cap hβ hs hs')
  have hδ : Tendsto (fun k : ℕ => 2/Real.sqrt (k:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  let f (x : ℝ) := β*A*x+cost (β*(s+x)) θ
  have hf : Continuous f := by unfold f cost; fun_prop
  have hlim : Tendsto (fun k : ℕ => f (2/Real.sqrt (k:ℝ))) atTop (𝓝 (rem (β*s))) := by
    have h0 : f 0 = rem (β*s) := by simpa [f] using hopt.symm
    rw [← h0]
    exact (hf.tendsto 0).comp hδ
  have hke := hlim.eventually_lt_const (show rem (β*s) < rem (β*s)+gap/3 by linarith)
  obtain ⟨k,hk,hkb⟩ := ((eventually_gt_atTop (0:ℕ)).and hke).exists
  have hkbound : 2*β*A/(Real.sqrt k)+cost (β*(s+2/Real.sqrt k)) θ < rem (β*s)+gap/3 := by
    have he : 2*β*A/(Real.sqrt k)+cost (β*(s+2/Real.sqrt k)) θ = f (2/Real.sqrt (k:ℝ)) := by
      unfold f
      ring
    rw [he]
    exact hkb
  have hu0 : Tendsto (fun x : ℝ => activeMass β Γ x) atTop (𝓝 1) := by
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.mul_const (Real.cosh (β*Γ)-1)).const_add 1
    simpa [activeMass] using h
  have hu1 : Tendsto (fun x : ℝ => Real.log (activeMass β Γ x)) atTop (𝓝 0) := by
    have h : Tendsto (fun x : ℝ => Real.log (activeMass β Γ x)) atTop (𝓝 (Real.log 1)) :=
      (Real.continuousAt_log (x:=1) one_ne_zero).tendsto.comp hu0
    simpa only [Real.log_one] using h
  obtain ⟨u,hu,hub⟩ := ((eventually_gt_atTop (0:ℝ)).and (hu1.eventually_lt_const (show 0<gap/3 by linarith))).exists
  let h (x : ℝ) := u*x+(k:ℝ)*High.h x/θ
  have hh : Continuous h := by
    unfold h
    exact (continuous_const.mul continuous_id).add ((continuous_const.mul Cut.entropy_cont).div_const _)
  have hh0 : h 0 = 0 := by simp [h,High.h]
  have hdlim : Tendsto h (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h' : Tendsto h (𝓝[>] (0:ℝ)) (𝓝 (h 0)) := (hh.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa only [hh0] using h'
  have hpos : ∀ᶠ d : ℝ in 𝓝[>] 0, 0<d := self_mem_nhdsWithin
  have hlt : ∀ᶠ d : ℝ in 𝓝[>] 0, d<1/2 := nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num))
  obtain ⟨d, hd, hd', hdb⟩ := (hpos.and (hlt.and (hdlim.eventually_lt_const
    (show 0<gap/3 by linarith)))).exists
  refine ⟨θ,k,u,d,hθ,hθ',hk,hu,hd,hd',?_⟩
  change u*d+(k:ℝ)*High.h d/θ < gap/3 at hdb
  unfold defectRate gap at *
  linarith

end Paper3.FrozenUpper
#print axioms Paper3.FrozenUpper.strict_defect_parameters
