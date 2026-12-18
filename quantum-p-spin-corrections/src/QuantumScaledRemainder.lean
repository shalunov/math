module

public import QuantumActionRemainder

@[expose] public section

open MeasureTheory Filter InformationTheory
open scoped ENNReal Topology
namespace FiniteOrderHelper.QuantumScore
open JumpVariance FreeQuantum

noncomputable def linearScore (β Γ : ℝ) (p : ℕ) (ν : Measure Paper3.Loop) :=
  (∫ w, score β Γ p w ∂ν) - (∫ w, score β Γ p w ∂(μ β Γ))

noncomputable def actionError (β Γ : ℝ) (p : ℕ) (ν : Measure Paper3.Loop) :=
  lawAction β p ν - lawAction β p (μ β Γ) - linearScore β Γ p ν

theorem scaled_remainder_bound {β Γ : ℝ} (hβ : 0<β) (hΓ : 0<Γ)
    (ν : Measure Paper3.Loop) [IsProbabilityMeasure ν]
    (hfin : klDiv ν (μ β Γ) ≠ ⊤) (n : ℕ) (hn : 2≤n) {K : ℝ} (hK : 0≤K)
    (hD : (klDiv ν (μ β Γ)).toReal ≤ K/((n:ℝ)+2)^2)
    (hD1 : (klDiv ν (μ β Γ)).toReal≤1) :
    ∃ B : ℝ, 0≤B ∧
      B = Real.exp (16*K)*(2*(1+2*(∫ w, (J w)^2*Real.exp (J w) ∂(μ β Γ))))*
        (2+4*Real.sqrt (κ β Γ))/4 ∧
      ((n:ℝ)+2)^2 * |actionError β Γ (n+2) ν| ≤
        K*B*((8/(kzero β Γ)^3+2/(kzero β Γ)^2)/Real.sqrt ((n:ℝ)+2) +
          (4/(kzero β Γ)^2)*Real.sqrt (K/((n:ℝ)+2)^2)) := by
  let p : ℝ := (n:ℝ)+2
  let a := kzero β Γ*p/2
  let s := Real.sqrt p
  let k := kzero β Γ
  let D := (klDiv ν (μ β Γ)).toReal
  let C₁ := 2*(1+2*(∫ w, (J w)^2*Real.exp (J w) ∂(μ β Γ)))
  let C₂ := 2+4*Real.sqrt (κ β Γ)
  let B := Real.exp (16*K)*C₁*C₂/4
  have h₁ : 0≤C₁ := by
    have hz : 0≤∫ w, (J w)^2*Real.exp (J w) ∂(μ β Γ) :=
      integral_nonneg fun _ => by positivity
    dsimp [C₁]
    linarith
  have h₂ : 0≤C₂ := by dsimp [C₂]; positivity
  have hB : 0≤B := by dsimp only [B]; positivity
  refine ⟨B,hB,rfl,?_⟩
  change p^2 * |actionError β Γ (n+2) ν| ≤ K*B*((8/k^3+2/k^2)/s+(4/k^2)*Real.sqrt (K/p^2))
  have hp : 0<p := by dsimp [p]; positivity
  have hp1 : 1≤p := by dsimp [p]; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hk : 0<k := kzero_pos hβ hΓ
  have ha : 0<a := by dsimp only [a]; change 0<k*p/2; positivity
  have hs : 0<s := Real.sqrt_pos.2 hp
  have hdn : 0≤D := ENNReal.toReal_nonneg
  have hd : p^2*D≤K := by rw [mul_comm]; exact (le_div_iff₀ (sq_pos_of_pos hp)).1 hD
  have hpd : p*D≤K := (mul_le_mul_of_nonneg_right (by nlinarith only [hp1,mul_nonneg hp.le (sub_nonneg.mpr hp1)]) hdn).trans hd
  have hR := physical_action_taylor hβ hΓ ν hfin hD1 n hn K hpd
  change |actionError β Γ (n+2) ν| ≤
    (1:ℝ)/2*(p*((n:ℝ)+1)/2*Real.exp (16*K)*C₁*C₂)*
      (D*(s/a^3+1/(2*s*a^2))+D*Real.sqrt D/a^2) at hR
  let Z := D*(s/a^3+1/(2*s*a^2))+D*Real.sqrt D/a^2
  have hZ : 0≤Z := by dsimp only [Z]; positivity
  have hfac : (1:ℝ)/2*(p*((n:ℝ)+1)/2*Real.exp (16*K)*C₁*C₂) = p*((n:ℝ)+1)*B := by
    dsimp only [B]
    ring
  rw [hfac] at hR
  have hpn : (n:ℝ)+1≤p := by dsimp [p]; linarith
  have hf : p*((n:ℝ)+1)*B ≤ p^2*B := by
    apply mul_le_mul_of_nonneg_right _ hB
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left hpn hp.le
  have hRs : |actionError β Γ (n+2) ν| ≤ p^2*B*Z := hR.trans (mul_le_mul_of_nonneg_right hf hZ)
  have hsp : s/p = 1/s := by
    apply (div_eq_div_iff hp.ne' hs.ne').2
    change Real.sqrt p * Real.sqrt p = 1*p
    rw [← pow_two,Real.sq_sqrt hp.le,one_mul]
  have he1 : p^2*(s/a^3) = (8/k^3)/s := by
    calc
      _ = (8/k^3)*(s/p) := by
        change p^2*(s/(k*p/2)^3) = (8/k^3)*(s/p)
        field_simp [hp.ne',hk.ne'] <;> ring
      _ = _ := by rw [hsp,one_div,←div_eq_mul_inv]
  have he2 : p^2*(1/(2*s*a^2)) = (2/k^2)/s := by
    dsimp only [a]
    change p^2*(1/(2*s*(k*p/2)^2)) = (2/k^2)/s
    field_simp [hp.ne',hk.ne',hs.ne'] <;> ring
  have he3 : p^2/a^2 = 4/k^2 := by
    dsimp only [a]
    change p^2/(k*p/2)^2 = 4/k^2
    field_simp [hp.ne',hk.ne'] <;> ring
  have hZEq : p^2*Z = D*((8/k^3+2/k^2)/s+(4/k^2)*Real.sqrt D) := by
    calc
      _ = D*(p^2*(s/a^3)+p^2*(1/(2*s*a^2))+(p^2/a^2)*Real.sqrt D) := by dsimp only [Z]; ring
      _ = _ := by rw [he1,he2,he3,add_div]
  have hd' : Real.sqrt D≤Real.sqrt (K/p^2) := Real.sqrt_le_sqrt hD
  have hh : (8/k^3+2/k^2)/s+(4/k^2)*Real.sqrt D ≤
      (8/k^3+2/k^2)/s+(4/k^2)*Real.sqrt (K/p^2) := by
    have hcoef : 0≤(4:ℝ)/k^2 := by positivity
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hd' hcoef)
  calc
    _ ≤ p^2*(p^2*B*Z) := mul_le_mul_of_nonneg_left hRs (sq_nonneg _)
    _ = p^2*B*(p^2*Z) := by ring
    _ = (p^2*D)*B*((8/k^3+2/k^2)/s+(4/k^2)*Real.sqrt D) := by rw [hZEq]; ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right hd hB) hh (by positivity) (by positivity)

theorem scaled_action_error {β Γ : ℝ} (hβ : 0<β) (hΓ : 0<Γ)
    (ν : ℕ → Measure Paper3.Loop) (K : ℝ) (hK : 0≤K)
    (h : ∀ᶠ p in atTop, IsProbabilityMeasure (ν p) ∧ klDiv (ν p) (μ β Γ)≠⊤ ∧
      (klDiv (ν p) (μ β Γ)).toReal≤K/(p:ℝ)^2) :
    Tendsto (fun p : ℕ => (p:ℝ)^2 * actionError β Γ p (ν p)) atTop (𝓝 0) := by
  let k := kzero β Γ
  let B := Real.exp (16*K)*(2*(1+2*(∫ w, (J w)^2*Real.exp (J w) ∂(μ β Γ))))*
    (2+4*Real.sqrt (κ β Γ))/4
  have hinv : Tendsto (fun p : ℕ => (Real.sqrt (p:ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hdiv : Tendsto (fun p : ℕ => K/(p:ℝ)^2) atTop (𝓝 0) := by
    have hv := (tendsto_inv_atTop_nhds_zero_nat (𝕜:=ℝ)).pow 2 |>.const_mul K
    simpa [div_eq_mul_inv, inv_pow] using hv
  have hlim : Tendsto (fun p : ℕ => K*B*((8/k^3+2/k^2)/Real.sqrt (p:ℝ) +
      (4/k^2)*Real.sqrt (K/(p:ℝ)^2))) atTop (𝓝 0) := by
    have hv := ((hinv.const_mul (8/k^3+2/k^2)).add (hdiv.sqrt.const_mul (4/k^2))).const_mul (K*B)
    simp only [Real.sqrt_zero,mul_zero,add_zero] at hv
    refine hv.congr (fun p => ?_)
    rw [← div_eq_mul_inv]
  rw [Metric.tendsto_nhds] at hlim ⊢
  intro ε hε
  filter_upwards [h,hlim ε hε,hdiv.eventually_lt_const (by norm_num : (0:ℝ)<1),
    eventually_ge_atTop 4] with p hp h2p h1p hp4
  obtain ⟨_,hpfin,hD⟩ := hp
  have hn : 2≤p-2 := by omega
  have hpn : p-2+2=p := by omega
  have hcast : ((p-2:ℕ):ℝ)+2=(p:ℝ) := by exact_mod_cast hpn
  obtain ⟨C,_,hC,hb⟩ := scaled_remainder_bound hβ hΓ (ν p) hpfin (p-2) hn hK
    (by simpa only [hcast] using hD) (hD.trans h1p.le)
  rw [hC,hcast,hpn] at hb
  simp only [Real.dist_eq,sub_zero,abs_mul,abs_of_nonneg (sq_nonneg (p:ℝ))]
  exact hb.trans_lt ((le_abs_self _).trans_lt (by simpa [Real.dist_eq] using h2p))

end FiniteOrderHelper.QuantumScore
#print axioms FiniteOrderHelper.QuantumScore.scaled_remainder_bound
#print axioms FiniteOrderHelper.QuantumScore.scaled_action_error
