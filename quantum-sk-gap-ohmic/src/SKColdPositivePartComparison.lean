module
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Tactic

@[expose] public section
noncomputable section
open Filter Set Topology Finset
open scoped Classical BigOperators
namespace SKCold.Winding

def totalPositivePart {ι : Type} [Fintype ι] (D : ι → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ i : ι,max (D i t) 0

/-- Positive-vector comparison, needed because Lebowitz bounds the signed
right derivative from above, not its absolute value. Applying norm Grönwall
directly would be invalid. The finite sum of positive parts satisfies the
scalar upper right-slope Grönwall condition. -/
theorem positivePart_comparison {ι : Type} [Fintype ι] {a b C : ℝ} (hC : 0≤C)
    (D D' : ι → ℝ → ℝ) (hCont : ∀ i, ContinuousOn (D i) (Icc a b))
    (hDer : ∀ t∈Ico a b, ∀ i, HasDerivAt (D i) (D' i t) t)
    (h0 : ∀ i,D i a≤0)
    (hBd : ∀ t∈Ico a b, ∀ i,D' i t≤C*totalPositivePart D t) :
    ∀ t∈Icc a b, ∀ i,D i t≤0 := by
  let S := totalPositivePart D
  let N : ℝ := Fintype.card ι
  let B := (N+1)*C
  have hS (t : ℝ) : 0≤S t := Finset.sum_nonneg fun i _ => le_max_right _ _
  have hN : 0≤N := by positivity
  have hN₁ : 0<N+1 := by linarith
  have hSc : ContinuousOn S (Icc a b) := by
    apply continuousOn_finsetSum _
    intro i _
    have heq : (fun x => max (D i x) 0)=(fun x => D i x ⊔ 0) := by
      funext x
      exact le_antisymm (max_le le_sup_left le_sup_right)
        (sup_le (le_max_left _ _) (le_max_right _ _))
    rw [heq]
    exact (hCont i).sup (continuousOn_const (c := (0:ℝ)))
  have hS₀ : S a≤0 := by
    unfold S totalPositivePart
    simp only [max_eq_right (h0 _),Finset.sum_const_zero,le_rfl]
  have hLim (t : ℝ) (ht : t∈Ico a b) (r : ℝ) (hr : B*S t<r) :
      ∃ᶠ z in 𝓝[>] t, (z-t)⁻¹*(S z-S t)<r := by
    let W := C*S t
    have hW : 0≤W := mul_nonneg hC (hS t)
    have hWlt : W<r/(N+1) := (lt_div_iff₀ hN₁).mpr (by
      unfold B at hr
      simpa only [W,mul_assoc,mul_left_comm,mul_comm] using hr)
    let q := (W+r/(N+1))/2
    have hq₁ : W<q := by dsimp [q]; linarith
    have hq₂ : q<r/(N+1) := by dsimp [q]; linarith
    have hq : 0<q := hW.trans_lt hq₁
    have hNr : N*q<r := by
      have hqNr : q*(N+1)<r := (lt_div_iff₀ hN₁).mp hq₂
      have hNq := mul_le_mul_of_nonneg_right (show N≤N+1 by linarith) hq.le
      rw [mul_comm q (N+1)] at hqNr
      exact hNq.trans_lt hqNr
    have hSl (i : ι) : ∀ᶠ z in 𝓝[>] t, (z-t)⁻¹*(D i z-D i t)<q := by
      have hd := (hasDerivAt_iff_tendsto_slope_left_right.mp (hDer t ht i)).2
      have he : ∀ᶠ z in 𝓝[>] t, slope (D i) t z<q :=
        hd (gt_mem_nhds ((hBd t ht i).trans_lt hq₁))
      simpa only [slope_def_module,smul_eq_mul] using he
    have hall : ∀ᶠ z in 𝓝[>] t, ∀ i, (z-t)⁻¹*(D i z-D i t)<q :=
      eventually_all.mpr hSl
    have hev : ∀ᶠ z in 𝓝[>] t, (z-t)⁻¹*(S z-S t)<r := by
      filter_upwards [hall,self_mem_nhdsWithin] with z hz hzt
      have hp : 0<z-t := sub_pos.mpr hzt
      have hi (i : ι) : max (D i z) 0-max (D i t) 0≤q*(z-t) := by
        have hsl : (D i z-D i t)/(z-t)<q := by
          rw [div_eq_mul_inv,mul_comm]
          exact hz i
        have hstep := (div_lt_iff₀ hp).mp hsl
        apply sub_le_iff_le_add.mpr
        apply max_le
        · linarith [le_max_left (D i t) 0]
        · exact add_nonneg (mul_nonneg hq.le hp.le) (le_max_right _ _)
      have hsum : S z-S t≤N*q*(z-t) := by
        unfold S totalPositivePart
        rw [←Finset.sum_sub_distrib]
        calc
          _ ≤ ∑ _i : ι,q*(z-t) := Finset.sum_le_sum fun i _ => hi i
          _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,N,mul_assoc]
      have hsl : (S z-S t)/(z-t)≤N*q := (div_le_iff₀ hp).mpr hsum
      rw [div_eq_mul_inv,mul_comm] at hsl
      exact hsl.trans_lt hNr
    let _ : (𝓝[>] t).NeBot := nhdsWithin_Ioi_neBot (le_refl t)
    exact hev.frequently
  have hAll : ∀ t∈Icc a b,S t≤0 := by
    have h := le_gronwallBound_of_liminf_deriv_right_le
      (f := S) (f' := fun t => B*S t) (K := B) (ε := 0) (δ := 0)
      hSc hLim hS₀ (fun t _ => le_of_eq (add_zero (B*S t)).symm)
    simpa only [gronwallBound_ε0_δ0] using h
  intro t ht i
  have hi : max (D i t) 0≤S t := Finset.single_le_sum
    (f := fun j => max (D j t) 0) (fun j _ => le_max_right _ _) (Finset.mem_univ i)
  exact (le_max_left _ _).trans (hi.trans (hAll t ht))

end SKCold.Winding
end
#print axioms SKCold.Winding.positivePart_comparison
