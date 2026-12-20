module

public import SKR102ActualRootedGaugeIfTag
public import SKR102OriginalRootedTaggedPass19Join

@[expose] public section


noncomputable section
open Micro Filter Set MeasureTheory SK.Next17 SK.PhysicalRenewal.Mehl
open scoped InnerProductSpace lp ENNReal Classical
namespace SK.Slab18

variable {n m : ℕ}
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

/-- Exact positive-mode rooted mgf of the original finite marked model. -/
theorem r102_original_actual_rooted_mgf (hn : 0<n) {Γ β t : ℝ}
    (hg : 0≤Γ) (ht : 0<t) (ht' : t<β) (g : Sample n)
    (a w : Fin (m+1)→ℝ) (ha : ∀ j,0<a j) (hw : ∀ j,0<w j)
    (v : Cube n) (θ : ℝ) :
    (∫ p,Real.exp (θ*(film v p 0-film v p t)) ∂tiltedPathLaw Γ β
      (∑ j,a j • probeMark (ht.trans ht') (w j)) g) ≤ tiltBill n Γ β θ := by
  apply r102_original_rooted_mgf_from_actual_tag hn hg ht ht' g a w hw v θ
  intro b e M lo hSpec hHeat
  obtain ⟨S,hS⟩ := finiteMode_spatial_unitary (rate_pos (n:=n) hw)
  have hK := rooted_pass19_static_raw (s:=t) (ht.trans ht') a w ha hw
  exact rooted_film_trace_pass19_quotient hn hg ht ht' g a w hw
    S hS hK v θ b e lo hSpec hHeat

/-- The actual unchanged fixed-mark exponential statics at every
summable positive oscillator mark. Start with nonempty finite mode
cutoffs (m+1), so no separate empty-mark kernel is needed. -/
theorem r102_original_ray_physical_static_positive_modes {Γ β : ℝ}
    (hg : 0≤Γ) (hb : 0<β) (u w : ℕ→ℝ) (hu : ∀ j,0<u j) (hw : ∀ j,0<w j)
    (hSum : Summable (fun j=>u j • probeMark hb (w j))) :
    RayPhysicalStatic Γ β (∑' j,u j • probeMark hb (w j)) := by
  let J (m : ℕ) := ∑ i ∈ Finset.range (m+1),u i • probeMark hb (w i)
  have hJ : Tendsto J atTop (nhds (∑' j,u j • probeMark hb (w j))) :=
    hSum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  apply r102_original_static_of_uniform_film_cutoffs hg hb hJ
  intro m n hn g v θ t ht
  have he := Fin.sum_univ_eq_sum_range (fun j : ℕ=>u j • probeMark hb (w j)) (m+1)
  change (∫ p,Real.exp (θ*(film v p 0-film v p t)) ∂tiltedPathLaw Γ β (J m) g)≤
    tiltBill n Γ β θ
  unfold J
  rw [←he]
  exact r102_original_actual_rooted_mgf hn hg ht.1 ht.2 g (fun i=>u i) (fun i=>w i)
    (fun i=>hu i) (fun i=>hw i) v θ

end SK.Slab18

