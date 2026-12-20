module

public import SKR102ModulationFourierMultiplier
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Measure.OpenPos

@[expose] public section


noncomputable section
open MeasureTheory Filter Set AddCircle
open scoped Topology
namespace SK

abbrev R102UnitCircle := AddCircle (1:ℝ)
local instance r102CirclePositive : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

def r102ComplexLagSlice (Y : C(R102UnitCircle×R102UnitCircle,ℂ)) (v : R102UnitCircle) :
    C(R102UnitCircle,ℂ) :=
  Y.comp ⟨fun s=>(s,s+v),continuous_id.prodMk (continuous_id.add continuous_const)⟩

theorem r102_unit_circle_character (k : ℤ) (v : ℝ) :
    fourier (-k) (v : R102UnitCircle) = r102ClockCharacter k v := by
  rw [fourier_coe_apply,r102ClockCharacter]
  congr 1
  push_cast
  ring

private theorem r102_fourier_translate (F : C(R102UnitCircle,ℂ)) (v : R102UnitCircle) (k : ℤ) :
    fourierCoeff (fun s:R102UnitCircle=>F (s-v)) k =
      fourier (-k) v * fourierCoeff F k := by
  let G := fun s : R102UnitCircle=>(fourier (-k) s)*F (s-v)
  calc
    _ = ∫ s,G s ∂haarAddCircle := rfl
    _ = ∫ s,G (s+v) ∂haarAddCircle := (integral_add_right_eq_self G v).symm
    _ = _ := by
      rw [fourierCoeff,←integral_const_mul]
      apply integral_congr_ae
      apply ae_of_all
      intro s
      simp only [G,add_sub_cancel_right,smul_eq_mul,fourier_apply,zsmul_add,toCircle_add,
        Circle.coe_mul]
      ring

theorem r102_even_lag_fourier_product_zero
    (Y : C(R102UnitCircle×R102UnitCircle,ℂ)) (v : ℝ) (k : ℤ) (hk : k≠0) {c : ℂ}
    (h : ∀ s : R102UnitCircle,Y (s,s+(v:R102UnitCircle))+Y (s-(v:R102UnitCircle),s)=c) :
    (1+r102ClockCharacter k v) * fourierCoeff (r102ComplexLagSlice Y (v:R102UnitCircle)) k=0 := by
  let t := (v:R102UnitCircle)
  let F := r102ComplexLagSlice Y t
  let F' : C(R102UnitCircle,ℂ) := F.comp ⟨fun s=>s-t,continuous_id.sub continuous_const⟩
  have hF : (F : R102UnitCircle→ℂ)+(F' : R102UnitCircle→ℂ)=fun s=>c := by
    funext s
    change Y (s,s+t)+Y (s-t,(s-t)+t)=c
    rw [sub_add_cancel]
    exact h s
  have fi : Integrable F haarAddCircle := F.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have fj : Integrable F' haarAddCircle := F'.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hc : fourierCoeff (fun _ : R102UnitCircle=>c) k=0 := by
    have zz : (fun _ : R102UnitCircle=>c)=fun s=>c * fourier (0:ℤ) s := by
      funext s
      rw [fourier_zero,mul_one]
    rw [zz,fourierCoeff.const_mul,fourierCoeff_fourier,Pi.single_eq_of_ne hk,mul_zero]
  have a := congrFun (fourierCoeff.add fi fj) k
  rw [hF,hc] at a
  change 0 = fourierCoeff F k+fourierCoeff (fun s:R102UnitCircle=>F (s-t)) k at a
  rw [r102_fourier_translate,r102_unit_circle_character] at a
  rw [add_mul,one_mul]
  exact a.symm

private theorem r102_fourier_lag_constant (F : C(R102UnitCircle,ℂ))
    (h : ∀ k : ℤ,k≠0→fourierCoeff F k=0) (s : R102UnitCircle) :
    F s = fourierCoeff F 0 := by
  have hs : Summable (fourierCoeff F) :=
    summable_of_ne_finset_zero (s:= {0}) (fun k hk=>h k (by simpa using hk))
  have ht := (has_pointwise_sum_fourier_series_of_summable hs s).tsum_eq
  rw [tsum_eq_single 0 (fun k hk=>by rw [h k hk,zero_smul]),fourier_zero,smul_eq_mul,mul_one] at ht
  exact ht.symm

/-- The literal even two-pin identity forces stationarity. Every
nonzero simultaneous rotation Fourier mode vanishes on all generic
lags, and continuity removes the same countable exceptional lags. -/
theorem r102_even_lag_identity_implies_stationarity
    (Y : C(R102UnitCircle×R102UnitCircle,ℂ))
    (hEven : ∀ᵐ v : ℝ ∂volume, ∃ c : ℂ, ∀ s : R102UnitCircle,
      Y (s,s+(v:R102UnitCircle))+Y (s-(v:R102UnitCircle),s)=c) :
    ∀ s t : R102UnitCircle,Y (s,t)=Y (0,t-s) := by
  have hprod (k : ℤ) (hk : k≠0) : ∀ᵐ v : ℝ ∂volume,
      (1+r102ClockCharacter k v)*fourierCoeff (r102ComplexLagSlice Y (v:R102UnitCircle)) k=0 := by
    filter_upwards [hEven] with v hv
    obtain ⟨c,hc⟩ := hv
    exact r102_even_lag_fourier_product_zero Y v k hk hc
  have hcoeff (k : ℤ) : ∀ᵐ v : ℝ ∂volume,k≠0→
      fourierCoeff (r102ComplexLagSlice Y (v:R102UnitCircle)) k=0 := by
    by_cases hk : k=0
    · exact ae_of_all _ (fun v h=> (h hk).elim)
    · have a := r102_clock_modulation_multiplier_cancel k hk (Measure.AbsolutelyContinuous.rfl)
        (hprod k hk)
      exact a.mono (fun v h _=>h)
  have uniform := ae_all_iff.mpr hcoeff
  intro s t
  let f := fun v : ℝ=>Y (s,s+(v:R102UnitCircle))
  let g := fun v : ℝ=>Y (0,(v:R102UnitCircle))
  have H : f=ᵐ[(volume : Measure ℝ)] g := by
    filter_upwards [uniform] with v hv
    have hs := r102_fourier_lag_constant (r102ComplexLagSlice Y (v:R102UnitCircle)) hv s
    have h0 := r102_fourier_lag_constant (r102ComplexLagSlice Y (v:R102UnitCircle)) hv 0
    change Y (s,s+(v:R102UnitCircle))=Y (0,(v:R102UnitCircle))
    simpa only [r102ComplexLagSlice,ContinuousMap.comp_apply,ContinuousMap.coe_mk,zero_add]
      using hs.trans h0.symm
  have fc : Continuous f := Y.continuous.comp (continuous_const.prodMk
    (continuous_const.add (AddCircle.continuous_mk' (1:ℝ))))
  have gc : Continuous g := Y.continuous.comp (continuous_const.prodMk
    (AddCircle.continuous_mk' (1:ℝ)))
  have eq := Measure.eq_of_ae_eq H fc gc
  obtain ⟨v,hv⟩ := QuotientAddGroup.mk_surjective (t-s)
  have e := congrFun eq v
  change Y (s,s+(v:R102UnitCircle))=Y (0,(v:R102UnitCircle)) at e
  change (v:R102UnitCircle)=t-s at hv
  have he : s+(t-s)=t := by abel
  rw [hv,he] at e
  exact e

#print axioms SK.r102_unit_circle_character
#print axioms SK.r102_even_lag_fourier_product_zero
#print axioms SK.r102_even_lag_identity_implies_stationarity
end SK

