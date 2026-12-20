module
public import SKColdPhysicalCyclicNormalization
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set Finset
open scoped ENNReal Classical
namespace SKCold.Winding

theorem periodizedBath_add_integer (β : ℝ) (K : ℝ→ℝ) (t : ℝ) (j : ℤ) :
    periodizedBath β K (t+(j:ℝ)*β)=periodizedBath β K t := by
  unfold periodizedBath
  calc
    _ = ∑' k : ℤ,K (t+((k+j:ℤ):ℝ)*β) := by
      apply tsum_congr
      intro k
      congr 1
      push_cast
      ring
    _ = _ := (Equiv.addRight j).tsum_eq (fun k=>K (t+(k:ℝ)*β))

private theorem even_abs_eval {K : ℝ→ℝ} (he : Function.Even K) (x : ℝ) :
    K |x|=K x := by
  by_cases hx : 0≤x
  · rw [abs_of_nonneg hx]
  · rw [abs_of_neg (lt_of_not_ge hx),he]

private theorem neg_le_bath_peak {K : ℝ→ℝ} (he : Function.Even K)
    (hm : AntitoneOn K (Ici (0:ℝ))) (x : ℝ) :
    K x≤K 0 := by
  rw [←even_abs_eval he x]
  exact hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr (abs_nonneg _)) (abs_nonneg _)

/-- Uniform convergence of the true periodized bath on every compact
ordinary-time window; unlike the centered-only sector this also
contains actual ordered endpoint differences close to a full period. -/
theorem periodizedBath_continuous
    {β : ℝ} (hβ : 0<β) {K : ℝ→ℝ} (hC : Continuous K) (hI : Integrable K)
    (he : Function.Even K) (hn : ∀ t,0≤K t) (hm : AntitoneOn K (Ici (0:ℝ))) :
    Continuous (periodizedBath β K) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  let R := |t|+1
  have hR : 0<R := by dsimp [R]; positivity
  obtain ⟨M,hM⟩ := exists_nat_gt (2*R/β)
  let S : Finset ℤ := Finset.Icc (-(M:ℤ)) M
  let a (k : ℤ) := K |(β/2)*(k:ℝ)|
  let B (k : ℤ) := if k∈S then K 0 else a k
  have ha : Summable a := sampled_bath_real_summable (half_pos hβ) hI he hn hm
  have hBs : Summable B := by
    apply ha.congr_cofinite
    rw [Filter.EventuallyEq,Filter.eventually_cofinite]
    exact S.finite_toSet.subset (fun k hk=>by
      by_contra hk'
      exact hk (by dsimp only [B]; rw [if_neg (show k∉S from hk')]))
  have hbound (k : ℤ) {x : ℝ} (hx : x∈Icc (-R) R) :
      ‖K (x+(k:ℝ)*β)‖≤B k := by
    rw [Real.norm_eq_abs,abs_of_nonneg (hn _)]
    by_cases hk : k∈S
    · simpa only [B,if_pos hk] using neg_le_bath_peak he hm (x+(k:ℝ)*β)
    · rw [show B k=a k from if_neg hk,←even_abs_eval he (x+(k:ℝ)*β)]
      have hlarge : (M:ℝ)≤|(k:ℝ)| := by
        have hz : (M:ℤ)≤|k| := by
          by_contra h'
          have hi : |k| < (M:ℤ) := lt_of_not_ge h'
          have hI' := (abs_lt.mp hi)
          exact hk (Finset.mem_Icc.mpr ⟨hI'.1.le,hI'.2.le⟩)
        exact_mod_cast hz
      have ht : R≤(β/2)*|(k:ℝ)| := by
        have hp := (div_lt_iff₀ hβ).mp hM
        nlinarith [mul_le_mul_of_nonneg_right hlarge hβ.le]
      have hx' : |x|≤R := abs_le.mpr hx
      have htri : |(k:ℝ)*β|≤|x+(k:ℝ)*β|+|x| := by
        calc
          _ = |(x+(k:ℝ)*β)-x| := by congr 1; ring
          _ ≤ |x+(k:ℝ)*β-0|+|0-x| := abs_sub_le _ _ _
          _ = _ := by simp
      have h' : |(β/2)*(k:ℝ)|≤|x+(k:ℝ)*β| := by
        rw [abs_mul,abs_of_pos (half_pos hβ)]
        rw [abs_mul,abs_of_pos hβ] at htri
        nlinarith
      exact hm (mem_Ici.mpr (abs_nonneg _)) (mem_Ici.mpr (abs_nonneg _)) h'
  have hc : ContinuousOn (periodizedBath β K) (Icc (-R) R) := by
    unfold periodizedBath
    exact continuousOn_tsum (fun k => (hC.comp (continuous_id.add
      (continuous_const (y:=(k:ℝ)*β)))).continuousOn) hBs (fun k _ hx=>hbound k hx)
  exact hc.continuousAt (Icc_mem_nhds (by dsimp [R]; linarith [neg_abs_le t])
    (by dsimp [R]; linarith [le_abs_self t]))

/-- A uniform global bound for the original positive periodization,
obtained from its ordinary-time centered fundamental interval. -/
theorem periodizedBath_uniform_bounded
    {β : ℝ} (hβ : 0<β) {K : ℝ→ℝ} (hI : Integrable K)
    (he : Function.Even K) (hn : ∀ t,0≤K t) (hm : AntitoneOn K (Ici (0:ℝ))) :
    ∃ B : ℝ,0≤B ∧ ∀ t,|periodizedBath β K t|≤B := by
  let B := ∑' k : ℤ,K |(β/2)*(k:ℝ)|
  have hB := sampled_bath_real_summable (half_pos hβ) hI he hn hm
  refine ⟨B,tsum_nonneg fun k=>hn _,?_⟩
  intro t
  let j : ℤ := ⌊t/β+1/2⌋
  let s := t-(j:ℝ)*β
  have hs : s∈Icc (-β/2) (β/2) := by
    have hl := Int.floor_le (t/β+1/2)
    have hu := Int.lt_floor_add_one (t/β+1/2)
    have h := (le_div_iff₀ hβ).mp (show (j:ℝ)-1/2≤t/β by change (j:ℝ)≤t/β+1/2 at hl; linarith)
    have h' := (div_lt_iff₀ hβ).mp (show t/β<(j:ℝ)+1/2 by change t/β+1/2<(j:ℝ)+1 at hu; linarith)
    constructor <;> dsimp [s] <;> nlinarith
  have hP : periodizedBath β K t=periodizedBath β K s := by
    have ht : t=s+(j:ℝ)*β := by dsimp [s]; ring
    calc
      _ = periodizedBath β K (s+(j:ℝ)*β) := congrArg (periodizedBath β K) ht
      _ = _ := periodizedBath_add_integer β K s j
  rw [hP,periodizedBath,←Real.norm_eq_abs]
  have hDom := fun k : ℤ=>periodized_image_bound hβ he hn hm k hs
  have hSum : Summable (fun k : ℤ=>‖K (s+(k:ℝ)*β)‖) :=
    hB.of_norm_bounded (fun k=>by simpa only [norm_norm] using hDom k)
  exact (norm_tsum_le_tsum_norm hSum).trans (hSum.tsum_le_tsum hDom hB)

end SKCold.Winding
end

#print axioms SKCold.Winding.periodizedBath_add_integer
#print axioms SKCold.Winding.periodizedBath_continuous
#print axioms SKCold.Winding.periodizedBath_uniform_bounded
