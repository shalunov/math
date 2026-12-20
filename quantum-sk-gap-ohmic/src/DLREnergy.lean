module
public import DLRCells


/-! Exterior -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {Γ h T M τ : ℝ} {K : ℝ → ℝ} {μ ν : Measure PathP}

def signP (y : PathP) (t : ℝ) := sg (bitP y t)
theorem signUnitP (y : PathP) (t : ℝ) : |signP y t| = 1 := by simp [signP,sg,apply_ite abs]
theorem signMeasP (y : PathP) : Measurable (signP y) :=
  (show Measurable sg from Measurable.of_discrete).comp (bitPath y)

def outsideP (T : ℝ) (z : PathP) (t : ℝ) := if T < |t| then signP z t else 0
def exteriorP (K : ℝ → ℝ) (T : ℝ) (z : PathP) (t : ℝ) :=
  ∫ u, K u * outsideP T z (t-u)

theorem extAbs (p : Profile K) (T : ℝ) (z : PathP) (t u : ℝ) :
    ‖K u * outsideP T z (t-u)‖ ≤ K u := by
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (p.nn _),outsideP]
  split
  · rw [signUnitP,mul_one]
  · simpa using p.nn u

theorem extBound (p : Profile K) (T : ℝ) (z : PathP) (t : ℝ) :
    |exteriorP K T z t| ≤ ∫ u, K u := by
  rw [← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le p.int (ae_of_all _ (extAbs p T z t))

theorem extTail (p : Profile K) (z : PathP)
    (w : (∫ u, if M < |u| then K u else 0) ≤ τ) (t : ℝ) (e : |t|+M < T) :
    |exteriorP K T z t| ≤ τ := by
  rw [← Real.norm_eq_abs]
  apply le_trans _ w
  apply norm_integral_le_of_norm_le
  · exact p.int.indicator (s:={u | M < |u|}) (measurableSet_lt measurable_const
      (show Measurable (fun u : ℝ => |u|) by fun_prop))
  · filter_upwards with u
    split
    · exact extAbs p T z t u
    · next g =>
      rw [outsideP,if_neg (show ¬T < |t-u| by linarith [abs_sub t u])]
      simp

theorem extCont (sk : Spectral K) (hi : Integrable K) (T : ℝ) (z : PathP) :
    Continuous (exteriorP K T z) := by
  have p := bath_profile sk hi
  have b : Measurable (outsideP T z) :=
    Measurable.ite (measurableSet_lt measurable_const
      (show Measurable (fun u : ℝ => |u|) by fun_prop)) (signMeasP z) measurable_const
  apply continuous_iff_continuousAt.mpr
  intro t
  apply tendsto_nhds_iff_seq_tendsto.mpr
  intro f l
  have r : Function.Injective (fun u : ℝ => t-u) := fun _ _ e => sub_right_injective e
  have k : ∀ᵐ u ∂volume, ContinuousAt (bitP z) (t-u) :=
    ae_iff.mpr ((z.property.2.1.preimage r).measure_zero _)
  have a : ∀ᵐ u ∂volume, |t-u| ≠ T := by
    apply ae_iff.mpr
    apply Set.Countable.measure_zero
    apply Set.Countable.mono _ ((Set.countable_singleton T |>.insert (-T)).preimage r)
    intro u q
    have e : |t-u| = T := not_not.mp q
    rcases abs_choice (t-u) with v|v
    · exact Or.inr (e.symm.trans v).symm
    · exact Or.inl (show t-u = -T by linarith)
  apply tendsto_integral_of_dominated_convergence (F:=fun m u => K u * outsideP T z (f m-u))
    K (fun m => ((specContinuous sk).measurable.mul
      (b.comp (show Measurable (fun u : ℝ => f m-u) by fun_prop))).aestronglyMeasurable)
    hi (fun m => ae_of_all _ (extAbs p T z (f m)))
  filter_upwards [k,a] with u v e
  have x := l.sub_const u
  have y := v.tendsto.comp x
  rw [nhds_discrete,tendsto_pure] at y
  apply tendsto_const_nhds.congr'
  rcases lt_or_gt_of_ne e with g|g
  · filter_upwards [x.abs.eventually (gt_mem_nhds g)] with m h
    simp only [outsideP,if_neg h.not_gt,if_neg g.not_gt]
  · filter_upwards [x.abs.eventually (lt_mem_nhds g),y] with m h w
    change bitP z (f m-u) = bitP z (t-u) at w
    simp only [outsideP,if_pos h,if_pos g,signP,w]

end Marked
end
end

/-! Energy -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {Γ h T M τ : ℝ} {K : ℝ → ℝ} {μ ν : Measure PathP}

def lineActP (T h : ℝ) (K : ℝ → ℝ) (z y : PathP) :=
  (∫ t, meshFn T (fun u => signP y u*(h + exteriorP K T z u)) t) +
    (∫ t, meshFn T (fun u => ∫ v, meshFn T
      (fun s => signP y u * K (u-s) * signP y s) v) t)/2

def meshActP (g : Grid) (m : ℕ) (T h : ℝ) (K : ℝ → ℝ) (z y : PathP) :=
  actP (g.step m) K (site g m) (fun j => h+exteriorP K T z (site g m j))
    (maskP T (site g m) (sampleP (site g m) y))

def internalP (K : ℝ → ℝ) (y : PathP) (u s : ℝ) := signP y u * K (u-s)*signP y s

theorem meshEnergy (g : Grid) (m : ℕ) (T h : ℝ) (K : ℝ → ℝ) (z y : PathP) :
    meshActP g m T h K z y =
      quadP g m T (fun u => signP y u * (h + exteriorP K T z u)) +
      quadP g m T (fun u => quadP g m T (internalP K y u))/2 := by
  let x := site g m
  let a := sampleP x y
  have t (j : SiteAt g m) : maskP T x a j = meshFn T (signP y) (x j) := rfl
  have b (u : ℝ) (j : SiteAt g m) :
      maskP T x a j * u = meshFn T (fun s => signP y s*u) (x j) := by
    rw [t,meshFn,meshFn];split <;> simp
  unfold meshActP actP
  congr 1
  · unfold quadP
    congr 1
    apply sum_congr rfl
    intro j _
    exact b _ j
  · unfold quadP
    have e (j : SiteAt g m) :
        meshFn T (fun u => g.step m * ∑ k, meshFn T (internalP K y u) (x k)) (x j) =
          g.step m * ∑ k, maskP T x a j*K (x j-x k)*maskP T x a k := by
      rw [meshFn,t,meshFn]
      split
      · congr 1
        apply sum_congr rfl
        intro k _
        rw [t,meshFn,meshFn]
        split <;> simp [internalP]
      · simp
    change _ = g.step m * (∑ j, meshFn T
      (fun u => g.step m * ∑ k, meshFn T (internalP K y u) (x k)) (x j)) / 2
    simp_rw [e]
    rw [← mul_sum]
    unfold a x
    ring

theorem pairCapP (p : Profile K) (y : PathP) (u s : ℝ) : |internalP K y u s| ≤ K 0 := by
  rw [internalP,abs_mul,abs_mul,signUnitP,signUnitP,mul_one,one_mul,abs_of_nonneg (p.nn _)]
  exact p.dec (by simp)

theorem rightSignP (g : Grid) (y : PathP) (t : ℝ) :
    Tendsto (fun m => signP y (sampleTime g m t)) atTop (𝓝 (signP y t)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [cellBit g y t] with m e
  rw [signP,signP,e]

theorem lineCapP (p : Profile K) (T h : ℝ) (z y : PathP) (u : ℝ) :
    |signP y u*(h+exteriorP K T z u)| ≤ |h|+∫ s, K s := by
  rw [abs_mul,signUnitP,one_mul]
  exact (abs_add_le _ _).trans (add_le_add_right (extBound p T z u) _)

theorem meshPass (g : Grid) (T h : ℝ) (sk : Spectral K) (hi : Integrable K) (z y : PathP) :
    Tendsto (fun m => meshActP g m T h K z y) atTop (𝓝 (lineActP T h K z y)) := by
  have p := bath_profile sk hi
  have j := add_nonneg (abs_nonneg h) (integral_nonneg (μ:=volume) p.nn)
  simp_rw [meshEnergy]
  unfold lineActP
  refine Tendsto.add (quadLimit g T j (Eventually.of_forall fun _ => lineCapP p T h z y)
    (fun t => (rightSignP g y t).mul
      ((((extCont sk hi T z).tendsto t).comp (timeLimit g t)).const_add h))) ?_
  apply Tendsto.div_const
  apply quadLimit g T (boxNN T (p.nn 0))
  · filter_upwards [g.fine.eventually (gt_mem_nhds zero_lt_one)] with m e
    exact fun u => quadCap g T (p.nn 0) e.le (pairCapP p y u)
  intro t
  refine quadLimit g T (p.nn 0)
    (Eventually.of_forall fun m => pairCapP p y (sampleTime g m t)) ?_
  exact fun s => ((rightSignP g y t).mul (((specContinuous sk).tendsto (t-s)).comp
    ((timeLimit g t).sub (timeLimit g s)))).mul (rightSignP g y s)

def actCapP (T h : ℝ) (K : ℝ → ℝ) :=
  (∫ t, boxP T (|h|+∫ u, K u) t) + (∫ t, boxP T (∫ u, boxP T (K 0) u) t)/2

theorem meshBound (g : Grid) (T h : ℝ) (p : Profile K) (z y : PathP) {m : ℕ}
    (u : g.step m ≤ 1) : |meshActP g m T h K z y| ≤ actCapP T h K := by
  rw [meshEnergy,actCapP]
  apply (abs_add_le _ _).trans
  apply add_le_add (quadCap g T (add_nonneg (abs_nonneg h) (integral_nonneg (μ:=volume) p.nn))
    u (lineCapP p T h z y))
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact div_le_div_of_nonneg_right (quadCap g T (boxNN T (p.nn 0)) u
    (fun t => quadCap g T (p.nn 0) u (pairCapP p y t))) (by norm_num)

end Marked
end
end


#check Marked.signUnitP
#print axioms Marked.signUnitP
#check Marked.signMeasP
#print axioms Marked.signMeasP
#check Marked.extAbs
#print axioms Marked.extAbs
#check Marked.extBound
#print axioms Marked.extBound
#check Marked.extTail
#print axioms Marked.extTail
#check Marked.extCont
#print axioms Marked.extCont
#check Marked.meshEnergy
#print axioms Marked.meshEnergy
#check Marked.pairCapP
#print axioms Marked.pairCapP
#check Marked.rightSignP
#print axioms Marked.rightSignP
#check Marked.lineCapP
#print axioms Marked.lineCapP
#check Marked.meshPass
#print axioms Marked.meshPass
#check Marked.meshBound
#print axioms Marked.meshBound
