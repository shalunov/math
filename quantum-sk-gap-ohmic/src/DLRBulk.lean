module
public import DLRSpec


/-! Average -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {Γ h T M τ : ℝ} {K : ℝ → ℝ} {μ ν : Measure PathP}
variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem averageCompareP (g : Grid) (a : 0 < Γ) (sk : Spectral K) (hi : Integrable K)
    (law : DLRP Γ h K μ ν) (t : 0 < T) {B η : ℝ} (b : 0 ≤ B) (v : 0 < η)
    (u : ℕ → ℝ) (ub : ∀ m, |u m| ≤ 1) (f : ℕ → PathP → ℝ)
    (fm : ∀ m, Measurable (f m)) (fb : ∀ m y, |f m y| ≤ 1)
    (w : ∀ z, ∃ r : ℕ → ℝ, (∀ᶠ m in atTop, |u m - r m| ≤ B) ∧
      Tendsto (fun m => r m - condP μ T h K (f m) z) atTop (𝓝 0)) :
    ∀ᶠ m in atTop, |u m - ∫ y, f m y ∂ν| ≤ B+η := by
  let C := fun m => condP μ T h K (f m)
  let E := fun m z => max (|u m - C m z|-B) 0
  have cm (m) : Measurable (C m) := condMeasP g sk hi T h (fm m)
  have cb (m z) : |C m z| ≤ 1 := condBoundP g a sk hi law.rate t h z (fb m)
  have em (m) : Measurable (E m) := by
    unfold E
    simp only [← Real.norm_eq_abs]
    exact ((measurable_const.sub (cm m)).norm.sub_const B).max measurable_const
  have eb (m z) : |E m z| ≤ 2 := by
    unfold E
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [abs_sub (u m) (C m z),ub m,cb m z]) (by norm_num)
  have ep (z) : Tendsto (fun m => E m z) atTop (𝓝 0) := by
    obtain ⟨r,l,k⟩ := w z
    have j : Tendsto (fun m => |r m - C m z|) atTop (𝓝 0) := by simpa using k.abs
    apply squeeze_zero' (Eventually.of_forall fun m => le_max_right _ _) _ j
    filter_upwards [l] with m q
    apply max_le _ (abs_nonneg _)
    linarith [abs_sub_le (u m) (r m) (C m z)]
  have el : Tendsto (fun m => ∫ z, E m z ∂ν) atTop (𝓝 0) := by
    rw [← integral_zero PathP ℝ (μ:=ν)]
    exact tendsto_integral_filter_of_dominated_convergence (fun _ => 2)
      (Eventually.of_forall fun m => (em m).aestronglyMeasurable)
      (Eventually.of_forall fun m => ae_of_all _ fun z => by rw [Real.norm_eq_abs];exact eb m z)
      (integrable_const _) (ae_of_all _ ep)
  filter_upwards [el.eventually (gt_mem_nhds v)] with m e
  rw [law.resample T t (f m) (fm m) (fb m)]
  have d : (∫ z, u m - C m z ∂ν) = u m - ∫ z, C m z ∂ν := by
    rw [integral_sub (integrable_const _) (intBddP (cm m) (cb m))]
    simp
  change |u m - ∫ z, C m z ∂ν| ≤ _
  rw [← d,← Real.norm_eq_abs]
  have x := intBddP (ν:=ν) (em m) (eb m)
  refine (norm_integral_le_of_norm_le ((integrable_const B).add x) ?_).trans ?_
  · filter_upwards with z
    change ‖u m - C m z‖ ≤ B + E m z
    rw [Real.norm_eq_abs,add_comm]
    exact sub_le_iff_le_add.mp (le_max_left _ _)
  · erw [integral_add (integrable_const _) x]
    simpa using add_le_add_right e.le B

end Marked
end
end

/-! Ends -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {Γ h T M τ : ℝ} {K : ℝ → ℝ} {μ ν : Measure PathP}
variable {g : Grid} {R η β : ℝ}

abbrev opLawP (g : Grid) (m : ℕ) (Γ h : ℝ) (K : ℝ → ℝ) :=
  Transfer.weight Γ (g.step m) h K (site g m)

theorem pairRangeP {n : ℕ} {p : Spins n → ℝ} (a : LiveP p) (i j : SiteX n) :
    |pairP p i j| ≤ 1 := by
  have u : ∀ x, 0 ≤ lockP p i true x := by
    intro x;unfold lockP;split;exact a.nn _;exact le_rfl
  have v : 0 ≤ massP (lockP (lockP p i true) j true) := by
    apply sum_nonneg
    intro x _;unfold lockP;split;exact u _;exact le_rfl
  rw [pairP,abs_of_nonneg (div_nonneg v a.pos.le)]
  refine le_trans (b:=probP p i) ?_ (probRange a i).2
  apply div_le_div_of_nonneg_right _ a.pos.le
  apply sum_le_sum
  intro x _
  rw [lockP]
  split;exact le_rfl;exact u _

theorem openDensityP (g : Grid) (m : ℕ) (a : 0 < Γ) (h : ℝ) (K : ℝ → ℝ) (i j : SiteAt g m) :
    densityX (finiteSpin g Γ h K) m i j = 4*(pairP (opLawP g m Γ h K) i j -
      probP (opLawP g m Γ h K) i * probP (opLawP g m Γ h K) j) := by
  rw [← finiteCovP (openLive a (g.pos m) h K (site g m)) i j]
  change spinMatrix Γ (g.step m) h K (site g m) i j / g.step m =
    cov (gibbs Γ (g.step m) h K (site g m)) i j
  rw [div_eq_iff (g.pos m).ne',mul_comm]
  simp only [spinMatrix,gram,Matrix.of_apply,cov,av,mul_sum,mul_assoc]

theorem endDepthP (g : Grid) (t : 0 < T) :
    ∀ᶠ m in atTop, sampleIndex g m (-T) ≠ sampleIndex g m T ∧
    T ≤ |sampleTime g m (-T)|+1 ∧ T ≤ |sampleTime g m T|+1 := by
  have l := timeLimit g (-T)
  have r := timeLimit g T
  filter_upwards [l.eventually (gt_mem_nhds (neg_neg_of_pos t)),
    r.eventually (lt_mem_nhds t),
    l.abs.eventually (lt_mem_nhds (show T-1 < |-T| by rw [abs_neg,abs_of_pos t];linarith)),
    r.abs.eventually (lt_mem_nhds (show T-1 < |T| by rw [abs_of_pos t];linarith))]
    with m z w c d
  refine ⟨?_,by linarith,by linarith⟩
  intro e
  unfold sampleTime at z w
  rw [e] at z
  exact z.not_ge w.le

theorem openPinnedP (p : Profile K) (a : 0 < Γ) (h : ℝ)
    (s : RoomP g Γ K R η β τ M T) (small : η < 1)
    (i j : ∀ m, SiteAt g m) (u : ∀ m, |site g m (i m)| ≤ R)
    (v : ∀ m, |site g m (j m)| ≤ R) :
    ∀ᶠ m in atTop, ∀ z : PathP, defectP (opLawP g m Γ h K)
      (pinLawP g m T Γ h K z) (i m) (j m) η := by
  filter_upwards [windowEstimate p a h s small,endDepthP g s.width] with m d b
  intro z
  exact d _ (sites g m) _ _ b.1 b.2.1 b.2.2 _ (extTail p z s.tail) _ _ _ _ (u m) (v m)

end Marked
end
end

/-! Bulk -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {Γ h T M τ : ℝ} {K : ℝ → ℝ} {μ ν : Measure PathP}
variable {g : Grid} {R η β : ℝ}

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
theorem dlrBulkP (a : 0 < Γ) (sk : Spectral K) (hi : Integrable K)
    (law : DLRP Γ h K μ ν) (s : RoomP g Γ K R η β τ M T) (small : η < 1)
    (i j : ∀ m, SiteAt g m) (u : ∀ m, |site g m (i m)| ≤ R)
    (v : ∀ m, |site g m (j m)| ≤ R) :
    ∀ᶠ m in atTop, |densityX (finiteSpin g Γ h K) m (i m) (j m) -
      spinCovP ν (site g m (i m)) (site g m (j m))| ≤ 76*η := by
  let A := fun m => opLawP g m Γ h K
  let W := fun m => pinLawP g m T Γ h K
  have live (m) : LiveP (A m) := openLive a (g.pos m) h K _
  have pin := openPinnedP (bath_profile sk hi) a h s small i j u v
  have me (k : ∀ m, SiteAt g m) (e : ∀ m, |site g m (k m)| ≤ R)
      (y : ∀ᶠ m in atTop, ∀ z, |probP (A m) (k m) - probP (W m z) (k m)| ≤ 4*η) :
      ∀ᶠ m in atTop, |probP (A m) (k m) - meanP ν (site g m (k m))| ≤ 4*η+η := by
    apply averageCompareP g a sk hi law s.width (mul_nonneg (by norm_num) s.acc.le) s.acc
      (fun m => probP (A m) (k m)) _ (fun m => yesP (site g m (k m)))
      (fun _ => yesMeasP _) (fun _ => yesBoundP _)
    · intro z
      exact ⟨_,y.mono (fun _ b => b z),movingMeanP g a sk hi law.rate s.width h z k
        (fun m => (e m).trans_lt s.long)⟩
    · intro m
      rw [abs_of_nonneg (probRange (live m) _).1]
      exact (probRange (live m) _).2
  have qi := me i u (pin.mono fun _ d z => (d z).1)
  have qj := me j v (pin.mono fun _ d z => (d z).2.1)
  have qij : ∀ᶠ m in atTop, |pairP (A m) (i m) (j m) -
      jointP ν (site g m (i m)) (site g m (j m))| ≤ 8*η+η := by
    apply averageCompareP g a sk hi law s.width (mul_nonneg (by norm_num) s.acc.le) s.acc
      (fun m => pairP (A m) (i m) (j m)) (fun m => pairRangeP (live m) _ _)
      (fun m => bothP (site g m (i m)) (site g m (j m))) (fun _ => bothMeasP _ _)
      (fun _ => bothBoundP _ _)
    exact fun z => ⟨_,pin.mono (fun _ d => (d z).2.2),movingPairP g a sk hi law.rate s.width
      h z i j (fun m => (u m).trans_lt s.long) (fun m => (v m).trans_lt s.long)⟩
  filter_upwards [qi,qj,qij] with m x y z
  have e := productDiffP (probRange (live m) _) (meanRangeP _) x y
  rw [openDensityP _ _ a,covIdentityP]
  unfold A at z e
  have k := abs_le.mp e
  have d := abs_le.mp z
  apply abs_le.mpr
  constructor <;> linarith only [k.1,k.2,d.1,d.2]

theorem boundedLagsP (g : Grid) (a : 0 < Γ) (sk : Spectral K) (hi : Integrable K)
    (kg : (∫ u, K u) < Γ) (law : DLRP Γ h K μ ν)
    (r : 0 ≤ R) {ε : ℝ} (e : 0 < ε)
    (j : ∀ m, SiteAt g m) (v : ∀ m, |site g m (j m)| ≤ R) :
    ∀ᶠ m in atTop, |densityX (finiteSpin g Γ h K) m (g.root m) (j m) -
      spinCovP ν 0 (site g m (j m))| ≤ ε := by
  let η := min (1/2:ℝ) (ε/100)
  have y : 0 < η := by unfold η; positivity
  have z : η < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have w : 76*η ≤ ε := by have : η ≤ ε/100 := min_le_right _ _;linarith
  obtain ⟨β,τ,M,T,s⟩ := roomExists g a (bath_profile sk hi) kg r y (by linarith)
  filter_upwards [dlrBulkP a sk hi law s z g.root j (by simpa only [siteRoot,abs_zero,
    forall_const]) v] with m q
  rw [siteRoot] at q
  exact q.trans w

end Marked
end
end


#check Marked.averageCompareP
#print axioms Marked.averageCompareP
#check Marked.pairRangeP
#print axioms Marked.pairRangeP
#check Marked.openDensityP
#print axioms Marked.openDensityP
#check Marked.endDepthP
#print axioms Marked.endDepthP
#check Marked.openPinnedP
#print axioms Marked.openPinnedP
#check Marked.dlrBulkP
#print axioms Marked.dlrBulkP
#check Marked.boundedLagsP
#print axioms Marked.boundedLagsP
