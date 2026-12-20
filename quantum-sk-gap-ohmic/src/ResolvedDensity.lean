module
public import ResolvedCompact


/-! Lower -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {μ σ : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure σ]
  {η x r L l B : ℝ} {A : Set ℝ}

def spread6 (μ : Measure ℝ) (r η x : ℝ) :=
  blur6 (scaled6 μ r) η x / (Real.pi*r^2)

theorem spreadNN6 (μ : Measure ℝ) (r : ℝ) (h : 0 < η) (x : ℝ) : 0 ≤ spread6 μ r η x :=
  div_nonneg (blurNN6 _ h x) (by positivity)
theorem spreadI6 (μ : Measure ℝ) [IsFiniteMeasure μ] (r : ℝ) (h : 0 < η)
    (l L : ℝ) : IntegrableOn (spread6 μ r η) (Set.Ioc l L) :=
  (blurI6 _ h (by rw [Real.volume_Ioc];exact ENNReal.ofReal_lt_top)).div_const _

theorem spreadK6 (a : μ ≪ volume) (h : 0 < r) (c : IsCompact A)
    (b : l ≤ L) (v : A ⊆ Set.Ioc l L) {δ : ℝ} (d : 0 < δ) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), (∫ x in A, spread6 μ r η x) ≤ (∫ x in A, window6 μ r x) + δ := by
  filter_upwards [sweptUpper6 (scaled6 μ r) c b v
    (show 0 < δ*(Real.pi*r^2) by positivity)] with η t
  unfold spread6
  rw [winMass6 a h c.measurableSet,integral_div,div_le_iff₀ (by positivity)]
  apply t.trans_eq;field_simp

theorem spreadCost6 (a : μ ≪ volume) (h : 0 < r) (b : l ≤ L) (B : ℝ)
    {δ : ℝ} (d : 0 < δ) :
    ∀ᶠ η in 𝓝[>] (0:ℝ),
    cost6 l L B (window6 μ r) ≤ cost6 l L B (spread6 μ r η) + δ := by
  obtain ⟨C,v,c,t⟩ := costInner6 (winMeas6 μ r)
    ((winInt6 μ h).integrableOn (s:=Set.Ioc l L)) (half_pos d) B
  filter_upwards [self_mem_nhdsWithin,spreadK6 a h c b v (half_pos d)] with η p y
  have k := spreadI6 μ r (show 0 < η from p) l L
  have q : (∫ x in C, B/Real.pi*x) - (∫ x in C, spread6 μ r η x) ≤
      cost6 l L B (spread6 μ r η) := by
    rw [←integral_sub ((lineInt6 _ _ _).mono_set v) (k.mono_set v)]
    have i := shortI6 B k
    apply le_trans _ (setIntegral_mono_set i (ae_of_all _ (shortNN6 _ _)) (ae_of_all _ fun x e => v e))
    exact integral_mono (((lineInt6 _ _ _).mono_set v).sub (k.mono_set v))
      (i.mono_set v) (fun _ => le_max_left _ _)
  linarith

end Marked
end
end

/-! Short -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {μ σ : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure σ]
  {η x r L l B : ℝ} {A : Set ℝ}

variable {e a : ℕ → ℝ}
theorem shortLimit6 (v : Approach6 e a) (h : boundary6 μ B e a x) (p : 0 < x) :
    Tendsto (fun n => short6 B (spread6 μ (e n) (a n)) x) atTop (𝓝 0) := by
  unfold boundary6 at h
  have k := Complex.continuous_im.continuousAt.tendsto.comp h
  rw [Complex.mul_I_im,Complex.ofReal_re] at k
  have o := ((k.div_const Real.pi).const_sub (B/Real.pi*x)).max (tendsto_const_nhds (x:=(0:ℝ)))
  rw [show B/Real.pi*x-B*x/Real.pi = 0 by ring,max_self] at o
  apply squeeze_zero (fun n => shortNN6 _ _ _) _ o
  intro n
  apply max_le_max _ le_rfl
  apply sub_le_sub_left
  change (delta6 μ (ray6 (rect6 (a n) x) (e n))/(e n)).im / Real.pi ≤ _
  apply (div_le_div_of_nonneg_right (blurDominates6 μ (v.ht n) (v.ep n) p) Real.pi_pos.le).trans_eq
  unfold spread6;ring

theorem costLimit6 (v : Approach6 e a) (p : 0 < l) (b : 0 < B)
    (w : ∀ᵐ x ∂volume.restrict (Set.Ioc l L), boundary6 μ B e a x) :
    Tendsto (fun n => cost6 l L B (spread6 μ (e n) (a n))) atTop (𝓝 0) := by
  have y : Tendsto (fun n => cost6 l L B (spread6 μ (e n) (a n))) atTop
      (𝓝 (∫ _x in Set.Ioc l L, (0:ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (μ:=volume.restrict (Set.Ioc l L))
      (F:=fun n => short6 B (spread6 μ (e n) (a n))) (fun x => B/Real.pi*x)
      (fun n => (shortI6 B (spreadI6 μ _ (v.ht n) l L)).aestronglyMeasurable)
      (lineInt6 l L B) ?_ ?_
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x h
      have d := p.trans h.1
      rw [Real.norm_of_nonneg (shortNN6 _ _ _)]
      exact max_le (sub_le_self _ (spreadNN6 _ _ (v.ht n) _)) (by positivity)
    filter_upwards [w,ae_restrict_mem measurableSet_Ioc] with x hx g
    exact shortLimit6 v hx (p.trans g.1)
  simpa using y

theorem costSmall6 (a : μ ≪ volume) (p : 0 < l) (o : l ≤ L) (b : 0 < B)
    (seq : edgeSeq6 l L (boundary6 μ B)) :
    Tendsto (fun r => cost6 l L B (window6 μ r)) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro δ d
  by_contra! t
  have y (n : ℕ) : ∃ r : ℝ, 0 < r ∧ r < 1/(n+1:ℝ) ∧
      δ ≤ cost6 l L B (window6 μ r) := by
    obtain ⟨r,j,w,q⟩ := (t.and_eventually ((show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x from self_mem_nhdsWithin).and
      (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds
        (show (0:ℝ) < 1/(n+1:ℝ) by positivity))))).exists
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (costNN6 _ _ _ _)] at j
    exact ⟨r,w,q,j⟩
  choose r h k m using y
  have z (n : ℕ) : ∃ u : ℝ, 0 < u ∧ u < 1/(n+1:ℝ) ∧
      δ/2 ≤ cost6 l L B (spread6 μ (r n) u) := by
    obtain ⟨u,i,g,w⟩ := ((spreadCost6 a (h n) o B (half_pos d)).and ((show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x from self_mem_nhdsWithin).and
      (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds
        (show (0:ℝ) < 1/(n+1:ℝ) by positivity))))).exists
    exact ⟨u,g,w,by linarith [m n]⟩
  choose s j u f using z
  have v : Approach6 r s :=
    ⟨h,j,fun n => (u n).le.trans (div_le_self zero_le_one (by simp)),
      squeeze_zero (fun n => (h n).le) (fun n => (k n).le) tendsto_one_div_add_atTop_nhds_zero_nat,
      squeeze_zero (fun n => (j n).le) (fun n => (u n).le) tendsto_one_div_add_atTop_nhds_zero_nat⟩
  obtain ⟨φ,m,q⟩ := seq r s v
  have E := costLimit6 (approachSub6 v m) p b q
  exact (half_pos d).not_ge (ge_of_tendsto E (Eventually.of_forall fun n => f (φ n)))

end Marked
end
end

/-! Origin -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {μ σ : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure σ]
  {η x r L l B : ℝ} {A : Set ℝ}

theorem targetMass6 (B : ℝ) (p : 0 ≤ L) :
    (∫ x in Set.Ioc 0 L, B/Real.pi*x) = B/(2*Real.pi)*L^2 := by
  rw [integral_const_mul,←intervalIntegral.integral_of_le p,integral_id]
  ring

theorem costSplit6 (μ : Measure ℝ) [IsFiniteMeasure μ] (h : 0 < r)
    (b : 0 < B) (p : 0 < l) (v : l ≤ L) :
    cost6 0 L B (window6 μ r) ≤ B/(2*Real.pi)*l^2 + cost6 l L B (window6 μ r) := by
  have j (a c : ℝ) := shortI6 B ((winInt6 μ h).integrableOn (s:=Set.Ioc a c))
  have e := intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le p.le).mpr (j _ _))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le v).mpr (j _ _))
  rw [intervalIntegral.integral_of_le p.le,intervalIntegral.integral_of_le v,
    intervalIntegral.integral_of_le (p.le.trans v)] at e
  unfold cost6
  rw [←e,←targetMass6 B p.le]
  apply add_le_add_left
  apply integral_mono_ae (j _ _) (lineInt6 _ _ _)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have a : 0 < x := hx.1
  exact max_le (sub_le_self _ (winNN6 _ h _)) (by positivity)

def Local6 (μ : Measure ℝ) (B : ℝ) :=
  ∀ l L : ℝ, 0 < l → l ≤ L → edgeSeq6 l L (boundary6 μ B)

theorem costZero6 (a : μ ≪ volume) (b : 0 < B) (v : 0 < L) (seq : Local6 μ B) :
    Tendsto (fun r => cost6 0 L B (window6 μ r)) (𝓝[>] 0) (𝓝 0) := by
  have t : Tendsto (fun x : ℝ => B/(2*Real.pi)*x^2) (𝓝[>] 0) (𝓝 0) := by
    have c : Continuous (fun x : ℝ => B/(2*Real.pi)*x^2) := by fun_prop
    simpa using (c.continuousWithinAt (s:=Ioi 0) (x:=0)).tendsto
  apply Metric.tendsto_nhds.mpr
  intro δ h
  obtain ⟨y,j,p,o⟩ := ((t.eventually (gt_mem_nhds (half_pos h))).and
    ((show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x from self_mem_nhdsWithin).and
      (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds v)))).exists
  have z := costSmall6 a p o.le b (seq y L p o.le)
  filter_upwards [self_mem_nhdsWithin,z.eventually (gt_mem_nhds (half_pos h))] with r hr i
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (costNN6 _ _ _ _)]
  exact (costSplit6 μ hr b p o.le).trans_lt (by linarith)

end Marked
end
end

/-! L1 -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {μ σ : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure σ]
  {η x r L l B : ℝ} {A : Set ℝ}

def OhmicDensityLocalL1 (μ : Measure ℝ) (B : ℝ) :=
  ∀ L : ℝ, 0 < L →
    Tendsto (fun ε => ∫ x in Set.Icc 0 L, |rho6 μ (ε*x)/ε - B/Real.pi*x|) (𝓝[>] 0) (𝓝 0)

theorem absCost6 (μ : Measure ℝ) [IsFiniteMeasure μ] (h : 0 < r)
    (B : ℝ) (v : 0 < L) :
    (∫ x in Set.Icc 0 L, |window6 μ r x-B/Real.pi*x|) =
      (∫ x in Set.Ioc 0 L, window6 μ r x) - B/(2*Real.pi)*L^2 + 2*cost6 0 L B (window6 μ r) := by
  have i := (winInt6 μ h).integrableOn (s:=Set.Ioc 0 L)
  have k := lineInt6 0 L B
  have j := shortI6 B i
  rw [integral_Icc_eq_integral_Ioc,←targetMass6 _ v.le,cost6,←integral_const_mul,
    ←integral_sub i k,←integral_add (f:=fun x => window6 μ r x-B/Real.pi*x)
      (i.sub k) (j.const_mul _)]
  apply integral_congr_ae
  filter_upwards with x
  unfold short6
  rcases le_total (window6 μ r x) (B/Real.pi*x) with e|e
  · rw [abs_of_nonpos (sub_nonpos.mpr e),max_eq_left (sub_nonneg.mpr e)];ring
  rw [abs_of_nonneg (sub_nonneg.mpr e),max_eq_right (sub_nonpos.mpr e)];ring

theorem windowLimit6 (a : μ ≪ volume) (v : 0 < L)
    (w : Tendsto (fun r => μ.real (Set.Ioc 0 r)/r^2) (𝓝[>] 0) (𝓝 (B/(2*Real.pi)))) :
    Tendsto (fun r => ∫ x in Set.Ioc 0 L, window6 μ r x) (𝓝[>] 0) (𝓝 (B/(2*Real.pi)*L^2)) := by
  have y : Tendsto (fun r => L*r) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have t : Continuous (fun x : ℝ => L*x) := by fun_prop
      simpa using (t.continuousWithinAt (s:=Ioi 0) (x:=0)).tendsto
    filter_upwards [self_mem_nhdsWithin] with r h;exact mul_pos v h
  apply ((w.comp y).mul_const (L^2)).congr'
  filter_upwards [self_mem_nhdsWithin] with r h
  change 0 < r at h
  simp only [Function.comp_apply,winInterval6 a h,zero_mul]
  field_simp

theorem resolvedL1_6 (a : μ ≪ volume) (b : 0 < B) (seq : Local6 μ B)
    (w : Tendsto (fun r => μ.real (Set.Ioc 0 r)/r^2) (𝓝[>] 0) (𝓝 (B/(2*Real.pi)))) :
    OhmicDensityLocalL1 μ B := by
  intro L v
  have j := ((windowLimit6 a v w).sub_const (B/(2*Real.pi)*L^2)).add
    ((costZero6 a b v seq).const_mul 2)
  rw [sub_self,mul_zero,add_zero] at j
  apply j.congr'
  filter_upwards [self_mem_nhdsWithin] with r h;exact (absCost6 μ h B v).symm

end Marked
end
end


#check Marked.spreadNN6
#print axioms Marked.spreadNN6
#check Marked.spreadI6
#print axioms Marked.spreadI6
#check Marked.spreadK6
#print axioms Marked.spreadK6
#check Marked.spreadCost6
#print axioms Marked.spreadCost6
#check Marked.shortLimit6
#print axioms Marked.shortLimit6
#check Marked.costLimit6
#print axioms Marked.costLimit6
#check Marked.costSmall6
#print axioms Marked.costSmall6
#check Marked.targetMass6
#print axioms Marked.targetMass6
#check Marked.costSplit6
#print axioms Marked.costSplit6
#check Marked.costZero6
#print axioms Marked.costZero6
#check Marked.absCost6
#print axioms Marked.absCost6
#check Marked.windowLimit6
#print axioms Marked.windowLimit6
#check Marked.resolvedL1_6
#print axioms Marked.resolvedL1_6
