module
public import PosteriorMarked


/-! BoundsOpen -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

variable {Γ : ℝ} {K : ℝ → ℝ} (g : Grid) (a : 0 < Γ) (sk : Spectral K)
  (hi : Integrable K) (kg : (∫ t, K t) < Γ) (h : ℝ)

def lineSeries (Γ : ℝ) (K : ℝ → ℝ) :=
  Measure.sum (series (dm (free (2*Γ))) (dm K))

include a hi kg in
theorem seriesFinite (k : ∀ t, 0 ≤ K t) : IsFiniteMeasure (lineSeries Γ K) := by
  have l := mul_pos zero_lt_two a
  have e := free_profile l
  have := dm_finite e.int e.nn
  have := dm_finite hi k
  have v := dm_total e.int e.nn
  rw [(free_integral _ l).2,show 2/(2*Γ) = 1/Γ by field_simp] at v
  have w : (1/Γ)*(∫ t, K t) < 1 := by rwa [one_div,inv_mul_lt_iff₀ a,mul_one]
  constructor
  rw [lineSeries,geometric_total v (dm_total hi k) (by positivity) (integral_nonneg k) w]
  exact ENNReal.ofReal_lt_top

include a sk hi in
theorem spinUnweighted (l : ℕ) (fine : eu Γ (g.step l) * bu K (g.step l) < 1)
    (i : SiteX (g.edges l)) :
    variation (site g l) (finiteSpin g Γ h K l) i ≤ coarseSeries Γ K (g.step l) := by
  have := posterior_probability a (g.pos l) h sk (site g l)
  obtain ⟨F,t⟩ := posteriorIdentification a (g.pos l) (sites g l) h sk hi fine
  let c := posterior (sampledStation F)
  let A := op (root (site g l) (g.step l) K) a (g.pos l) (sites g l) h
  let E := freeMatrix Γ (g.step l) (site g l)
  let B := finiteBath g K l
  have v : finiteSpin g Γ h K l - response c A E B c.T =
      Marked.remainder a (g.pos l) (sites g l) h F := by
    ext j k
    exact gibbs_residual a _ (sites g l) h sk hi fine
      (averagedOp F) (averaged_pos F) (averaged_one F) (averaged_invariant F) j k
  rw [sub_eq_zero.mp (v.trans t)]
  exact uniform_series a (bath_profile sk hi) g l (op_ok _ _ _ _ _ _) fine (Or.inl rfl) i

include a sk hi kg in
theorem spinControl :
    ∃ U : ℕ → Measure ℝ, (∀ n, IsFiniteMeasure (U n)) ∧
    (∀ n i, variation (site g n) (finiteSpin g Γ h K n) i ≤ U n) ∧
    ∀ s, Tendsto (fun n => charFun (U n) s) atTop (𝓝 (charFun (lineSeries Γ K) s)) := by
  classical
  let ok := fun n => eu Γ (g.step n)*bu K (g.step n) < 1
  let V := fun n => ∑ i, variation (site g n) (finiteSpin g Γ h K n) i
  let U := fun n => if ok n then coarseSeries Γ K (g.step n) else V n
  refine ⟨U,?_,?_,?_⟩
  · intro n
    unfold U
    split
    · next f =>
      constructor
      rw [unweighted_total a (g.pos n) (bath_profile sk hi) f]
      exact ENNReal.ofReal_lt_top
    · constructor
      rw [show V n = _ from rfl,Measure.finsetSum_apply]
      exact ENNReal.sum_lt_top.mpr fun _ _ => (atoms_finite _ _).measure_univ_lt_top
  · intro n i
    unfold U
    split
    · next f => exact spinUnweighted g a sk hi h n f i
    · exact single_le_sum (f:=variation (site g n) (finiteSpin g Γ h K n))
        (fun _ _ => Measure.zero_le _) (mem_univ i)
  · intro s
    obtain ⟨r,l,f⟩ := fine_margin a kg g
    apply (unweighted_limit a (bath_profile sk hi) kg g s).congr'
    filter_upwards [f] with n e
    rw [show U n = _ from if_pos (show ok n from e.1.trans_lt l)]

include sk hi in
theorem bathControl :
    (∃ C, RowBound (finiteBath g K) C) ∧ Tails (site g) (finiteBath g K) := by
  have p := bath_profile sk hi
  have := dm_finite hi p.nn
  have v (n : ℕ) := discrete_fin p (g.pos n)
  apply envelope_bounds (T:=fun n => discrete (g.step n) K) _ (discrete_char p g)
  intro n i
  apply le_trans _ (sampled p (g.pos n) (sites g n) i)
  apply le_of_eq
  unfold variation posRow finiteBath
  congr 1
  exact funext fun _ => abs_of_nonneg (mul_nonneg (g.pos n).le (p.nn _))

end Marked
end
end

/-! CellGeometry -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

abbrev SiteAt (g : Grid) (n : ℕ) := Fin (g.edges n + 1)
abbrev GridMat (g : Grid) := ∀ n, Matrix (SiteAt g n) (SiteAt g n) ℝ
variable (g : Grid) (m : ℕ) (i j : SiteAt g m)
def lagX := site g m j - site g m i
def binX := Set.Ico (lagX g m i j) (lagX g m i j + g.step m)

theorem binEq {j k : SiteAt g m} {t : ℝ}
    (u : t ∈ binX g m i j) (v : t ∈ binX g m i k) : j = k := by
  have w (a b : SiteAt g m) (x : t ∈ binX g m i a) (y : t ∈ binX g m i b) : a.val ≤ b.val := by
    by_contra! l
    have e : (b.val:ℝ)+1 ≤ a.val := by exact_mod_cast l
    have p := mul_le_mul_of_nonneg_left e (g.pos m).le
    have r := x.1.trans_lt y.2
    unfold lagX at r
    rw [sites g m i a,sites g m i b] at r
    linarith
  exact Fin.ext (le_antisymm (w _ _ u v) (w _ _ v u))

theorem hitCell {t : ℝ}
    (l : -g.step m * (i.val:ℝ) ≤ t)
    (u : t ≤ g.step m * ((g.edges m:ℝ)-i.val)) :
    ∃ j, t ∈ binX g m i j := by
  have p := g.pos m
  have a : 0 ≤ t/g.step m + i.val := by
    rw [← neg_le_iff_add_nonneg,le_div_iff₀ p]; linarith
  have b : t/g.step m + i.val ≤ g.edges m := by
    rw [← le_sub_iff_add_le, div_le_iff₀ p]; linarith
  let j : SiteAt g m := ⟨⌊t/g.step m + i.val⌋₊,Nat.lt_succ_of_le
    (Nat.floor_le_of_le b)⟩
  refine ⟨j,?_⟩
  have w : (j.val:ℝ) ≤ t/g.step m + i.val := Nat.floor_le a
  have v : t/g.step m + i.val < (j.val:ℝ)+1 := Nat.lt_floor_add_one _
  rw [← sub_le_iff_le_add,le_div_iff₀ p] at w
  rw [← lt_sub_iff_add_lt,div_lt_iff₀ p] at v
  unfold binX lagX
  rw [sites g m i j]
  constructor <;> linarith

theorem hitEventually (t L : ℝ) :
    ∀ᶠ m in atTop, ∀ i : SiteAt g m, |site g m i| ≤ L → ∃ j, t ∈ binX g m i j := by
  filter_upwards [g.left.eventually (eventually_ge_atTop (L-t)),
    g.right.eventually (eventually_ge_atTop (L+t))] with n hl hu
  intro u h
  rw [site,abs_le] at h
  apply hitCell <;> linarith

theorem siteRoot (m : ℕ) : site g m (g.root m) = 0 := by simp [site]

end Marked
end
end

/-! Cells -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

variable {g : Grid} (A : GridMat g) (m : ℕ) (i j : SiteAt g m) (s : ℝ)

def densityX := A m i j / g.step m
def tileX (t : ℝ) := (binX g m i j).indicator
  (fun _ => (densityX A m i j:ℂ)*phase s (lagX g m i j)) t
def cellsX (t : ℝ) := ∑ j, tileX A m i j s t

theorem tileMag : ‖(densityX A m i j:ℂ)*phase s (lagX g m i j)‖ = |densityX A m i j| := by
  rw [norm_mul,phase_norm,Complex.norm_real,Real.norm_eq_abs,mul_one]

theorem binMeasure : volume.real (binX g m i j) = g.step m := by
  rw [binX,Real.volume_real_Ico,add_sub_cancel_left,max_eq_left (g.pos m).le]

theorem tileInt : Integrable (tileX A m i j s) := by
  unfold tileX
  exact (integrable_indicator_iff measurableSet_Ico).mpr
    (integrableOn_const (measure_Ico_lt_top.ne))

theorem cellsMeas : Measurable (cellsX A m i s) := by
  unfold cellsX tileX binX
  exact Finset.measurable_fun_sum _ fun _ _ => measurable_const.indicator measurableSet_Ico

theorem cellsInt : Integrable (cellsX A m i s) :=
  integrable_finsetSum _ fun j _ => tileInt A m i j s

theorem cellsRead : (∫ t, cellsX A m i s t) = row (site g m) (A m) i s := by
  unfold cellsX
  rw [integral_finsetSum _ (fun j _ => tileInt A m i j s)]
  apply sum_congr rfl
  intro j _
  unfold tileX
  rw [integral_indicator_const _ (show MeasurableSet (binX g m i j) from measurableSet_Ico),binMeasure,Complex.real_smul,
    densityX,Complex.ofReal_div,← mul_assoc,mul_div_cancel₀ _ (by exact_mod_cast (g.pos m).ne')]
  rfl

theorem cellsAt {t : ℝ} (e : t ∈ binX g m i j) :
    cellsX A m i s t = (densityX A m i j:ℂ)*phase s (lagX g m i j) := by
  rw [cellsX,sum_eq_single_of_mem j (mem_univ _),tileX,Set.indicator_of_mem e]
  intro k _ h
  exact Set.indicator_of_notMem (fun v => h (binEq g m i v e)) _

theorem cellsBound {C : ℝ} (c : 0 ≤ C) (h : ∀ j, |densityX A m i j| ≤ C) (t : ℝ) :
    ‖cellsX A m i s t‖ ≤ C := by
  by_cases e : ∃ j, t ∈ binX g m i j
  · obtain ⟨j,u⟩ := e
    rw [cellsAt A m i j s u,tileMag]; exact h j
  push Not at e
  have w (j) : tileX A m i j s t = 0 := Set.indicator_of_notMem (e j) _
  simpa [cellsX,w] using c

theorem tileCost : (∫ t, ‖tileX A m i j s t‖) = |A m i j| := by
  have eq : (fun t => ‖tileX A m i j s t‖) = (binX g m i j).indicator
      (fun _ => |densityX A m i j|) := by
    ext t
    by_cases e : t ∈ binX g m i j <;> simp [tileX,e,phase_norm]
  rw [eq,integral_indicator_const _ (show MeasurableSet (binX g m i j) from measurableSet_Ico),binMeasure,smul_eq_mul,
    densityX,abs_div,abs_of_pos (g.pos m),mul_div_cancel₀ _ (g.pos m).ne']

theorem cellCost : (∫ t, ‖cellsX A m i s t‖) ≤ ∑ j, |A m i j| := by
  have h (j) (_ : j ∈ Finset.univ) := (tileInt A m i j s).norm
  apply (integral_mono (cellsInt A m i s).norm (integrable_finsetSum _ h)
    (fun t => norm_sum_le _ _)).trans_eq
  rw [integral_finsetSum _ h]
  exact sum_congr rfl (fun j _ => tileCost A m i j s)

end Marked
end
end

/-! Receding -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

variable {g : Grid} (A : GridMat g)
def innerX (g : Grid) (i : ∀ m, SiteAt g m) :=
  Tendsto (fun m => g.step m * (i m).val) atTop atTop ∧
    Tendsto (fun m => g.step m * ((g.edges m:ℝ)-(i m).val)) atTop atTop

def LagLaw (G : ℝ → ℝ) := ∀ (i j : ∀ m, SiteAt g m) (t : ℝ),
  innerX g i → innerX g j →
  Tendsto (fun m => lagX g m (i m) (j m)) atTop (𝓝 t) →
  Tendsto (fun m => densityX A m (i m) (j m)) atTop (𝓝 (G t))

theorem insideGrid {i : ∀ m, SiteAt g m} {L : ℝ}
    (b : ∀ᶠ m in atTop, |site g m (i m)| ≤ L) : innerX g i := by
  constructor
  · refine tendsto_atTop.2 fun r => ?_
    filter_upwards [b,g.left.eventually (eventually_ge_atTop (r+L))] with m e f
    rw [site,abs_le] at e
    linarith
  · refine tendsto_atTop.2 fun r => ?_
    filter_upwards [b,g.right.eventually (eventually_ge_atTop (r+L))] with m e f
    rw [site,abs_le] at e
    linarith

def toneX (G : ℝ → ℝ) (s t : ℝ) := (G t:ℂ) * phase s t
variable {G : ℝ → ℝ} {i : ∀ m, SiteAt g m} {L : ℝ}
theorem localView (h : LagLaw A G) (b : ∀ᶠ m in atTop, |site g m (i m)| ≤ L)
    (s t : ℝ) :
    Tendsto (fun m => cellsX A m (i m) s t) atTop (𝓝 (toneX G s t)) := by
  classical
  let j := fun m => if w : ∃ j, t ∈ binX g m (i m) j then w.choose else i m
  have v : ∀ᶠ m in atTop, t ∈ binX g m (i m) (j m) := by
    filter_upwards [b,hitEventually g t L] with m e f
    simp only [j,dif_pos (f _ e)]
    exact (f _ e).choose_spec
  have e : Tendsto (fun m => lagX g m (i m) (j m)) atTop (𝓝 t) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ g.fine
    filter_upwards [v] with m w
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr w.1)]
    linarith [w.2]
  have d : innerX g j := by
    apply insideGrid (L:=L+(|t|+1))
    filter_upwards [b,e.abs.eventually (gt_mem_nhds (lt_add_one |t|))] with m u w
    unfold lagX at w
    linarith [abs_sub_le (site g m (j m)) (site g m (i m)) 0,
      show |site g m (j m)| ≤ |site g m (j m) - site g m (i m)| + |site g m (i m)| by
        simpa using abs_add_le (site g m (j m)-site g m (i m)) (site g m (i m))]
  have z := (Complex.continuous_ofReal.tendsto _).comp (h i j t (insideGrid b) d e)
  have p : Continuous (phase s) := by unfold phase; fun_prop
  apply (z.mul ((p.tendsto _).comp e)).congr'
  filter_upwards [v] with m w
  exact (cellsAt A m _ _ s w).symm

theorem bathLaw {K : ℝ → ℝ} (g : Grid) (sk : Spectral K) :
    LagLaw (finiteBath g K) K := by
  intro i j t _ _ e
  obtain ⟨μ,f,a,rfl⟩ := sk
  apply ((specContinuous (show Spectral (line μ) from ⟨μ,f,a,rfl⟩)).tendsto t |>.comp e).congr
  intro m
  simp only [Function.comp_apply,densityX,finiteBath,bathMatrix,of_apply,
    mul_div_cancel_left₀ _ (g.pos m).ne',lagX,line,abs_sub_comm (site g m (j m)) (site g m (i m))]

end Marked
end
end

/-! TileLimits -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

variable {g : Grid} {A : GridMat g} {G : ℝ → ℝ} {i : ∀ m, SiteAt g m} {L C B : ℝ}

def fixedBound (A : GridMat g) (C : ℝ) :=
  0 ≤ C ∧ ∀ m i j, |densityX A m i j| ≤ C

theorem exhaustX : AECover (volume : Measure ℝ) atTop
    (fun r : ℝ => Set.Icc (-r) r) := aecover_Icc tendsto_neg_atTop_atBot tendsto_id

theorem localIntegrable (h : LagLaw A G) (u : fixedBound A C)
    (c : Continuous G) (b : RowBound A B) : Integrable G := by
  have z : ∀ᶠ m in atTop, |site g m (g.root m)| ≤ 0 := by simp [siteRoot]
  apply exhaustX.integrable_of_integral_norm_bounded B (fun _ => c.integrableOn_Icc)
  filter_upwards with r
  let μ := (volume : Measure ℝ).restrict (Set.Icc (-r) r)
  have l : Tendsto (fun m => ∫ t, ‖cellsX A m (g.root m) 0 t‖ ∂μ)
      atTop (𝓝 (∫ t, ‖G t‖ ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun _ => (cellsMeas _ _ _ _).norm.aestronglyMeasurable) (integrable_const _) ?_ ?_
    · intro m
      filter_upwards with t
      rw [norm_norm]
      exact cellsBound _ _ _ _ u.1 (u.2 _ _) _
    · filter_upwards with t
      simpa only [toneX,norm_mul,phase_norm,mul_one,Complex.norm_real] using
        (localView A h z 0 t).norm
  apply le_of_tendsto l
  filter_upwards with m
  exact (setIntegral_le_integral (cellsInt _ _ _ _).norm (ae_of_all _ fun _ => norm_nonneg _)).trans
    ((cellCost _ _ _ _).trans (b m (g.root m)))

theorem localCompact (h : LagLaw A G) (u : fixedBound A C)
    (b : ∀ᶠ m in atTop, |site g m (i m)| ≤ L) (s R : ℝ) :
    Tendsto (fun m => ∫ t in Set.Icc (-R) R, cellsX A m (i m) s t)
      atTop (𝓝 (∫ t in Set.Icc (-R) R, toneX G s t)) :=
  tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun _ => (cellsMeas _ _ _ _).aestronglyMeasurable) (integrable_const _)
    (fun _ => ae_of_all _ (cellsBound _ _ _ _ u.1 (u.2 _ _)))
    (ae_of_all _ (localView A h b s))

theorem cellTail {m : ℕ} (i : SiteAt g m) (w : |site g m i| ≤ L) (d : g.step m ≤ 1)
    {R D : ℝ} (l : D+L+1 ≤ R) (s : ℝ) :
    ‖∫ t in (Set.Icc (-R) R)ᶜ, cellsX A m i s t‖ ≤
      ∑ j, if D < |site g m j| then |A m i j| else 0 := by
  let S := (Set.Icc (-R) R)ᶜ
  have h (j) (_ : j ∈ Finset.univ) : Integrable (tileX A m i j s) (volume.restrict S) :=
    (tileInt _ _ _ _ _).integrableOn
  unfold cellsX
  rw [integral_finsetSum _ h]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro j _
  split
  · apply (norm_integral_le_integral_norm _).trans
    exact (setIntegral_le_integral (tileInt A m i j s).norm (ae_of_all _ fun _ => norm_nonneg _)).trans
      (tileCost _ _ _ _ _).le
  · next e =>
    rw [setIntegral_eq_zero_of_forall_eq_zero,norm_zero]
    intro t ht
    apply Set.indicator_of_notMem
    intro v
    apply ht
    have y := le_of_not_gt e
    rw [abs_le] at y w
    obtain ⟨a,b⟩ := v
    unfold lagX at a b
    constructor <;> linarith

end Marked
end
end

/-! Interior -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

variable {g : Grid} {A : GridMat g} {G : ℝ → ℝ} {i : ∀ m, SiteAt g m} {L C : ℝ}
theorem toneInt (p : Spectral G) (v : Integrable G) (s : ℝ) : Integrable (toneX G s) := by
  have := specContinuous p
  exact v.mono (Measurable.aestronglyMeasurable (by unfold toneX phase; fun_prop))
    (ae_of_all _ fun t => by rw [toneX,norm_mul,phase_norm,mul_one,Complex.norm_real])

theorem toneChar (p : Spectral G) (s : ℝ) :
    (∫ t, toneX G s t) = charFun (dm G) s := by
  obtain ⟨e,u⟩ := spectral_basic p
  rw [charFun_apply_real,dm,integral_withDensity_eq_integral_toReal_smul e.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (u _),Complex.real_smul,toneX,phase,Complex.ofReal_mul]

theorem interiorAt (h : LagLaw A G) (u : fixedBound A C) (p : Spectral G) (v : Integrable G)
    (y : Tails (site g) A) (b : ∀ᶠ m in atTop, |site g m (i m)| ≤ L) (s : ℝ) :
    Tendsto (fun m => row (site g m) (A m) (i m) s) atTop (𝓝 (charFun (dm G) s)) := by
  rw [← toneChar p s]
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  have a : 0 < ε/3 := by positivity
  obtain ⟨D,d⟩ := y L _ a
  obtain ⟨R,r,w⟩ := ((eventually_ge_atTop (D+L+1)).and (Metric.tendsto_nhds.mp
    (exhaustX.integral_tendsto_of_countably_generated (toneInt p v s)) _ a)).exists
  filter_upwards [Metric.tendsto_nhds.mp (localCompact h u b s R) _ a,b,d,
    g.fine.eventually (gt_mem_nhds zero_lt_one)] with m c t f l
  have e1 := cellTail (A:=A) (i m) t l.le r s
  have e2 := e1.trans (f _ t)
  have e3 := integral_add_compl (measurableSet_Icc (a := -R) (b:=R)) (cellsInt A m (i m) s)
  rw [← cellsRead,← e3]
  rw [dist_eq_norm] at c w ⊢
  have q (x y z u : ℂ) : ‖x-u‖ < ε/3 → ‖y‖ ≤ ε/3 → ‖u-z‖ < ε/3 → ‖x+y-z‖ < ε := by
    intro p1 p2 p3
    rw [show x+y-z = (x-u)+y+(u-z) by ring]
    linarith [norm_add_le (x-u) y,norm_add_le (x-u+y) (u-z)]
  exact q _ _ _ _ c e2 w

theorem allInterior (h : LagLaw A G) (u : fixedBound A C) (p : Spectral G)
    (v : Integrable G) (y : Tails (site g) A) (s : ℝ) :
    Interior (site g) A s (mc (dm G) s) := by
  classical
  intro L ε e
  by_cases l : 0 ≤ L
  · let bad := fun n (i : SiteAt g n) => |site g n i| ≤ L ∧ ε <
      ‖row (site g n) (A n) i s - mc (dm G) s‖
    let k := fun n => if q : ∃ j, bad n j then q.choose else g.root n
    have m : ∀ᶠ n in atTop, |site g n (k n)| ≤ L := by
      filter_upwards with n
      unfold k
      split
      · next q => exact q.choose_spec.1
      · simpa [siteRoot]
    have := dm_finite v (spectral_basic p).2
    have a := interiorAt h u p v y m s
    rw [char_even s (spectral_sine p (spectral_basic p).1 (spectral_basic p).2 s)] at a
    filter_upwards [Metric.tendsto_nhds.mp a ε e] with n t
    intro i b
    by_contra! c
    have o : ∃ j, bad n j := ⟨i,b,c⟩
    rw [dist_eq_norm,show k n = o.choose from dif_pos o] at t
    exact t.not_ge o.choose_spec.2.le
  · exact Eventually.of_forall fun _ _ w => (l ((abs_nonneg _).trans w)).elim

end Marked
end
end

/-! LineReduction -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

variable {Γ : ℝ} {K G : ℝ → ℝ} (g : Grid) (a : 0 < Γ) (sk : Spectral K)
  (hi : Integrable K) (kg : (∫ t, K t) < Γ) (h : ℝ)

theorem spinSize (a : Spins n) (i : SiteX n) : |spin a i| = 1 := by
  unfold spin
  split <;> simp

theorem fluctuation {p : Spins n → ℝ} (u : ∀ a, 0 < p a) (v : ∑ a, p a = 1)
    (a : Spins n) (i : SiteX n) : |centered p a i| ≤ 2 := by
  have z : |∑ b, p b * spin b i| ≤ 1 := by
    apply (abs_sum_le_sum_abs _ _).trans
    simpa only [abs_mul,spinSize,mul_one,abs_of_pos (u _),v] using (le_refl (1:ℝ))
  exact (abs_sub _ _).trans (by rw [spinSize]; linarith)

include a in
theorem spinCap (K : ℝ → ℝ) : fixedBound (finiteSpin g Γ h K) 4 := by
  refine ⟨by norm_num, ?_⟩
  intro m i j
  let p := gibbs Γ (g.step m) h K (site g m)
  obtain ⟨u,v⟩ := finite_law a (g.pos m) h K (site g m)
  have d := g.pos m
  rw [densityX,abs_div,abs_of_pos d,div_le_iff₀ d]
  change |∑ x, g.step m*p x*centered p x i * centered p x j| ≤ _
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ x, g.step m*p x*2*2 := by
      apply sum_le_sum
      intro x _
      have z : 0 ≤ g.step m * p x := mul_nonneg d.le (u x).le
      rw [abs_mul,abs_mul,abs_of_nonneg z]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (fluctuation u v _ _) z)
        (fluctuation u v _ _) (abs_nonneg _) (mul_nonneg z zero_le_two)
    _ = _ := by rw [← sum_mul,← sum_mul,← Finset.mul_sum,show ∑ x, p x = 1 from v]; ring

include hi sk in
theorem bathCap : fixedBound (finiteBath g K) (K 0) := by
  have p := bath_profile sk hi
  refine ⟨p.nn _,fun n i j => ?_⟩
  rw [densityX,finiteBath,bathMatrix,of_apply,mul_div_cancel_left₀ _ (g.pos n).ne',abs_of_nonneg (p.nn _)]
  exact p.dec (by simp)

include sk hi in
theorem bathInterior (s : ℝ) :
    Interior (site g) (finiteBath g K) s (mc (dm K) s) :=
  allInterior (bathLaw g sk) (bathCap g sk hi) sk hi (bathControl g sk hi).2 s

include a sk hi kg in
theorem fromLag (p : Spectral G) (l : LagLaw (finiteSpin g Γ h K) G) :
    LocalInput g Γ h K G := by
  obtain ⟨U,b,u,t⟩ := spinControl g a sk hi kg h
  have := seriesFinite a hi kg (spectral_basic sk).2
  obtain ⟨⟨B,w⟩,y⟩ := envelope_bounds u t
  have z := spinCap g a h K
  have v := localIntegrable l z (specContinuous p) w
  have := dm_finite v (spectral_basic p).2
  have f : Comparison Γ K G := by
    have c : ∀ᶠ n in atTop, |site g n (g.root n)| ≤ 0 := by simp [siteRoot]
    exact signed_order (Q:=lineSeries Γ K) (x:=site g) (A:=finiteSpin g Γ h K) (o:=g.root) U
      (fun n => (pos_variation _ _ _).trans (u n _)) t (interiorAt l z p v y c)
  exact ⟨f,allInterior l z p v y,bathInterior g sk hi,⟨B,w⟩,(bathControl g sk hi).1,
    (bathControl g sk hi).2⟩

include a sk hi kg in
theorem completeMesh (p : Spectral G) (l : LagLaw (finiteSpin g Γ h K) G) :
    Nonempty (Mesh Γ K G) :=
  assemble_mesh hi kg (fromLag g a sk hi kg h p l) (markedBound a sk hi kg g h)

end Marked
end
end


#check Marked.seriesFinite
#print axioms Marked.seriesFinite
#check Marked.spinUnweighted
#print axioms Marked.spinUnweighted
#check Marked.spinControl
#print axioms Marked.spinControl
#check Marked.bathControl
#print axioms Marked.bathControl
#check Marked.binEq
#print axioms Marked.binEq
#check Marked.hitCell
#print axioms Marked.hitCell
#check Marked.hitEventually
#print axioms Marked.hitEventually
#check Marked.siteRoot
#print axioms Marked.siteRoot
#check Marked.tileMag
#print axioms Marked.tileMag
#check Marked.binMeasure
#print axioms Marked.binMeasure
#check Marked.tileInt
#print axioms Marked.tileInt
#check Marked.cellsMeas
#print axioms Marked.cellsMeas
#check Marked.cellsInt
#print axioms Marked.cellsInt
#check Marked.cellsRead
#print axioms Marked.cellsRead
#check Marked.cellsAt
#print axioms Marked.cellsAt
#check Marked.cellsBound
#print axioms Marked.cellsBound
#check Marked.tileCost
#print axioms Marked.tileCost
#check Marked.cellCost
#print axioms Marked.cellCost
#check Marked.insideGrid
#print axioms Marked.insideGrid
#check Marked.localView
#print axioms Marked.localView
#check Marked.bathLaw
#print axioms Marked.bathLaw
#check Marked.exhaustX
#print axioms Marked.exhaustX
#check Marked.localIntegrable
#print axioms Marked.localIntegrable
#check Marked.localCompact
#print axioms Marked.localCompact
#check Marked.cellTail
#print axioms Marked.cellTail
#check Marked.toneInt
#print axioms Marked.toneInt
#check Marked.toneChar
#print axioms Marked.toneChar
#check Marked.interiorAt
#print axioms Marked.interiorAt
#check Marked.allInterior
#print axioms Marked.allInterior
#check Marked.spinSize
#print axioms Marked.spinSize
#check Marked.fluctuation
#print axioms Marked.fluctuation
#check Marked.spinCap
#print axioms Marked.spinCap
#check Marked.bathCap
#print axioms Marked.bathCap
#check Marked.bathInterior
#print axioms Marked.bathInterior
#check Marked.fromLag
#print axioms Marked.fromLag
#check Marked.completeMesh
#print axioms Marked.completeMesh
