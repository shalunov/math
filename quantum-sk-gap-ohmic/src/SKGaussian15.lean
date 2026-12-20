module
public import SKJDirecting
public import Mathlib.Analysis.InnerProductSpace.l2Space

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

section SKGFrame


variable {Γ β a b t s u v y q : ℝ} {X D : Kern}
variable {hb : 0 < β} {w : GridSpace β}
variable {P T : Type} [MeasurableSpace P] [MeasurableSpace T]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1100000
open scoped BoundedContinuousFunction
open ScalarCascade
variable {hg : 0 ≤ Γ} {N : ℕ → ℕ} {i : ∀ k, Fin (N k)} {ρ : ProbabilityMeasure CloneRetained}
variable {ν : ProbabilityMeasure (GridSpace β)}
variable {d m n : ℕ}

variable {x : CloneRetained} {j a : ℕ} {p : ℕ → ℕ}

variable {M : ℕ → ℕ} {η : ProbabilityMeasure (R102RetainedGrid β)}

variable {φ : ℕ → ℕ} {Λ : JointPanels}
open scoped ProbabilityTheory
variable {ξ : ProbabilityMeasure (ProbabilityMeasure GramPoint)} {ω : ProbabilityMeasure GramPoint}
variable {v : ℕ → Kern} {b c : GramPoint} {L : ℕ}
def GFrame (v : ℕ → Kern) := ∀ x y : Kern,
    HasSum (fun n => inner ℝ (v n) x * inner ℝ (v n) y) (inner ℝ x y)

theorem g_frame : ∃ v, GFrame v := by
  obtain ⟨s,b,_⟩ := exists_hilbertBasis ℝ Kern
  obtain ⟨u,du⟩ := TopologicalSpace.exists_dense_seq Kern
  choose k hk using fun i : s => du.exists_dist_lt (b i) (by norm_num : (0:ℝ) < 1/2)
  have t : Function.Injective k := by
    intro i j h
    by_contra w
    have a := hk i
    rw [h] at a
    have m : dist (b i) (b j) < 1 := by
      have e := dist_triangle_right (b i) (b j) (u (k j))
      linarith [hk j]
    rw [dist_eq_norm] at m
    have z := norm_sub_sq_real (b i) (b j)
    rw [b.orthonormal.norm_eq_one,b.orthonormal.norm_eq_one,b.orthonormal.inner_eq_zero w] at z
    nlinarith [norm_nonneg (b i - b j)]
  let v := Function.extend k b (0 : ℕ → Kern)
  refine ⟨v,fun x y => ?_⟩
  apply (t.hasSum_iff ?_).mp
  · change HasSum (fun i => inner ℝ (v (k i)) x * inner ℝ (v (k i)) y) (inner ℝ x y)
    simp only [v,Function.Injective.extend_apply t]
    simp_rw [show ∀ i, inner ℝ (b i) x = inner ℝ x (b i) from fun i => real_inner_comm _ _]
    exact b.hasSum_inner_mul_inner x y
  intro n e
  have w : v n = 0 := Function.extend_apply' _ _ _ e
  simp [w]

abbrev GStream := ℕ → ℝ
abbrev gNoise := iidStream (gaussianReal 0 1)

def gPart (a : ℕ → ℝ) (n : ℕ) (g : GStream) : ℝ := ∑ i ∈ Finset.range n, a i*g i

theorem g_part_meas (a : ℕ → ℝ) (n : ℕ) : Measurable (gPart a n) :=
  Finset.measurable_fun_sum _ (fun _ _ => measurable_const.mul (measurable_pi_apply _))

theorem g_white (a : Fin n → ℝ) (r : ℝ) (h : r^2 = ∑ i, a i^2) :
    MeasurePreserving (fun g => ∑ i, a i*g i) (white (Fin n)) (incGaussian r) := by
  induction n generalizing r with
  | zero =>
    have e : r=0 := by simpa using h
    subst r
    refine ⟨by fun_prop,?_⟩
    simp [incGaussian,Measure.map_const]
  | succ n ih =>
    let b := fun i : Fin n => a i.castSucc
    let t := Real.sqrt (∑ i, b i^2)
    have c : t^2 = ∑ i, b i^2 := Real.sq_sqrt (by positivity)
    have p := ((inc_law (a (Fin.last n))).prod (ih b t c)).comp (last_iid (gaussianReal 0 1) n)
    have u : r^2 = (a (Fin.last n))^2+t^2 := by
      rw [h,Fin.sum_univ_castSucc,c,add_comm]
    have w : MeasurePreserving (fun x : ℝ × ℝ => x.1+x.2)
        ((incGaussian (a (Fin.last n))).prod (incGaussian t)) (incGaussian r) :=
      ⟨measurable_fst.add measurable_snd, inc_add u⟩
    have e : (fun g : Fin (n+1) → ℝ => ∑ i, a i*g i) =
        (fun x : ℝ × ℝ => x.1+x.2) ∘ (Prod.map (fun z => a (Fin.last n)*z)
          (fun g => ∑ i, b i*g i) ∘
          fun x : Fin (n+1) → ℝ => (x (Fin.last n),fun j : Fin n => x j.castSucc)) := by
      funext g
      rw [Fin.sum_univ_castSucc,add_comm]
      rfl
    rw [e]
    exact w.comp p

theorem g_part_law (a : ℕ → ℝ) (n : ℕ) (r : ℝ)
    (e : r^2 = ∑ i ∈ Finset.range n, a i^2) :
    MeasurePreserving (gPart a n) gNoise (incGaussian r) := by
  have w : MeasurePreserving (fun g : GStream => fun i : Fin n => g i) gNoise (white (Fin n)) :=
    ⟨Measurable.of_eval fun _ => measurable_pi_apply _,head_projection _ n⟩
  rw [← Fin.sum_univ_eq_sum_range] at e
  have s := (g_white (fun i : Fin n => a i) r e).comp w
  have k : gPart a n = (fun z : Fin n → ℝ => ∑ i, a i.val*z i) ∘
      (fun g : GStream => fun i : Fin n => g i) := by
    funext g
    exact (Fin.sum_univ_eq_sum_range (fun i => a i*g i) n).symm
  rw [k]
  exact s
end SKGFrame

section SKGDiff


variable {Γ β a b t s u v y q : ℝ} {X D : Kern}
variable {hb : 0 < β} {w : GridSpace β}
variable {P T : Type} [MeasurableSpace P] [MeasurableSpace T]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1100000
open scoped BoundedContinuousFunction
open ScalarCascade
variable {hg : 0 ≤ Γ} {N : ℕ → ℕ} {i : ∀ k, Fin (N k)} {ρ : ProbabilityMeasure CloneRetained}
variable {ν : ProbabilityMeasure (GridSpace β)}
variable {d m n : ℕ}

variable {x : CloneRetained} {j a : ℕ} {p : ℕ → ℕ}

variable {M : ℕ → ℕ} {η : ProbabilityMeasure (R102RetainedGrid β)}

variable {φ : ℕ → ℕ} {Λ : JointPanels}
open scoped ProbabilityTheory
variable {ξ : ProbabilityMeasure (ProbabilityMeasure GramPoint)} {ω : ProbabilityMeasure GramPoint}
variable {v : ℕ → Kern} {b c : GramPoint} {L : ℕ}
def gClip (t : ℝ) := min 1 |t|

theorem g_clip_cap (x : ℝ) : |gClip x| ≤ 1 := by
  rw [gClip,abs_of_nonneg (le_min zero_le_one (abs_nonneg _))]
  exact min_le_left _ _

theorem g_clip_meas : Measurable gClip :=
  measurable_const.min (continuous_abs : Continuous (abs : ℝ → ℝ)).measurable

omit [IsProbabilityMeasure μ] in
theorem g_test {Z : ℕ → P → ℝ} {f : ℝ → ℝ} {C : ℝ} {s : ℕ → ℝ} {r : ℝ}
    (e : ∀ n, MeasurePreserving (Z n) μ (incGaussian (s n)))
    (w : Tendsto s atTop (𝓝 r)) (c : Continuous f) (b : ∀ x, |f x| ≤ C) :
    Tendsto (fun n => ∫ g, f (Z n g) ∂μ) atTop (𝓝 (∫ x, f x ∂incGaussian r)) := by
  have a (n) : (∫ g, f (Z n g) ∂μ) = ∫ x, f (s n*x) ∂gaussianReal 0 1 := by
    rw [← integral_map (e n).measurable.aemeasurable c.aestronglyMeasurable,(e n).map_eq,
      ← (inc_law (s n)).map_eq,integral_map (inc_law _).measurable.aemeasurable c.aestronglyMeasurable]
  simp_rw [a]
  rw [← (inc_law r).map_eq,integral_map (inc_law _).measurable.aemeasurable c.aestronglyMeasurable]
  exact tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun n => (c.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
    (integrable_const C) (fun _ => .of_forall fun _ => by rw [Real.norm_eq_abs];exact b _)
    (.of_forall fun x => (c.tendsto _).comp (w.mul_const x))

theorem g_tail (a : ℕ → ℝ) (h : n ≤ m) :
    MeasurePreserving (fun g => gPart a m g - gPart a n g) gNoise
      (incGaussian (Real.sqrt ((∑ i ∈ Finset.range m, a i^2)-(∑ i ∈ Finset.range n, a i^2)))) := by
  let u := fun i => if i < n then 0 else a i
  have l (f : ℕ → ℝ) : (∑ i ∈ Finset.range m, f i) - (∑ i ∈ Finset.range n, f i) =
      ∑ i ∈ Finset.range m, if i < n then 0 else f i := by
    rw [← Finset.sum_range_add_sum_Ico f h,add_sub_cancel_left,
      ← Finset.sum_range_add_sum_Ico (fun i => if i < n then 0 else f i) h,
      Finset.sum_eq_zero (s:=Finset.range n) (fun i k => if_pos (Finset.mem_range.mp k)),zero_add]
    exact Finset.sum_congr rfl fun i k => (if_neg (not_lt.mpr (Finset.mem_Ico.mp k).1)).symm
  have v : (fun g => gPart a m g - gPart a n g) = gPart u m := by
    funext g
    unfold gPart
    rw [l]
    exact Finset.sum_congr rfl fun i _ => by unfold u;split <;> simp
  have j : (∑ i ∈ Finset.range m, a i^2)-(∑ i ∈ Finset.range n, a i^2) =
      ∑ i ∈ Finset.range m, u i^2 := by
    rw [l]
    exact Finset.sum_congr rfl fun i _ => by unfold u;split <;> simp
  rw [v,j]
  exact g_part_law _ _ _ (Real.sq_sqrt (by positivity))

def gCoeff (v : ℕ → Kern) (β : ℝ) (b : GramPoint) (i : ℕ) := β * inner ℝ (v i) b.1

def gEval (v : ℕ → Kern) (β : ℝ) (n : ℕ) (g : GStream) (b : GramPoint) :=
  gPart (gCoeff v β b) n g

theorem g_eval_meas (v : ℕ → Kern) (β : ℝ) (n : ℕ) :
    Measurable (Function.uncurry (gEval v β n)) := by
  unfold Function.uncurry gEval gPart gCoeff
  exact Finset.measurable_fun_sum _ fun i _ => (measurable_const.mul
    (continuous_const.inner (continuous_fst.comp continuous_snd)).measurable).mul
    ((measurable_pi_apply _).comp measurable_fst)

theorem g_energy (e : GFrame v) (β : ℝ) (b : GramPoint) :
    Tendsto (fun n => ∑ i ∈ Finset.range n, (gCoeff v β b i)^2) atTop (𝓝 ((β*‖b.1‖)^2)) := by
  have w := ((e b.1 b.1).mul_left (β^2)).tendsto_sum_nat
  rw [real_inner_self_eq_norm_sq] at w
  simpa only [gCoeff,mul_pow,← sq] using w

def gError (v : ℕ → Kern) (β : ℝ) (m n : ℕ) (z : GramPoint × GStream) :=
  gClip (gEval v β m z.2 z.1 - gEval v β n z.2 z.1)

theorem g_err_tame (v : ℕ → Kern) (β : ℝ) (m n : ℕ) : Tame (gError v β m n) :=
  ⟨g_clip_meas.comp (((g_eval_meas v β m).comp measurable_swap).sub
    ((g_eval_meas v β n).comp measurable_swap)),1,fun _ => g_clip_cap _⟩

theorem g_err_limit (e : GFrame v) (β : ℝ) (b : GramPoint) {M N : ℕ → ℕ}
    (u : Tendsto M atTop atTop) (w : Tendsto N atTop atTop) (h : ∀ i, N i ≤ M i) :
    Tendsto (fun i => ∫ g, gError v β (M i) (N i) (b,g) ∂gNoise) atTop (𝓝 0) := by
  have l := g_energy e β b
  have k := (((l.comp u).sub (l.comp w)).sqrt)
  rw [sub_self,Real.sqrt_zero] at k
  have r := g_test (fun i => g_tail (gCoeff v β b) (h i)) k
    (show Continuous gClip from continuous_const.min continuous_id.abs) g_clip_cap
  simpa [gError,gEval,incGaussian,gClip,Function.comp_def] using r
end SKGDiff

section SKGSeries


variable {Γ β a b t s u v y q : ℝ} {X D : Kern}
variable {hb : 0 < β} {w : GridSpace β}
variable {P T : Type} [MeasurableSpace P] [MeasurableSpace T]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1100000
open scoped BoundedContinuousFunction
open ScalarCascade
variable {hg : 0 ≤ Γ} {N : ℕ → ℕ} {i : ∀ k, Fin (N k)} {ρ : ProbabilityMeasure CloneRetained}
variable {ν : ProbabilityMeasure (GridSpace β)}
variable {d m n : ℕ}

variable {x : CloneRetained} {j a : ℕ} {p : ℕ → ℕ}

variable {M : ℕ → ℕ} {η : ProbabilityMeasure (R102RetainedGrid β)}

variable {φ : ℕ → ℕ} {Λ : JointPanels}
open scoped ProbabilityTheory
variable {ξ : ProbabilityMeasure (ProbabilityMeasure GramPoint)} {ω : ProbabilityMeasure GramPoint}
variable {v : ℕ → Kern} {b c : GramPoint} {L : ℕ}
variable {μ₀ : Measure GramPoint} [IsProbabilityMeasure μ₀]

theorem g_err_integral (μ₀ : Measure GramPoint) [IsProbabilityMeasure μ₀]
    (e : GFrame v) (β : ℝ) {M N : ℕ → ℕ}
    (u : Tendsto M atTop atTop) (w : Tendsto N atTop atTop) (h : ∀ i, N i ≤ M i) :
    Tendsto (fun i => ∫ z, gError v β (M i) (N i) z ∂μ₀.prod gNoise) atTop (𝓝 0) := by
  have j (i) := tame_int (μ:=μ₀.prod gNoise) (g_err_tame v β (M i) (N i))
  simp_rw [fun i => integral_prod _ (j i)]
  rw [← show (∫ _ : GramPoint, (0:ℝ) ∂μ₀) = 0 by simp]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun i => (j i).integral_prod_left.aestronglyMeasurable) (integrable_const 1) ?_
    (.of_forall fun b => g_err_limit e β b u w h)
  intro i
  filter_upwards with b
  exact norm_integral_le_of_norm_le_const (by
    filter_upwards with x
    rw [Real.norm_eq_abs]
    exact g_clip_cap _ ) |>.trans (by simp)

theorem g_fast (μ₀ : Measure GramPoint) [IsProbabilityMeasure μ₀] (e : GFrame v) (β : ℝ) :
    ∃ N : ℕ → ℕ, StrictMono N ∧ Summable fun i =>
      ∫ z, gError v β (N (i+1)) (N i) z ∂μ₀.prod gNoise := by
  let H := fun m n => ∫ z, gError v β m n z ∂μ₀.prod gNoise
  have a (i : ℕ) : ∃ k, ∀ n ≥ k, ∀ m ≥ n, H m n ≤ (1/2:ℝ)^i := by
    by_contra! b
    choose n h m r s using b
    have t : Tendsto n atTop atTop := tendsto_atTop_mono h tendsto_id
    have l := g_err_integral μ₀ e β (tendsto_atTop_mono r t) t r
    obtain ⟨k,f⟩ := (l.eventually (gt_mem_nhds (by positivity : (0:ℝ)<(1/2:ℝ)^i))).exists
    exact (s k).not_ge f.le
  choose k t using a
  let N := fun i => i + (Finset.range (i+1)).sup k
  have s : StrictMono N := by
    intro i j h
    exact Nat.add_lt_add_of_lt_of_le h (Finset.sup_mono (Finset.range_mono (by omega)))
  refine ⟨N,s,Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ =>
    le_min zero_le_one (abs_nonneg _))) (fun i => t i (N i) ?_ _ (s (Nat.lt_succ_self i)).le)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))⟩
  exact le_trans (Finset.le_sup (f:=k) (Finset.mem_range.mpr (Nat.lt_succ_self i))) (Nat.le_add_left ..)

theorem g_clip_series {F : ℕ → P → ℝ} (m : ∀ i, Measurable (F i))
    (s : Summable fun i => ∫ z, gClip (F i z) ∂μ) :
    ∀ᵐ z ∂μ, Summable fun i => F i z := by
  let H := fun i z => ENNReal.ofReal (gClip (F i z))
  have h (i) : Measurable (H i) := (g_clip_meas.comp (m i)).ennreal_ofReal
  have v (i) (z) : 0 ≤ gClip (F i z) := le_min zero_le_one (abs_nonneg _)
  have a : (∫⁻ z, ∑' i, H i z ∂μ) ≠ ⊤ := by
    rw [lintegral_tsum (fun i => (h i).aemeasurable)]
    have w (i) : (∫⁻ z, H i z ∂μ) = ENNReal.ofReal (∫ z, gClip (F i z) ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal
        (tame_int ⟨g_clip_meas.comp (m i),1,fun _ => g_clip_cap _⟩) (.of_forall (v i))).symm
    simp_rw [w]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => integral_nonneg (v i)) s]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top (Measurable.tsum h) a] with z l
  have t : Summable fun i => gClip (F i z) := by
    simpa only [H,ENNReal.toReal_ofReal (v _ _)] using ENNReal.summable_toReal l.ne
  apply Summable.of_norm_bounded_eventually t
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [t.tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one)] with i r
  have w : |F i z| < 1 := (min_lt_iff.mp r).resolve_left (lt_irrefl _)
  rw [Real.norm_eq_abs,gClip,min_eq_right w.le]

def gField (v : ℕ → Kern) (β : ℝ) (N : ℕ → ℕ) (g : GStream) (b : GramPoint) :=
  gEval v β (N 0) g b + ∑' i, (gEval v β (N (i+1)) g b - gEval v β (N i) g b)

theorem g_field_meas (v : ℕ → Kern) (β : ℝ) (N : ℕ → ℕ) :
    Measurable (Function.uncurry (gField v β N)) :=
  (g_eval_meas v β _).add (Measurable.tsum fun i =>
    (g_eval_meas v β (N (i+1))).sub (g_eval_meas v β (N i)))

theorem g_convergence (μ₀ : Measure GramPoint) [IsProbabilityMeasure μ₀]
    (e : GFrame v) (β : ℝ) : ∃ N : ℕ → ℕ, StrictMono N ∧
    ∀ᵐ b ∂μ₀, ∀ᵐ g ∂gNoise, Tendsto (fun i => gEval v β (N i) g b) atTop (𝓝 (gField v β N g b)) := by
  obtain ⟨N,u,w⟩ := g_fast μ₀ e β
  refine ⟨N,u,?_⟩
  let F (i : ℕ) (z : GramPoint × GStream) := gEval v β (N (i+1)) z.2 z.1 - gEval v β (N i) z.2 z.1
  have m (i) : Measurable (F i) :=
    ((g_eval_meas v β _).comp measurable_swap).sub ((g_eval_meas v β _).comp measurable_swap)
  filter_upwards [Measure.ae_ae_of_ae_prod (g_clip_series m w)] with b h
  filter_upwards [h] with g r
  have t := tendsto_const_nhds (x:=gEval v β (N 0) g b) |>.add r.hasSum.tendsto_sum_nat
  exact t.congr fun i => by
    dsimp only [F]
    rw [Finset.sum_range_sub (fun j => gEval v β (N j) g b),add_sub_cancel]
end SKGSeries

section SKGMarginal


variable {Γ β a b t s u v y q : ℝ} {X D : Kern}
variable {hb : 0 < β} {w : GridSpace β}
variable {P T : Type} [MeasurableSpace P] [MeasurableSpace T]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 140000
open scoped BoundedContinuousFunction
open ScalarCascade
variable {hg : 0 ≤ Γ} {N : ℕ → ℕ} {i : ∀ k, Fin (N k)} {ρ : ProbabilityMeasure CloneRetained}
variable {ν : ProbabilityMeasure (GridSpace β)}
variable {d m n : ℕ}

variable {x : CloneRetained} {j a : ℕ} {p : ℕ → ℕ}

variable {M : ℕ → ℕ} {η : ProbabilityMeasure (R102RetainedGrid β)}

variable {φ : ℕ → ℕ} {Λ : JointPanels}
open scoped ProbabilityTheory
variable {ξ : ProbabilityMeasure (ProbabilityMeasure GramPoint)} {ω : ProbabilityMeasure GramPoint}
variable {v : ℕ → Kern} {b c : GramPoint} {L : ℕ}
def gConverges (v : ℕ → Kern) (β : ℝ) (N : ℕ → ℕ) (b : GramPoint) :=
  ∀ᵐ g ∂gNoise, Tendsto (fun i => gEval v β (N i) g b) atTop (𝓝 (gField v β N g b))

theorem g_law_limit {a : ℕ → ℝ} {Z : GStream → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (h : Measurable Z) (s : Tendsto (fun n => ∑ i ∈ Finset.range n, a i^2) atTop (𝓝 (r^2)))
    (u : StrictMono N) (w : ∀ᵐ g ∂gNoise, Tendsto (fun i => gPart a (N i) g) atTop (𝓝 (Z g))) :
    gNoise.map Z = incGaussian r := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  rw [integral_map h.aemeasurable F.continuous.aestronglyMeasurable]
  have k := (s.comp u.tendsto_atTop).sqrt
  rw [Real.sqrt_sq hr] at k
  have o := g_test (fun i => g_part_law a (N i) _ (Real.sq_sqrt (by positivity))) k
    F.continuous (C:=‖F‖) (fun x => by simpa only [Real.norm_eq_abs] using F.norm_coe_le_norm x)
  refine tendsto_nhds_unique ?_ o
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖F‖)
    (fun i => (F.continuous.measurable.comp (g_part_meas _ _)).aestronglyMeasurable)
    (integrable_const _) (fun _ => .of_forall fun _ => F.norm_coe_le_norm _) ?_
  filter_upwards [w] with g t
  exact (F.continuous.tendsto _).comp t

theorem g_scale (β r : ℝ) : incGaussian (β*r) = scaledNormal β r := by
  unfold incGaussian scaledNormal
  congr 1
  exact NNReal.eq (mul_pow _ _ _)

theorem g_section {Y : GStream → GramPoint → ℝ} (h : Measurable (Function.uncurry Y)) (b : GramPoint) :
    Measurable fun g => Y g b :=
  h.comp (measurable_id.prodMk (show Measurable (fun _ : GStream => b) from measurable_const))

theorem g_point (hb : 0 < β) (e : GFrame v) (u : StrictMono N) (w : gConverges v β N b) :
    gNoise.map (fun g => gField v β N g b) = scaledNormal β ‖b.1‖ := by
  rw [← g_scale]
  exact g_law_limit (Z:=fun g => gField v β N g b) (a:=gCoeff v β b)
    (by positivity) (g_section (g_field_meas v β N) b) (g_energy e β b) u w

theorem g_difference (hb : 0 < β) (e : GFrame v) (u : StrictMono N)
    (w : gConverges v β N b) (z : gConverges v β N c) :
    gNoise.map (fun g => gField v β N g b - gField v β N g c) =
      scaledNormal β (dist b.1 c.1) := by
  rw [dist_eq_norm,← g_scale]
  have t (y : GramPoint) : Measurable (fun g => gField v β N g y) :=
    g_section (g_field_meas v β N) y
  refine g_law_limit (by positivity) ((t b).sub (t c)) (g_energy e β (b-c)) u ?_
  filter_upwards [w,z] with g m n
  refine (m.sub n).congr fun i => ?_
  simp only [gEval,gPart,gCoeff,Prod.fst_sub,inner_sub_right,mul_sub,sub_mul,Finset.sum_sub_distrib]

theorem g_marginals (hb : 0 < β) (e : GFrame v) (u : StrictMono N)
    (h : ∀ᵐ b ∂ω.toMeasure, admissiblePoint hb b)
    (w : ∀ᵐ b ∂ω.toMeasure, gConverges v β N b) :
    fieldMarginals hb ω.toMeasure gNoise (gField v β N) := by
  refine ⟨g_field_meas ..,?_,?_⟩
  · filter_upwards [h,w] with b a k
    exact ⟨a,g_point hb e u k⟩
  filter_upwards [w] with b k
  filter_upwards [w] with c l
  exact g_difference hb e u k l

theorem common_gaussian (hb : 0 < β)
    (h : ∀ᵐ ω ∂ξ.toMeasure, ∀ᵐ b ∂ω.toMeasure, admissiblePoint hb b) :
    ∃ (v : ℕ → Kern) (N : ℕ → ℕ), GFrame v ∧ StrictMono N ∧
      Measurable (Function.uncurry (gField v β N)) ∧
      ∀ᵐ ω ∂ξ.toMeasure, fieldMarginals hb ω.toMeasure gNoise (gField v β N) ∧
        ∀ᵐ b ∂ω.toMeasure, gConverges v β N b := by
  obtain ⟨v,e⟩ := g_frame
  let μ := ξ.toMeasure ⊗ₘ directingKernel
  have : IsProbabilityMeasure (μ.map Prod.snd) := ((Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance)
  obtain ⟨N,u,w⟩ := g_convergence (μ.map Prod.snd) e β
  have a : ∀ᵐ z ∂μ, gConverges v β N z.2 :=
    ae_of_ae_map (p:=gConverges v β N) measurable_snd.aemeasurable w
  refine ⟨v,N,e,u,g_field_meas ..,?_⟩
  filter_upwards [h,Measure.ae_ae_of_ae_compProd a] with ω b c
  exact ⟨g_marginals hb e u b c,c⟩
end SKGMarginal

-- REPORTS
end SK
end
end
#check SK.g_frame
#print axioms SK.g_frame
#check SK.g_part_meas
#print axioms SK.g_part_meas
#check SK.g_white
#print axioms SK.g_white
#check SK.g_part_law
#print axioms SK.g_part_law
#check SK.g_clip_cap
#print axioms SK.g_clip_cap
#check SK.g_clip_meas
#print axioms SK.g_clip_meas
#check SK.g_test
#print axioms SK.g_test
#check SK.g_tail
#print axioms SK.g_tail
#check SK.g_eval_meas
#print axioms SK.g_eval_meas
#check SK.g_energy
#print axioms SK.g_energy
#check SK.g_err_tame
#print axioms SK.g_err_tame
#check SK.g_err_limit
#print axioms SK.g_err_limit
#check SK.g_err_integral
#print axioms SK.g_err_integral
#check SK.g_fast
#print axioms SK.g_fast
#check SK.g_clip_series
#print axioms SK.g_clip_series
#check SK.g_field_meas
#print axioms SK.g_field_meas
#check SK.g_convergence
#print axioms SK.g_convergence
#check SK.g_law_limit
#print axioms SK.g_law_limit
#check SK.g_scale
#print axioms SK.g_scale
#check SK.g_section
#print axioms SK.g_section
#check SK.g_point
#print axioms SK.g_point
#check SK.g_difference
#print axioms SK.g_difference
#check SK.g_marginals
#print axioms SK.g_marginals
#check SK.common_gaussian
#print axioms SK.common_gaussian
