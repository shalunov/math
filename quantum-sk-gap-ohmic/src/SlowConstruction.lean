module
public import SlowResolvent


/-! Bath -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {σ τ μ : Measure ℝ} {r s t ε : ℝ} {z : ℂ}

theorem lineI6 [IsFiniteMeasure σ] (h : ∀ᵐ w ∂σ, 0 < w) (t : ℝ) :
    Integrable (fun w => Real.exp (-w * |t|)) σ := by
  by_cases o : σ = 0
  · simp [o]
  exact line_int ⟨h,o⟩ _

variable {f g : ℝ → ℝ}
theorem specMul6 (a : Spectral f) (b : Spectral g) : Spectral (fun t => f t*g t) := by
  obtain ⟨σ,i,p,rfl⟩ := a
  obtain ⟨τ,j,q,rfl⟩ := b
  have m : IsFiniteMeasure (σ ∗ τ) := by unfold Measure.conv;infer_instance
  have h : ∀ᵐ x ∂σ ∗ τ, 0 < x := by
    rw [Measure.conv,ae_map_iff (by fun_prop) measurableSet_Ioi]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae p,
      Measure.quasiMeasurePreserving_snd.ae q] with x r s
    exact add_pos r s
  refine ⟨_,m,h,?_⟩
  funext t
  rw [line,line,line,integral_conv (lineI6 h t)]
  simp_rw [neg_add,add_mul,Real.exp_add,integral_const_mul,integral_mul_const]

theorem specAdd6 (a : Spectral f) (b : Spectral g) : Spectral (fun t => f t+g t) := by
  obtain ⟨σ,i,p,rfl⟩ := a
  obtain ⟨τ,j,q,rfl⟩ := b
  exact ⟨σ+τ,by infer_instance,ae_add_measure_iff.mpr ⟨p,q⟩,funext fun t =>
    (integral_add_measure (lineI6 p t) (lineI6 q t)).symm⟩

theorem specScale6 (a : Spectral f) (b : 0 ≤ s) : Spectral (fun t => s*f t) := by
  obtain ⟨σ,i,p,rfl⟩ := a
  refine ⟨ENNReal.ofReal s • σ,⟨by rw [Measure.smul_apply,smul_eq_mul];exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩, Measure.smul_absolutelyContinuous.ae_le p,?_⟩
  funext t
  rw [line,line,integral_smul_measure,ENNReal.toReal_ofReal b,smul_eq_mul]

theorem specPow6 (a : Spectral f) (n : ℕ) (h : 0 < n) : Spectral (fun t => f t^n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases j : n = 0
    · simpa [j] using a
    simpa only [pow_succ] using specMul6 (ih (by omega)) a

theorem specN6 {ι : Type*} (I : Finset ι) (c : ι → ℝ) (j : ι → ℕ) (a : Spectral f)
    (hc : ∀ i ∈ I, 0 ≤ c i) (hj : ∀ i ∈ I, 2 ≤ j i) :
    Spectral (fun t => ∑ i ∈ I, c i * f t ^ j i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨0,by infer_instance,by simp,?_⟩
    simp [line,funext_iff]
  | @insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    simp only [Finset.forall_mem_insert] at hc hj
    exact specAdd6 (specScale6 (specPow6 a _ (lt_of_lt_of_le (by decide : 0 < 2) hj.1)) hc.1)
      (ih hc.2 hj.2)

end Marked
end
end

/-! Normalize -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {σ τ μ : Measure ℝ} {r s t ε : ℝ} {z : ℂ}

def stat6 (μ : Measure ℝ) := μ.withDensity (fun w => ENNReal.ofReal (2/w))

theorem stat6pos (p : ∀ᵐ w ∂μ, 0 < w) : ∀ᵐ w ∂stat6 μ, 0 < w :=
  withDensity_absolutelyContinuous _ _ |>.ae_le p

theorem stat6real (p : ∀ᵐ w ∂μ, 0 < w) (s : ℝ) :
    stieltjes (stat6 μ) s = axis μ s := by
  rw [stieltjes,stat6,axis,integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [p] with w h
  rw [smul_eq_mul,ENNReal.toReal_ofReal (by positivity)]
  field_simp

theorem stat6complex (p : ∀ᵐ w ∂μ, 0 < w) (z : ℂ) :
    cs (stat6 μ) z = Passive.response μ z := by
  rw [cs,stat6,Passive.response,integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [p] with w h
  rw [Complex.real_smul,ENNReal.toReal_ofReal (by positivity),Passive.kernel,←mul_div_assoc]
  have : (w:ℂ) ≠ 0 := by exact_mod_cast h.ne'
  push_cast;field_simp

theorem stat6axis [IsFiniteMeasure μ] (p : ∀ᵐ w ∂μ, 0 < w) (i : Integrable (line μ)) :
    IsFiniteMeasure (stat6 μ) ∧ mass (stat6 μ) = ∫ t, line μ t ∧
    ∀ s, stieltjes (stat6 μ) s = mc (dm (line μ)) s := by
  have q := spectral_integral p i
  have j : IsFiniteMeasure (stat6 μ) := isFiniteMeasure_withDensity_ofReal q.1.hasFiniteIntegral
  have h (s) : stieltjes (stat6 μ) s = mc (dm (line μ)) s := by
    rw [stat6real p,mc,dm_int (spectral_basic ⟨μ,by infer_instance,p,rfl⟩).1 (line_nn _),q.2.2]
  exact ⟨j,by rw [←static6 (stat6pos p),h,cosBath6 ⟨μ,by infer_instance,p,rfl⟩],h⟩

theorem specStat6 {f : ℝ → ℝ} (p : Spectral f) (i : Integrable f) :
    ∃ τ : Measure ℝ, IsFiniteMeasure τ ∧ (∀ᵐ w ∂τ, 0 < w) ∧ mass τ = ∫ t, f t ∧
    ∀ s, stieltjes τ s = mc (dm f) s := by
  obtain ⟨μ,fi,q,rfl⟩ := p
  exact ⟨_,(stat6axis q i).1,stat6pos q,(stat6axis q i).2⟩

end Marked
end
end

/-! MakeSlow -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {H : Type} {G : H → ℝ → ℝ} {σ τ : H → Measure ℝ}
    [∀ i, IsFiniteMeasure (σ i)] [∀ i, IsFiniteMeasure (τ i)]
    {K R N : ℝ → ℝ} {U : ℝ}

theorem slowLink6 {k r n x : ℝ} (a : 0 ≤ r) (b : 0 ≤ n) (d : 0 ≤ x) (e : k = r+n) :
    x/(1+k*x) / (1-x/(1+k*x)*n) = x/(1+r*x) := by
  subst k
  rw [show 1-x/(1+(r+n)*x)*n = (1+r*x)/(1+(r+n)*x) by field_simp;ring]
  field_simp

theorem mcNonneg6 {f : ℝ → ℝ} (p : Spectral f) (i : Integrable f) (s : ℝ) : 0 ≤ mc (dm f) s :=
  (axis_sign p i s).elim (fun v => v.1.ge) le_of_lt

theorem mcPlus6 {f g h : ℝ → ℝ} (a : Spectral f) (b : Spectral g) (c : Spectral h)
    (i : Integrable g) (j : Integrable h) (e : ∀ t, f t = g t+h t) (s : ℝ) :
    mc (dm f) s = mc (dm g) s + mc (dm h) s := by
  rw [mc,mc,mc,dm_int (spectral_basic a).1 (spectral_basic a).2,
      dm_int (spectral_basic b).1 (spectral_basic b).2,
      dm_int (spectral_basic c).1 (spectral_basic c).2]
  have u : ∀ t, ‖Real.cos (s*t)‖ ≤ 1 :=
    fun t => by rw [Real.norm_eq_abs];exact Real.abs_cos_le_one _
  simp_rw [e,mul_add]
  rw [integral_add (i.bdd_mul (by fun_prop) (ae_of_all _ u))
    (j.bdd_mul (by fun_prop) (ae_of_all _ u))]

theorem slowConstruct6 (sg : ∀ i, Spectral (G i)) (gi : ∀ i, Integrable (G i))
    (sk : Spectral K) (ki : Integrable K) (sr : Spectral R) (ri : Integrable R)
    (sn : Spectral N) (ni : Integrable N) (q : ∀ t, K t = R t+N t)
    (hp : Removal G K σ) :
    ∃ τ : H → Measure ℝ, (∀ i, IsFiniteMeasure (τ i)) ∧ Removal G R τ := by
  obtain ⟨ρ,fin,p,e,l⟩ := specStat6 sn ni
  have m (i) : mass (σ i) * mass ρ < 1 := by
    have h : 0 ≤ ∫ t, G i t := integral_nonneg (spectral_basic (sg i)).2
    have k : 0 ≤ ∫ t, K t := integral_nonneg (spectral_basic sk).2
    have v : (∫ t, N t) ≤ ∫ t, K t := integral_mono ni ki (fun t => by
      rw [q]; exact le_add_of_nonneg_left ((spectral_basic sr).2 _))
    rw [staticRemoval6 sk (sg i) (hp i).1 (hp i).2,e,div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    nlinarith
  choose τ fi u y using fun i => st6eq (hp i).1 p (m i)
  refine ⟨τ,fi,fun i => ⟨u i,fun s => ?_⟩⟩
  rw [y,l,(hp i).2]
  exact slowLink6 (mcNonneg6 sr ri s) (mcNonneg6 sn ni s) (mcNonneg6 (sg i) (gi i) s)
    (mcPlus6 sk sr sn ri ni q s)

end Marked
end
end


#check Marked.lineI6
#print axioms Marked.lineI6
#check Marked.specMul6
#print axioms Marked.specMul6
#check Marked.specAdd6
#print axioms Marked.specAdd6
#check Marked.specScale6
#print axioms Marked.specScale6
#check Marked.specPow6
#print axioms Marked.specPow6
#check Marked.specN6
#print axioms Marked.specN6
#check Marked.stat6pos
#print axioms Marked.stat6pos
#check Marked.stat6real
#print axioms Marked.stat6real
#check Marked.stat6complex
#print axioms Marked.stat6complex
#check Marked.stat6axis
#print axioms Marked.stat6axis
#check Marked.specStat6
#print axioms Marked.specStat6
#check Marked.slowLink6
#print axioms Marked.slowLink6
#check Marked.mcNonneg6
#print axioms Marked.mcNonneg6
#check Marked.mcPlus6
#print axioms Marked.mcPlus6
#check Marked.slowConstruct6
#print axioms Marked.slowConstruct6
