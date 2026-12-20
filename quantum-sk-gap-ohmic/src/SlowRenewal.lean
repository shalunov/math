module
public import SlowMoment


/-! Renew -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {K N G R : ℝ → ℝ} {σ τ μ : Measure ℝ} {α : ℝ}

theorem charDifference6 (h : Spectral K) (i : Integrable K) (u : Spectral R) (v : Integrable R)
    (n : ∀ t, 0 ≤ N t) (e : Integrable N) (q : ∀ t, K t = R t+N t)
    (s : ℝ) : charFun (dm N) s = ((mc (dm K) s - mc (dm R) s : ℝ) : ℂ) := by
  obtain ⟨km,kn⟩ := spectral_basic h
  obtain ⟨rm,rn⟩ := spectral_basic u
  have w : dm K = dm R + dm N := by
    ext E f
    rw [dm,dm,dm,Measure.add_apply,withDensity_apply _ f,withDensity_apply _ f,
      withDensity_apply _ f]
    simp_rw [q,ENNReal.ofReal_add (rn _) (n _)]
    exact lintegral_add_left rm.ennreal_ofReal _
  have := dm_finite i kn
  have := dm_finite v rn
  have := dm_finite e n
  rw [Complex.ofReal_sub,← char_even s (spectral_sine h km kn s),
    ← char_even s (spectral_sine u rm rn s),w,char_add,add_sub_cancel_left]

theorem link6 {k l x : ℝ} (a : 0 ≤ k) (b : 0 ≤ l) (c : 0 ≤ x) :
    x/(1+l*x) = x/(1+k*x) + x/(1+k*x)*((k-l)*(x/(1+l*x))) := by
  field_simp
  ring

theorem slowRenewal [IsFiniteMeasure σ] [IsFiniteMeasure τ]
    (sk : Spectral K) (ki : Integrable K) (sr : Spectral R) (ri : Integrable R)
    (sg : Spectral G) (gi : Integrable G)
    (n : ∀ t, 0 ≤ N t) (e : Integrable N) (q : ∀ t, K t = R t+N t)
    (p : ∀ᵐ w ∂σ, 0 < w) (l : ∀ᵐ w ∂τ, 0 < w)
    (x : ∀ s, stieltjes σ s = mc (dm G) s / (1+mc (dm K) s*mc (dm G) s))
    (y : ∀ s, stieltjes τ s = mc (dm G) s / (1+mc (dm R) s*mc (dm G) s)) :
    proper τ = proper σ + proper σ ∗ (dm N ∗ proper τ) := by
  obtain ⟨fp,sp,cp⟩ := proper_data p
  obtain ⟨fl,sl,cl⟩ := proper_data l
  have := dm_finite e n
  have : IsFiniteMeasure (dm N ∗ proper τ) := by unfold Measure.conv;infer_instance
  have : IsFiniteMeasure (proper σ ∗ (dm N ∗ proper τ)) := by unfold Measure.conv;infer_instance
  apply Measure.ext_of_charFun
  funext s
  rw [char_add,charFun_conv,charFun_conv,char_even _ (sp s),char_even _ (sl s),
      charDifference6 sk ki sr ri n e q,cp,cl,x,y,
      ← Complex.ofReal_mul,← Complex.ofReal_mul,← Complex.ofReal_add]
  exact congrArg Complex.ofReal (link6 ((axis_sign sk ki s).elim (fun v => v.1.ge) le_of_lt)
    ((axis_sign sr ri s).elim (fun v => v.1.ge) le_of_lt)
    ((axis_sign sg gi s).elim (fun v => v.1.ge) le_of_lt))

theorem static6 [IsFiniteMeasure σ] (a : ∀ᵐ w ∂σ, 0 < w) :
    stieltjes σ 0 = mass σ := by
  apply integral_congr_ae
  filter_upwards [a] with w e
  simp [e.ne']

theorem properMass6 [IsFiniteMeasure σ] (a : ∀ᵐ w ∂σ, 0 < w) :
    mass (proper σ) = mass σ := by
  have k := (proper_data a).2.2 0
  simpa [mass,mc,static6 a] using k

end Marked
end
end

/-! First -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {K N G R : ℝ → ℝ} {σ τ μ : Measure ℝ} {α : ℝ}

theorem cosBath6 (a : Spectral K) :
    mc (dm K) 0 = ∫ t, K t := by
  rw [mc,dm_int (spectral_basic a).1 (spectral_basic a).2];simp

theorem staticRemoval6 [IsFiniteMeasure σ] (a : Spectral K)
    (e : Spectral G) (p : ∀ᵐ w ∂σ, 0 < w)
    (x : ∀ s, stieltjes σ s = mc (dm G) s / (1+mc (dm K) s*mc (dm G) s)) :
    mass σ = (∫ t, G t)/(1+(∫ t, K t)*(∫ t, G t)) := by
  rw [← static6 p,x,cosBath6 a,cosBath6 e]

theorem shiftExact6 [IsFiniteMeasure σ] [IsFiniteMeasure τ]
    (sk : Spectral K) (sr : Spectral R) (ri : Integrable R)
    (sg : Spectral G) (gi : Integrable G) (a : 0 < ∫ t, G t)
    (n : ∀ t, 0 ≤ N t) (m : Measurable N) (e : Integrable N) (q : ∀ t, K t = R t+N t)
    (p : ∀ᵐ w ∂σ, 0 < w) (l : ∀ᵐ w ∂τ, 0 < w)
    (x : ∀ s, stieltjes σ s = mc (dm G) s / (1+mc (dm K) s*mc (dm G) s))
    (y : ∀ s, stieltjes τ s = mc (dm G) s / (1+mc (dm R) s*mc (dm G) s))
    (s : ℝ) :
    jump (proper τ) s = dec (dm N) s + jump (proper σ) s := by
  have h (s : ℝ) : (stieltjes τ s)⁻¹ = (stieltjes σ s)⁻¹ - mc (dm N) s := by
    have j : mc (dm K) s = mc (dm R) s + mc (dm N) s := by
      rw [mc,mc,mc,dm_int (spectral_basic sk).1 (spectral_basic sk).2,
        dm_int (spectral_basic sr).1 (spectral_basic sr).2,dm_int m n]
      have u : ∀ t, ‖Real.cos (s*t)‖ ≤ 1 :=
        fun t => by rw [Real.norm_eq_abs];exact Real.abs_cos_le_one _
      simp_rw [q,mul_add]
      rw [integral_add (ri.bdd_mul (by fun_prop) (ae_of_all _ u))
        (e.bdd_mul (by fun_prop) (ae_of_all _ u))]
    have g : 0 < mc (dm G) s :=
      (axis_sign sg gi s).elim (fun v => (a.ne' v.2).elim) id
    rw [y,x,inv_div,inv_div,j]
    field_simp
    ring
  have t : mc (dm N) 0 = mass (dm N) := by simp [mc,mass]
  have b := h 0
  rw [t,static6 p,static6 l] at b
  rw [jump,jump,dec,(proper_data l).2.2,(proper_data p).2.2,properMass6 p,properMass6 l,h,b]
  ring

theorem massFrac6 {k x U : ℝ} (k0 : 0 ≤ k) (x0 : 0 ≤ x) (u : x ≤ U) :
    x/(1+k*x) ≤ U/(1+k*U) := by
  have := x0.trans u
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

end Marked
end
end

/-! SlowFamily -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {H : Type} {G : H → ℝ → ℝ} {σ τ : H → Measure ℝ}
    [∀ i, IsFiniteMeasure (σ i)] [∀ i, IsFiniteMeasure (τ i)]
    {K R N : ℝ → ℝ} {U : ℝ}

theorem slowFraction6 (sg : ∀ i, Spectral (G i)) (sk : Spectral K)
    (hp : Removal G K σ) (u : ∀ i, susc G i ≤ U) (i : H) :
    mass (proper (σ i)) ≤ U/(1+(∫ t, K t)*U) ∧ mass (proper (σ i)) ≤ U := by
  have a : 0 ≤ ∫ t, K t := integral_nonneg (μ:=volume) (spectral_basic sk).2
  have b : 0 ≤ ∫ t, G i t := integral_nonneg (μ:=volume) (spectral_basic (sg i)).2
  rw [properMass6 (hp i).1,staticRemoval6 sk (sg i) (hp i).1 (hp i).2]
  exact ⟨massFrac6 a b (u i),(div_le_self b (le_add_of_nonneg_right
    (mul_nonneg a b))).trans (u i)⟩

theorem slowFamily6 (sg : ∀ i, Spectral (G i)) (gi : ∀ i, Integrable (G i))
    (sk : Spectral K) (ki : Integrable K) (sr : Spectral R) (ri : Integrable R)
    (n : ∀ t, 0 ≤ N t) (e : Integrable N) (q : ∀ t, K t = R t+N t)
    (hp : Removal G K σ) (hl : Removal G R τ)
    (hu : 0 ≤ U) (u : ∀ i, susc G i ≤ U) :
    let k := ∫ t, K t
    (∀ i, proper (τ i) = proper (σ i) + proper (σ i) ∗ (dm N ∗ proper (τ i))) ∧
    k*U/(1+k*U) < 1 ∧
    (∀ i, mass (proper (σ i)) * mass (dm N) ≤ k*U/(1+k*U)) ∧
    ∀ m : ℝ, 0 ≤ m → UniformMoment (fun i => proper (σ i)) m → HasMoment m (dm N) →
      UniformMoment (fun i => proper (τ i)) m := by
  intro k
  have a : 0 ≤ k := integral_nonneg (spectral_basic sk).2
  have v : mass (dm N) ≤ k := by
    have t : Measurable N := by
      have j : N = fun t => K t - R t := by funext x;rw [q];ring
      rw [j]; exact (spectral_basic sk).1.sub (spectral_basic sr).1
    rw [mass,dm_int t n];simp only [one_mul]
    exact integral_mono e ki (fun t => by rw [q];exact le_add_of_nonneg_left ((spectral_basic sr).2 t))
  have y : k*U/(1+k*U) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have w (i : H) : mass (proper (σ i)) * mass (dm N) ≤ k*U/(1+k*U) := by
    rw [show k*U/(1+k*U) = U/(1+k*U)*k by ring]
    exact mul_le_mul (slowFraction6 sg sk hp u i).1 v (massNN6 _) (by positivity)
  have j (i) := slowRenewal sk ki sr ri (sg i) (gi i) n e q (hp i).1 (hl i).1
    (hp i).2 (hl i).2
  have := dm_finite e n
  exact ⟨j,y,w,fun _ b c d => uniformRenewM (fun i => (proper_data (hp i).1).1)
    (fun i => (proper_data (hl i).1).1) b c d j hu y
    (fun i => (slowFraction6 sg sk hp u i).2) (fun i => (slowFraction6 sg sr hl u i).2) w⟩

end Marked
end
end


#check Marked.charDifference6
#print axioms Marked.charDifference6
#check Marked.link6
#print axioms Marked.link6
#check Marked.slowRenewal
#print axioms Marked.slowRenewal
#check Marked.static6
#print axioms Marked.static6
#check Marked.properMass6
#print axioms Marked.properMass6
#check Marked.cosBath6
#print axioms Marked.cosBath6
#check Marked.staticRemoval6
#print axioms Marked.staticRemoval6
#check Marked.shiftExact6
#print axioms Marked.shiftExact6
#check Marked.massFrac6
#print axioms Marked.massFrac6
#check Marked.slowFraction6
#print axioms Marked.slowFraction6
#check Marked.slowFamily6
#print axioms Marked.slowFamily6
