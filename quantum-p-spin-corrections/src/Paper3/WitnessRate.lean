module

public import Paper3.RowTail
public import Paper3.BallEntropy
@[expose] public section

noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
namespace Paper3.Cut
variable {p n : ℕ} {t : ℝ}
open scoped Classical
local notation "d" => High.dist
variable {k m : ℕ} {D : ℝ}
def exponent (k : ℕ) (D t q : ℝ) :=
  Real.log 2 + k*High.h q - (k+1:ℝ)*t^2/row k D

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem finite_tail {g : Ω → Couplings n p} (hg : MeasurePreserving g μ (disorder n p))
    (ht : 0 ≤ t) (hn : 0 < n) (hm : 2 ≤ m) (hu : 2*(2*(k+1)*m) ≤ n)
    (hl : D*n ≤ 2*(p:ℝ)*(m-1:ℕ)) :
    μ.real {z | ¬narrow (high (g z) t) (k*m)} ≤
      Real.exp (n*exponent k D t ((k*m+1:ℕ)/(n:ℝ))) := by
  let E (f : Fin (k+1) → Spin n) := g ⁻¹' allHigh f p t
  let s := candidates n k m
  have sub : {z | ¬narrow (high (g z) t) (k*m)} ⊆ ⋃ f ∈ s, E f := by
    intro z hz
    obtain ⟨f,hf,ha,_⟩ := selected hm (g:=g z) (k:=k) (t:=t) hz
    exact Set.mem_iUnion₂.mpr ⟨f,hf,ha⟩
  have h (f) (hf : f ∈ s) :
      μ.real (E f) ≤ Real.exp (-(n*(k+1:ℝ)*t^2/row k D)) := by
    unfold E
    rw [hg.measureReal_preimage (all_meas f p t).nullMeasurableSet]
    exact row_tail f ht (row_pos k D) (rows hn hf hu hl)
  refine (measureReal_mono sub (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le s E).trans
    ((sum_le_sum h).trans ?_))
  rw [sum_const,nsmul_eq_mul]
  have hb : 2*(k*m+1) ≤ n := by
    rw [Nat.mul_assoc,Nat.add_mul,one_mul] at hu
    omega
  apply (mul_le_mul_of_nonneg_right (tuple_bound hn hb) (Real.exp_pos _).le).trans_eq
  rw [← Real.exp_add,exponent]
  congr 1; ring

def spacing (D : ℝ) (n p : ℕ) := ⌈D*n/p⌉₊

theorem spacing_limit (hD : 0 < D) (hp : 0 < p) :
    Tendsto (fun n : ℕ => (spacing D n p:ℝ)/n) atTop (𝓝 (D/p)) := by
  have h : Tendsto (fun n : ℕ => (1:ℝ)/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hh := h.const_add (D/p)
  rw [add_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [le_div_iff₀ (by positivity : (0:ℝ)<n),div_mul_eq_mul_div]
    exact Nat.le_ceil _
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [div_le_iff₀ (by positivity : (0:ℝ)<n),add_mul,div_mul_eq_mul_div,
     div_mul_cancel₀ _ (by positivity : (n:ℝ)≠0)]
  exact (Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ D*n/p)).le

theorem radius_limit (k : ℕ) (hD : 0 < D) (hp : 0 < p) :
    Tendsto (fun n : ℕ => ((k*spacing D n p+1:ℕ):ℝ)/n) atTop (𝓝 (k*D/p)) := by
  have h : Tendsto (fun n : ℕ => (1:ℝ)/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hh := ((spacing_limit hD hp).const_mul (k:ℝ)).add h
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,add_div,mul_div_assoc,add_zero] using hh

theorem spacing_lower (hD : 0 < D) (hp : 0 < p) :
    ∀ᶠ n : ℕ in atTop, 2 ≤ spacing D n p ∧ D*n ≤ 2*(p:ℝ)*(spacing D n p-1:ℕ) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2*p/D))] with n hn
  have hb : 2*p ≤ D*(n:ℝ) := by linarith [(div_le_iff₀ hD).mp hn]
  have hc : D*n ≤ (spacing D n p:ℝ)*p :=
    (div_le_iff₀ (by positivity : (0:ℝ)<p)).mp (Nat.le_ceil _)
  have hh : 2 ≤ spacing D n p := by
    have := le_of_mul_le_mul_right (hb.trans hc) (by positivity : (0:ℝ)<p)
    exact_mod_cast this
  refine ⟨hh,?_⟩
  rw [Nat.cast_sub (by omega : 1 ≤ spacing D n p),Nat.cast_one]
  linarith
end Paper3.Cut
