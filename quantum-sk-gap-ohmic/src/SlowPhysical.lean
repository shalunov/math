module
public import SlowInverse


/-! Slopes -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {H : Type} {G : H → ℝ → ℝ} {σ τ : H → Measure ℝ}
    [∀ i, IsFiniteMeasure (σ i)] [∀ i, IsFiniteMeasure (τ i)]
    {K R N : ℝ → ℝ} {U : ℝ}

theorem shiftSlope6 (sg : ∀ i, Spectral (G i)) (gi : ∀ i, Integrable (G i))
    (sk : Spectral K) (sr : Spectral R) (ri : Integrable R)
    (sn : Spectral N) (ni : Integrable N) (q : ∀ t, K t = R t+N t)
    (hp : Removal G K σ) (hl : Removal G R τ)
    (a : ∀ i, HasMoment 2 (proper (σ i))) (b : ∀ i, HasMoment 2 (proper (τ i)))
    (e : HasMoment 2 (dm N)) (i : H) (v : 0 < susc G i) :
    slope (proper (τ i)) = slope (proper (σ i)) + half (dm N) := by
  have h : 0 < ∫ t, G i t := v
  have j : 0 ≤ ∫ t, K t := integral_nonneg (spectral_basic sk).2
  have w : 0 ≤ ∫ t, R t := integral_nonneg (spectral_basic sr).2
  have := (proper_data (hp i).1).1
  have := (proper_data (hl i).1).1
  have := dm_finite ni (spectral_basic sn).2
  have m : 0 < mass (proper (σ i)) := by
    rw [properMass6 (hp i).1,staticRemoval6 sk (sg i) (hp i).1 (hp i).2];positivity
  have l : 0 < mass (proper (τ i)) := by
    rw [properMass6 (hl i).1,staticRemoval6 sr (sg i) (hl i).1 (hl i).2];positivity
  apply tendsto_nhds_unique (jump_limit (b i) l)
  apply ((jump_limit (a i) m).add (dec_limit e)).congr
  intro s
  rw [shiftExact6 sk sr ri (sg i) (gi i) h (spectral_basic sn).2 (spectral_basic sn).1
    ni q (hp i).1 (hl i).1 (hp i).2 (hl i).2]
  ring

theorem slopeValue6 {σ : Measure ℝ} [IsFiniteMeasure σ] {u k y : ℝ} (n : 0 ≤ u) (h : 0 ≤ k)
    (p : ∀ᵐ w ∂σ, 0 < w) (i : HasMoment 2 (proper σ)) (e : mass σ = u/(1+k*u))
    (v : 0 < u → slope (proper σ) = y) :
    (1+k*u)^2 * T6 σ = u^2*y := by
  rw [diffT6 p i]
  rcases n.eq_or_lt with l|l
  · subst u
    have a : mass (proper σ) = 0 := by rw [properMass6 p,e];simp
    have := (proper_data p).1
    rw [mass6,measureReal_def,ENNReal.toReal_eq_zero_iff] at a
    have b := Measure.measure_univ_eq_zero.mp (a.resolve_right (measure_ne_top _ _))
    simp [half,b]
  rw [←v l,Transfer.slope,properMass6 p,e];field_simp

theorem halfBound6 {σ : Measure ℝ} (a : 0 ≤ U) (h : moment 2 σ ≤ U) : half σ ≤ U := by
  simp only [moment,Real.rpow_two,sq_abs] at h
  unfold half;linarith

end Marked
end
end

/-! Base -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {H : Type} [MeasurableSpace H] {ν : Measure H} [IsProbabilityMeasure ν]
  {μ : Measure ℝ} [IsFiniteMeasure μ] {Γ α B U : ℝ}
  {G : H → ℝ → ℝ} {N K : ℝ → ℝ}
  {σ τ γ : H → Measure ℝ} [∀ i, IsFiniteMeasure (σ i)] [∀ i, IsFiniteMeasure (τ i)]
  [∀ i, IsFiniteMeasure (γ i)]

def fb6 (μ : Measure ℝ) (α : ℝ) (t : ℝ) := α*line μ t

structure Base6 (μ : Measure ℝ) (ν : Measure H) (G : H → ℝ → ℝ) (K N : ℝ → ℝ)
    (σ : H → Measure ℝ) (α U : ℝ) : Prop where
  a : Inelastic μ
  gs : ∀ i, Spectral (G i)
  sk : Spectral K
  ki : Integrable K
  sn : Spectral N
  bath : Bath μ α N K
  stat : Transfer.Stationary μ ν (susc G) K G (fun i => proper (σ i))
  st : Static μ ν (susc G) U
  u : ∀ i, susc G i ≤ U
  full : Removal G K σ

theorem basePhys6
    {ι : Type} (I : Finset ι) (c : ι → ℝ) (j : ι → ℕ)
    (hc : ∀ i ∈ I, 0 ≤ c i) (hj : ∀ i ∈ I, 2 ≤ j i)
    (hn : ∀ t, N t = ∑ i ∈ I, c i * line μ t ^ j i)
    (hk : ∀ t, K t = α * line μ t + N t) (hα : 0 ≤ α)
    (a : Inelastic μ)
    (mean : ∀ t, (∫ i, G i t ∂ν) = line μ t)
    (gi : ∀ i, Spectral (G i)) (sk : Spectral K) (ki : Integrable K)
    (ha : 0 < Γ) (kg : (∫ t, K t) < Γ)
    (rem : Removal G K σ)
    (bias : H → ℝ)
    (b : Measurable bias) (u : ∀ i, TelegraphP Γ (bias i) K (G i)) :
    Base6 μ ν G K N σ α (Γ-(∫ t, K t))⁻¹ := by
  have joint := readBias b (fun i => recedingLaw (physicalOpen proofGridP ha sk ki kg (u i)) (gi i))
  obtain ⟨stat,v⟩ := construct_stationary joint mean gi sk ki ha kg
    (fun i => (localFromDLR ha sk ki kg (gi i) (u i)).freeBound) rem
  have st := (make_static stat (inv_nonneg.mpr (sub_nonneg.mpr kg.le)) (ae_of_all _ v)).1
  have sn : Spectral N := by
    rw [funext hn]
    exact specN6 I c j ⟨μ,by infer_instance,a.positive,rfl⟩ hc hj
  exact ⟨a,gi,sk,ki,sn,poly_bath a st.time hα I c j hc hj hn hk,stat,st,v,rem⟩

variable (d : Base6 μ ν G K N σ α U)
include d
omit [IsProbabilityMeasure ν] [∀ i, IsFiniteMeasure (σ i)] in
theorem fbSpec6 : Spectral (fb6 μ α) :=
  specScale6 ⟨μ,by infer_instance,d.a.positive,rfl⟩ d.bath.ha
omit [IsProbabilityMeasure ν] [∀ i, IsFiniteMeasure (σ i)] [IsFiniteMeasure μ] in
theorem fbInt6 : Integrable (fb6 μ α) := d.st.time.const_mul α
omit [IsProbabilityMeasure ν] [∀ i, IsFiniteMeasure (σ i)] [IsFiniteMeasure μ] in
theorem gNN6 (i : H) : 0 ≤ susc G i := integral_nonneg (d.stat.nn i)
omit [IsProbabilityMeasure ν] in
theorem slowExists6 : ∃ τ : H → Measure ℝ, (∀ i, IsFiniteMeasure (τ i)) ∧ Removal G (fb6 μ α) τ :=
  slowConstruct6 d.gs d.stat.gi d.sk d.ki (fbSpec6 d) (fbInt6 d) d.sn d.bath.ni d.bath.split d.full
omit [IsProbabilityMeasure ν] [∀ i, IsFiniteMeasure (σ i)] in
theorem retained6 (hB : 0 < B) (l : Tendsto (fun s => loss μ s/s) (𝓝[>] 0) (𝓝 B)) :
    HasMoment 2 (dm N) ∧ HasMoment (5/2) (dm N) := by
  have a := d.a
  have j := (spectral_integral a.positive d.st.time).1
  have y := decay_from_loss a j (q:=1) zero_le_one (show 0 ≤ B+1 by linarith) (by
    filter_upwards [self_mem_nhdsWithin,l.eventually (gt_mem_nhds (lt_add_one B))] with s hs z
    rw [Real.rpow_one];exact (div_lt_iff₀ (show 0 < s from hs)).mp z |>.le)
  have f := (bath_decay d.bath a y).2
  exact ⟨decay_moment d.bath.nm d.bath.nn f (by norm_num) (by norm_num),
    decay_moment d.bath.nm d.bath.nn f (by norm_num) (by norm_num)⟩

end Marked
end
end

/-! Physical -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {H : Type} [MeasurableSpace H] {ν : Measure H} [IsProbabilityMeasure ν]
  {μ : Measure ℝ} [IsFiniteMeasure μ] {Γ α B U : ℝ}
  {G : H → ℝ → ℝ} {N K : ℝ → ℝ}
  {σ τ γ : H → Measure ℝ} [∀ i, IsFiniteMeasure (σ i)] [∀ i, IsFiniteMeasure (τ i)]
  [∀ i, IsFiniteMeasure (γ i)]

def chi6 (μ : Measure ℝ) := ∫ t, line μ t
def gain6 (α χ u : ℝ) := 1+α*χ*u
structure Slow6 (G : H → ℝ → ℝ) (K N : ℝ → ℝ) (μ : Measure ℝ) (α U : ℝ)
    (σ τ : H → Measure ℝ) : Prop where
  rem : Removal G (fb6 μ α) τ
  renew : ∀ i, proper (τ i) = proper (σ i) + proper (σ i) ∗ (dm N ∗ proper (τ i))
  margin : let k := ∫ t, K t
           k*U/(1+k*U) < 1 ∧ ∀ i, mass (proper (σ i))*mass (dm N) ≤ k*U/(1+k*U)
  second : UniformMoment (fun i => proper (τ i)) 2
  moment : UniformMoment (fun i => proper (τ i)) (5/2)
  nine : ∃ C : ℝ, ∀ i, Integrable (fun y => (1/y)^(9/4:ℝ)) (squareLaw (τ i)) ∧
    (∫ y, (1/y)^(9/4:ℝ) ∂squareLaw (τ i)) ≤ C
  shift : ∀ i, 0 < susc G i → slope (proper (τ i)) = slope (proper (σ i)) + half (dm N)
  static : ∀ i, mass (τ i) = susc G i / gain6 α (chi6 μ) (susc G i)
  value : ∀ i, gain6 α (chi6 μ) (susc G i)^2 * T6 (τ i) =
    susc G i ^ 2 * (slope (proper (σ i)) + half (dm N))

omit [IsProbabilityMeasure ν] in
theorem assembleSlow6 (d : Base6 μ ν G K N σ α U) (l : Removal G (fb6 μ α) τ)
    (m : UniformMoment (fun i => proper (σ i)) 2)
    (v : UniformMoment (fun i => proper (σ i)) (5/2)) (hB : 0 < B)
    (lim : Tendsto (fun s => loss μ s/s) (𝓝[>] 0) (𝓝 B)) :
    Slow6 G K N μ α U σ τ := by
  obtain ⟨e,t,w,c⟩ := slowFamily6 d.gs d.stat.gi d.sk d.ki (fbSpec6 d) (fbInt6 d)
    d.bath.nn d.bath.ni d.bath.split d.full l d.st.bound d.u
  obtain ⟨y,z⟩ := retained6 d hB lim
  have a := c _ (by norm_num) m y
  have b := c _ (by norm_num) v z
  obtain ⟨_,_,a'⟩ := id a
  obtain ⟨D,_,b'⟩ := id b
  obtain ⟨_,_,m'⟩ := m
  have shift := shiftSlope6 d.gs d.stat.gi d.sk (fbSpec6 d) (fbInt6 d) d.sn d.bath.ni
    d.bath.split d.full l (fun i => (m' i).1) (fun i => (a' i).1) y
  have r (i) : mass (τ i) = susc G i / gain6 α (chi6 μ) (susc G i) := by
    rw [staticRemoval6 (fbSpec6 d) (d.gs i) (l i).1 (l i).2];unfold fb6;rw [integral_const_mul];rfl
  refine ⟨l,e,⟨t,w⟩,a,b,⟨2/Real.exp (-2)*D,fun i => ?_⟩,shift,r,fun i => ?_⟩
  · have g := sqNine6 (l i).1 (b' i).1
    exact ⟨g.1,g.2.trans (mul_le_mul_of_nonneg_left (b' i).2 (by positivity))⟩
  exact slopeValue6 (gNN6 d i) (mul_nonneg d.bath.ha (integral_nonneg (line_nn μ)))
    (l i).1 (a' i).1 (r i) (shift i)

theorem physicalSlow6
    {ι : Type} (I : Finset ι) (c : ι → ℝ) (j : ι → ℕ)
    (hc : ∀ i ∈ I, 0 ≤ c i) (hj : ∀ i ∈ I, 2 ≤ j i)
    (hn : ∀ t, N t = ∑ i ∈ I, c i * line μ t ^ j i)
    (hk : ∀ t, K t = α * line μ t + N t) (hα : 0 ≤ α)
    (a : Inelastic μ)
    (mean : ∀ t, (∫ i, G i t ∂ν) = line μ t)
    (gi : ∀ i, Spectral (G i)) (sk : Spectral K) (ki : Integrable K)
    (ha : 0 < Γ) (kg : (∫ t, K t) < Γ)
    (rem : Removal G K σ)
    (bias : H → ℝ)
    (b : Measurable bias) (u : ∀ i, TelegraphP Γ (bias i) K (G i))
    (r : loading ν (susc G) α = 1) :
    ∃ τ : H → Measure ℝ, (∀ i, IsFiniteMeasure (τ i)) ∧
    Slow6 G K N μ α (Γ-(∫ t, K t))⁻¹ σ τ := by
  have d := basePhys6 I c j hc hj hn hk hα a mean gi sk ki ha kg rem bias b u
  obtain ⟨τ,i,l⟩ := slowExists6 d
  obtain ⟨m,v,_,_,_,_,_,p,_,y⟩ := physicalCoefficient I c j hc hj hn hk hα a mean gi sk ki ha kg rem bias b u r
  exact ⟨τ,i,assembleSlow6 d l m v p y⟩

end Marked
end
end

#print Marked.Base6
#print Marked.Slow6
#check Marked.shiftSlope6
#print axioms Marked.shiftSlope6
#check Marked.slopeValue6
#print axioms Marked.slopeValue6
#check Marked.halfBound6
#print axioms Marked.halfBound6
#check Marked.basePhys6
#print axioms Marked.basePhys6
#check Marked.fbSpec6
#print axioms Marked.fbSpec6
#check Marked.fbInt6
#print axioms Marked.fbInt6
#check Marked.gNN6
#print axioms Marked.gNN6
#check Marked.slowExists6
#print axioms Marked.slowExists6
#check Marked.retained6
#print axioms Marked.retained6
#check Marked.assembleSlow6
#print axioms Marked.assembleSlow6
#check Marked.physicalSlow6
#print axioms Marked.physicalSlow6
