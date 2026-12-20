module
public import ResolvedDensity


/-! InMeasure -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {μ σ : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure σ]
  {η x r L l B : ℝ} {A : Set ℝ}

def bdy6 (μ : Measure ℝ) (ε η : ℕ → ℝ) (n : ℕ) (x : ℝ) :=
  delta6 μ (at6 ε η n x)/ε n

omit [IsFiniteMeasure μ] in
theorem bdyMeas6 {ε η : ℕ → ℝ} (h : Below6 (Passive.response μ) (chi6 μ))
    (s : Approach6 ε η) (n : ℕ) (u : 0 < l) :
    AEStronglyMeasurable (bdy6 μ ε η n) (volume.restrict (Set.Ioc l L)) := by
  apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioc
  intro x hx
  have b : quad6 ((ε n:ℂ)*rect6 (η n) x) := ⟨rayPos6 (s.ht n) (s.ep n),by
    simp [rect6, mul_pos (s.ep n) (u.trans hx.1)]⟩
  have w : ContinuousAt (fun y => (ε n:ℂ)*rect6 (η n) y) x := by simp_rw [rect6eq];fun_prop
  apply ContinuousAt.continuousWithinAt
  exact (((h.diff _ b).continuousAt.comp (f:=fun y => (ε n:ℂ)*rect6 (η n) y) w).const_sub (chi6 μ:ℂ) |>.div_const (ε n:ℂ))

omit [IsFiniteMeasure μ] in
theorem localMeasure6 {ε η : ℕ → ℝ} (h : Below6 (Passive.response μ) (chi6 μ))
    (q : Local6 μ B) (s : Approach6 ε η) (u : 0 < l) (v : l ≤ L) :
    TendstoInMeasure (volume.restrict (Set.Ioc l L)) (bdy6 μ ε η) atTop
      (fun x => (↑(B*x):ℂ)*Complex.I) := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro δ d
  rw [Metric.tendsto_nhds]
  intro c b
  by_contra! e
  choose g a j using frequently_atTop.mp e
  have y := tendsto_atTop_mono a tendsto_id
  have w : Approach6 (ε ∘ g) (η ∘ g) :=
    ⟨fun _ => s.ep _,fun _ => s.ht _,fun _ => s.cap _,s.small.comp y,s.flat.comp y⟩
  obtain ⟨φ,m,p⟩ := q l L u v _ _ w
  have k := tendstoInMeasure_of_tendsto_ae (f:=bdy6 μ ((ε ∘ g) ∘ φ) ((η ∘ g) ∘ φ))
    (fun n => bdyMeas6 h (approachSub6 w m) n u (L:=L)) (g:=fun x => (↑(B*x):ℂ)*Complex.I) p
  obtain ⟨n,t⟩ := (Metric.tendsto_nhds.mp (tendstoInMeasure_iff_measureReal_norm.mp k δ d) c b).exists
  exact (j (φ n)).not_gt t

end Marked
end
end

/-! Main -/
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

theorem passive_gap_ohmic_dichotomy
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
    loading ν (susc G) α ≤ 1 ∧ μ {0} = 0 ∧
    (Gap μ ↔ ExpMoment μ) ∧
    (loading ν (susc G) α < 1 → Gap μ ∧ ExpMoment μ) ∧
    (0 < α →
      μ ≤ ENNReal.ofReal (1/(Real.pi * Real.sqrt α)) • (volume : Measure ℝ) ∧
      μ ≪ volume ∧ volume.withDensity (μ.rnDeriv volume) = μ ∧
      (∀ᵐ w ∂volume, rho6 μ w ≤ 1/(Real.pi * Real.sqrt α)) ∧
      (∀ w : ℝ, μ {w} = 0) ∧
      (∀ z : ℂ, 0 < z.im → ‖Passive.response μ z‖ ≤ 1/Real.sqrt α)) ∧
    (loading ν (susc G) α = 1 →
      let A := fun i => slope (proper (σ i))
      let N₂ := half (dm N)
      let B := Passive.coefficient ν (susc G) A N₂ α
      0 < α ∧
      UniformMoment (fun i => proper (σ i)) 2 ∧
      UniformMoment (fun i => proper (σ i)) (5/2) ∧
      (∀ i, 0 < susc G i →
        0 < A i ∧
        Tendsto (fun s => ((stieltjes (σ i) s)⁻¹ - (stieltjes (σ i) 0)⁻¹)/s^2)
          (𝓝[>] 0) (𝓝 (A i)) ∧
        A i = (∫ t, t^2 ∂proper (σ i))/(2*(stieltjes (σ i) 0)^2)) ∧
      Integrable (fun t => t^2*N t) ∧ N₂ = (∫ t, t^2*N t)/2 ∧
      Integrable (fun i => susc G i ^ 2 * (A i + N₂)) ν ∧
      0 < α^2 * (∫ i, susc G i ^ 3 ∂ν) ∧
      0 < B ∧ B^2 = (∫ i, susc G i ^ 2 * (A i + N₂) ∂ν)/(α^2 * ∫ i, susc G i ^ 3 ∂ν) ∧
      Tendsto (fun s => (chi6 μ - axis μ s)/s) (𝓝[>] 0) (𝓝 B) ∧
      Tendsto (fun s => μ.real (Set.Ioc 0 s)/s^2) (𝓝[>] 0) (𝓝 (B/(2*Real.pi))) ∧
      Tendsto (fun t => t^2 * line μ t) atTop (𝓝 (B/Real.pi)) ∧
      (∀ ε η : ℕ → ℝ, Approach6 ε η → ∀ l L : ℝ, 0 < l → l ≤ L →
        TendstoInMeasure (volume.restrict (Set.Ioc l L)) (bdy6 μ ε η) atTop
          (fun x => (↑(B*x):ℂ)*Complex.I)) ∧
      ∀ L : ℝ, 0 < L → Tendsto
        (fun ε => ∫ x in Set.Icc 0 L, |rho6 μ (ε*x)/ε - B/Real.pi*x|) (𝓝[>] 0) (𝓝 0)) := by
  have d := basePhys6 I c j hc hj hn hk hα a mean gi sk ki ha kg rem bias b u
  obtain ⟨γ,fg,g⟩ := makeCond6 d
  obtain ⟨τ,ft,l⟩ := slowExists6 d
  have ch := physicalChannel6 d g l
  obtain ⟨le,zero,stable,cap,crit⟩ := physicalBranches I c j hc hj hn hk hα a mean gi sk ki ha kg rem
    (fun _ => ch) bias b u
  refine ⟨le,zero,gap_iff a,stable,fun p => ?_,fun r => ?_⟩
  · obtain ⟨q,m,ac,s,v,z⟩ := cap p
    refine ⟨m,ac,s,?_,z,fun x h => (q x h).2⟩
    filter_upwards [v] with w h
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal (by positivity))
  obtain ⟨m,v,x,y,n,i,p,h,e,w⟩ := physicalCoefficient I c j hc hj hn hk hα a mean gi sk ki ha kg rem bias b u r
  have positive : 0 < α := hα.lt_of_ne fun t => by rw [←t] at p;norm_num at p
  obtain ⟨_,_,cum,time⟩ := crit r
  have j := assembleSlow6 d l m v h w
  have seq : Local6 μ (Passive.coefficient ν (susc G) (fun i => slope (proper (σ i))) (half (dm N)) α) :=
    fun _ _ s t => resolvedSeq6 d g j r p h e s t
  refine ⟨positive,m,v,x,y,n,i,p,h,e,?_,cum,time,fun _ _ f _ _ s t => localMeasure6
    (belowS6 d) seq f s t,resolvedL1_6 (cap positive).2.2.1 h seq cum⟩
  rw [chi6,(spectral_integral a.positive d.st.time).2.1]
  exact w

end Marked
end
end


#check Marked.bdyMeas6
#print axioms Marked.bdyMeas6
#check Marked.localMeasure6
#print axioms Marked.localMeasure6
#check Marked.passive_gap_ohmic_dichotomy
#print axioms Marked.passive_gap_ohmic_dichotomy
