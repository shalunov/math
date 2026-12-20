module

public import SKSlabOccupation18

@[expose] public section


noncomputable section
open Micro Set Filter MeasureTheory
open SK.Next17 SK.PhysicalRenewal.Mehl
open scoped InnerProductSpace lp ENNReal Classical Topology
namespace SK.Slab18
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

variable {J : Type} [Fintype J] {N p q : ℕ} {Ω : J → ℝ}

theorem single_nonneg (hn : 0<N) (hΩ : ∀ j,0<Ω j)
    (U : FiniteBathFock J ≃ₗᵢ[ℝ] FiniteBathSpatial J)
    (g g' : J → ℝ) (site : J → Fin N) (E : Cube N → ℝ)
    (d e : ℕ → {t : ℝ // 0<t}) (x : Cube N) (l : Fin p → Fin N) (r : Fin q → Fin N)
    (h : 0 < orderedClockSum (fun i => (d i : ℝ)) p + orderedClockSum (fun i => (e i : ℝ)) q) :
    0 ≤ singleWord hn hΩ U g g' site E d e x l r := by
  unfold singleWord oneSector
  dsimp only
  rw [r102_two_slab_fixed_occupation_trace]
  apply mul_nonneg (Real.exp_pos _).le
  apply Finset.prod_nonneg
  intro j _
  exact inv_nonneg.mpr (mul_nonneg (by norm_num)
    (Real.sinh_pos_iff.mpr (div_pos (mul_pos (hΩ j) h) (by norm_num))).le)

variable {β s : ℝ}
def bathRead (hn : 0<N) (hs : 0<s) (ht : s<β) (hΩ : ∀ j,0<Ω j)
    (U : FiniteBathFock J ≃ₗᵢ[ℝ] FiniteBathSpatial J)
    (g g' : J → ℝ) (site : J → Fin N) (E : Cube N → ℝ)
    (x : Cube N) (l : Fin p → Fin N) (r : Fin q → Fin N)
    (z : (Fin p → ℝ) × (Fin q → ℝ)) : ℝ :=
  if hu : z.1∈strictAbsoluteCalendar p s then
    if hv : z.2∈strictAbsoluteCalendar q (β-s) then
      singleWord hn hΩ U g g' site E (r102PositiveSlabGaps hs hu)
        (r102PositiveSlabGaps (sub_pos.mpr ht) hv) x l r
    else 0
  else 0

def closedRead (hn : 0<N) (hs : 0<s) (ht : s<β) (hΩ : ∀ j,0<Ω j)
    (U : FiniteBathFock J ≃ₗᵢ[ℝ] FiniteBathSpatial J)
    (g g' : J → ℝ) (site : J → Fin N) (E : Cube N → ℝ)
    (x : Cube N) (l : Fin p → Fin N) (r : Fin q → Fin N)
    (z : (Fin p → ℝ) × (Fin q → ℝ)) : ℝ :=
  if ∀ j,Even (r102LabelHits l j) ↔ Even (r102LabelHits r j) then
    bathRead hn hs ht hΩ U g g' site E x l r z else 0

theorem closed_nonneg (hn : 0<N) (hs : 0<s) (ht : s<β) (hΩ : ∀ j,0<Ω j)
    (U : FiniteBathFock J ≃ₗᵢ[ℝ] FiniteBathSpatial J)
    (g g' : J → ℝ) (site : J → Fin N) (E : Cube N → ℝ)
    (x : Cube N) (l : Fin p → Fin N) (r : Fin q → Fin N)
    (z : (Fin p → ℝ) × (Fin q → ℝ)) :
    0 ≤ closedRead hn hs ht hΩ U g g' site E x l r z := by
  unfold closedRead bathRead
  split
  · split
    · split
      · apply single_nonneg
        rw [r102_positive_slab_clock_total,r102_positive_slab_clock_total,add_sub_cancel]
        exact hs.trans ht
      · exact le_rfl
    · exact le_rfl
  · exact le_rfl

def opWord (hΩ : ∀ j,0<Ω j) (g : J → ℝ) (site : J → Fin N) (E : Cube N → ℝ)
    (l : Fin p → Fin N) (b : ℝ) (z : Fin p → ℝ) :=
  r102IndexedHeatWord
    (fun i => r102OriginalUnperturbedSlabHeat hΩ g site E
      (r102TraceClockExtend (absoluteCalendarGaps p b z) i))
    (r102TraceLabelInsertions r102LabeledSpinFlip l) p

theorem op_cont {Y : Type} [TopologicalSpace Y] (hΩ : ∀ j,0<Ω j)
    (g : J → ℝ) (site : J → Fin N) (E : Cube N → ℝ)
    (l : Fin p → Fin N) (b : ℝ) {z : Y → Fin p → ℝ} (hz : Continuous z)
    {v : Y → R102SpinBath N J} (hv : Continuous v) :
    Continuous (fun y => opWord hΩ g site E l b (z y) (v y)) := by
  let B := r102OriginalUnperturbedSlabBasis Ω g site
  have h := r102_original_unperturbed_slab_energy_floor hΩ g E
  have hz' : Continuous (fun y => absoluteCalendarGaps p b (z y)) :=
    (absoluteCalendarGaps_continuous p).comp ((continuous_const (y:=b)).prodMk hz)
  exact heat_word_cont (r102OriginalUnperturbedSlabHeat hΩ g site E)
    (spectralOrbit_continuous B _ (r102_original_slab_bound_nonneg hΩ g E) h)
    (orbit_local B _ h)
    (fun y => r102TraceClockExtend (absoluteCalendarGaps p b (z y))) (clock_cont _ hz')
    (r102TraceLabelInsertions r102LabeledSpinFlip l) p hv

theorem closed_measurable (hn : 0<N) (hs : 0<s) (ht : s<β) (hΩ : ∀ j,0<Ω j)
    (U : FiniteBathFock J ≃ₗᵢ[ℝ] FiniteBathSpatial J)
    (hU : ∀ z,U (finiteFockCoherent z)=finiteSpatialLp hΩ z)
    (g g' : J → ℝ) (site : J → Fin N) (E : Cube N → ℝ)
    (x : Cube N) (l : Fin p → Fin N) (r : Fin q → Fin N) :
    AEMeasurable (closedRead hn hs ht hΩ U g g' site E x l r)
      (r102TwoSlabAbsoluteMeasure p q β s) := by
  let a := r102CommonSpinOccupationBasis (n:=N) (J:=J)
  let T (i : J → ℕ) (z : (Fin p → ℝ) × (Fin q → ℝ)) :=
    ⟪a (x,i),opWord hΩ g' site E r (β-s) z.2
      (opWord hΩ g site E l s z.1 (a (x,i)))⟫_ℝ
  have hc (i) : Continuous (T i) := continuous_const.inner
    (op_cont hΩ g' site E r (β-s) continuous_snd
      (op_cont hΩ g site E l s continuous_fst continuous_const))
  have hm : Measurable (fun z => ∑' i,T i z) := Measurable.tsum (fun i => (hc i).measurable)
  refine hm.aemeasurable.congr ?_
  filter_upwards [inside p q β s] with z hz
  have elem (i : J → ℕ) := occupation_entry hΩ U hU g g' site E (r102PositiveSlabGaps hs hz.1)
    (r102PositiveSlabGaps (sub_pos.mpr ht) hz.2) (labels hn l) (labels hn r) p q x i
  simp only [applied,labels_on] at elem
  simp only [T,a,opWord,closedRead,bathRead,dif_pos hz.1,dif_pos hz.2,
    gap_clock hs hz.1,gap_clock (sub_pos.mpr ht) hz.2,elem]
  by_cases h : ∀ j,Even (r102LabelHits l j) ↔ Even (r102LabelHits r j)
  · simp only [if_pos h,singleWord]
  · simp only [if_neg h,tsum_zero]

theorem positive_integral {Y : Type} [MeasurableSpace Y] (μ : Measure Y)
    {X A B : Type} [Fintype X] [Fintype A] [Fintype B] {d : ℝ} (hd : 0≤d)
    (V : Y → ℝ) (F : X → A → B → Y → ℝ)
    (h : ∀ z,V z = ∑ x,∑ i,∑ j,F x i j z)
    (hp : ∀ x i j z,0≤F x i j z)
    (hm : ∀ x i j,AEMeasurable (F x i j) μ)
    (hi : Integrable (fun z => d * V z) μ) :
    0≤(∫ z,d * V z ∂μ) ∧
    ENNReal.ofReal (∫ z,d * V z ∂μ) =
    ∑ x,ENNReal.ofReal d * ∑ i,∑ j,∫⁻ z,ENNReal.ofReal (F x i j z) ∂μ := by
  have hf (x i z) : 0≤∑ j,F x i j z := Finset.sum_nonneg fun j _ => hp x i j z
  have hg (x z) : 0≤∑ i,∑ j,F x i j z := Finset.sum_nonneg fun i _ => hf x i z
  have hV (z) : 0≤d * V z := by
    rw [h]
    exact mul_nonneg hd (Finset.sum_nonneg fun x _ => hg x z)
  refine ⟨integral_nonneg hV,?_⟩
  have move (z) : ENNReal.ofReal (d * V z) =
      ENNReal.ofReal d * ∑ x,∑ i,∑ j,ENNReal.ofReal (F x i j z) := by
    rw [ENNReal.ofReal_mul hd,h,ENNReal.ofReal_sum_of_nonneg (fun x _ => hg x z)]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hf x i z)]
    exact Finset.sum_congr rfl fun i _ => ENNReal.ofReal_sum_of_nonneg (fun j _ => hp x i j z)
  let W := fun x i j z => ENNReal.ofReal (F x i j z)
  have m₀ (x i j) : AEMeasurable (W x i j) μ := (hm x i j).ennreal_ofReal
  have m₁ (x i) : AEMeasurable (fun z => ∑ j,W x i j z) μ :=
    Finset.aemeasurable_fun_sum _ fun j _ => m₀ x i j
  have m₂ (x) : AEMeasurable (fun z => ∑ i,∑ j,W x i j z) μ :=
    Finset.aemeasurable_fun_sum _ fun i _ => m₁ x i
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hV)]
  simp_rw [move]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_finsetSum' _ (fun x _ => m₂ x),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [lintegral_finsetSum' _ (fun i _ => m₁ x i)]
  congr 1
  exact Finset.sum_congr rfl fun i _ => lintegral_finsetSum' _ (fun j _ => m₀ x i j)

variable {n m : ℕ}

theorem calendar_order (hn : 0<n) (hs : 0<s) (ht : s<β)
    (G : Sample n) (a w : Fin (m+1) → ℝ) (hw : ∀ i,0<w i)
    (U : FiniteBathFock (Mode n m) ≃ₗᵢ[ℝ] FiniteBathSpatial (Mode n m))
    (c r : ℝ) (p q : ℕ) (z : (Fin p → ℝ) × (Fin q → ℝ)) :
    onCalendar hn hs ht G a w hw U c r p q z =
    ∑ x : Cube n,∑ l : Fin p → Fin n,∑ k : Fin q → Fin n,
      closedRead hn hs ht (rate_pos hw) U (drive n β a w c) (drive n β a w r)
        Prod.fst (energy G) x l k z := by
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s:=Finset.univ (α:=Cube n)) (t:=Finset.univ (α:=Fin q → Fin n))]
  unfold onCalendar closedRead bathRead
  split
  · split
    · rfl
    · simp
  · simp

def massRead (hn : 0<n) (hs : 0<s) (ht : s<β)
    (G : Sample n) (a w : Fin (m+1) → ℝ) (hw : ∀ i,0<w i)
    (U : FiniteBathFock (Mode n m) ≃ₗᵢ[ℝ] FiniteBathSpatial (Mode n m))
    (c r : ℝ) (x : Cube n) (p : ℕ × ℕ) :=
  ∑ l : Fin p.1 → Fin n,∑ k : Fin p.2 → Fin n,
    ∫⁻ z,(if ∀ j,Even (r102LabelHits l j) ↔ Even (r102LabelHits k j) then
      ENNReal.ofReal (bathRead hn hs ht (rate_pos hw) U (drive n β a w c) (drive n β a w r)
        Prod.fst (energy G) x l k z) else 0) ∂r102TwoSlabAbsoluteMeasure p.1 p.2 β s

theorem mass_cell (hn : 0<n) {Γ : ℝ} (hΓ : 0≤Γ) (hs : 0<s) (ht : s<β)
    (G : Sample n) (a w : Fin (m+1) → ℝ) (hw : ∀ i,0<w i)
    (U : FiniteBathFock (Mode n m) ≃ₗᵢ[ℝ] FiniteBathSpatial (Mode n m))
    (hU : ∀ z,U (finiteFockCoherent z)=finiteSpatialLp (rate_pos hw) z)
    (c r : ℝ) (p : ℕ × ℕ) :
    0 ≤ scalarCell hn Γ hs ht G a w hw U c r p ∧
    ENNReal.ofReal (scalarCell hn Γ hs ht G a w hw U c r p) =
    ∑ x,(ENNReal.ofReal (Γ^p.1) * ENNReal.ofReal (Γ^p.2)) * massRead hn hs ht G a w hw U c r x p := by
  have H := positive_integral (r102TwoSlabAbsoluteMeasure p.1 p.2 β s)
    (pow_nonneg hΓ (p.1+p.2)) (onCalendar hn hs ht G a w hw U c r p.1 p.2)
    (closedRead hn hs ht (rate_pos hw) U (drive n β a w c) (drive n β a w r) Prod.fst (energy G))
    (calendar_order hn hs ht G a w hw U c r p.1 p.2)
    (closed_nonneg hn hs ht (rate_pos hw) U (drive n β a w c) (drive n β a w r) Prod.fst (energy G))
    (closed_measurable hn hs ht (rate_pos hw) U hU (drive n β a w c) (drive n β a w r) Prod.fst (energy G))
    (scalar_cell hn Γ hs ht G a w hw U hU c r p.1 p.2).1
  refine ⟨H.1,H.2.trans ?_⟩
  simp only [pow_add,ENNReal.ofReal_mul (pow_nonneg hΓ _),closedRead,apply_ite ENNReal.ofReal,
    ENNReal.ofReal_zero,massRead]

def massTrace (hn : 0<n) (Γ : ℝ) (hs : 0<s) (ht : s<β)
    (G : Sample n) (a w : Fin (m+1) → ℝ) (hw : ∀ i,0<w i)
    (U : FiniteBathFock (Mode n m) ≃ₗᵢ[ℝ] FiniteBathSpatial (Mode n m)) (c r : ℝ) :=
  ∑' x : Cube n,∑' p : ℕ × ℕ,(ENNReal.ofReal (Γ^p.1) * ENNReal.ofReal (Γ^p.2)) *
    massRead hn hs ht G a w hw U c r x p

theorem mass_total (hn : 0<n) {Γ : ℝ} (hΓ : 0≤Γ) (hs : 0<s) (ht : s<β)
    (G : Sample n) (a w : Fin (m+1) → ℝ) (hw : ∀ i,0<w i)
    (U : FiniteBathFock (Mode n m) ≃ₗᵢ[ℝ] FiniteBathSpatial (Mode n m))
    (hU : ∀ z,U (finiteFockCoherent z)=finiteSpatialLp (rate_pos hw) z)
    (c r : ℝ) :
    massTrace hn Γ hs ht G a w hw U c r ≠ ⊤ ∧
    scalarTrace hn Γ hs ht G a w hw U c r = (massTrace hn Γ hs ht G a w hw U c r).toReal := by
  have step := mass_cell hn hΓ hs ht G a w hw U hU c r
  have su : Summable (scalarCell hn Γ hs ht G a w hw U c r) := by
    obtain ⟨_,_,_,h⟩ := chronological_traces hn Γ β G a w hw
    exact ((h s hs ht c r).1.mul_left (r102FreeBathPartition (rates n w) β)).congr
      fun p => (scalar_cell hn Γ hs ht G a w hw U hU c r p.1 p.2).2
  have he : ENNReal.ofReal (scalarTrace hn Γ hs ht G a w hw U c r) =
      massTrace hn Γ hs ht G a w hw U c r := by
    rw [scalarTrace,ENNReal.ofReal_tsum_of_nonneg (fun p => (step p).1) su,
      massTrace,ENNReal.tsum_comm (α:=Cube n)]
    exact tsum_congr fun p => (step p).2.trans (tsum_fintype _).symm
  have hp : 0 ≤ scalarTrace hn Γ hs ht G a w hw U c r := tsum_nonneg fun p => (step p).1
  rw [←he,ENNReal.toReal_ofReal hp]
  exact ⟨ENNReal.ofReal_ne_top,rfl⟩

/-- The three actual spectral traces in the order of the nonnegative
calendar formula. The same original amplitudes, energies and transform
enter each of the comparisons. -/
theorem measured_traces (hn : 0<n) {Γ : ℝ} (hΓ : 0≤Γ) (β : ℝ) (G : Sample n)
    (a w : Fin (m+1) → ℝ) (hw : ∀ i,0<w i) :
    ∃ (U : FiniteBathFock (Mode n m) ≃ₗᵢ[ℝ] FiniteBathSpatial (Mode n m))
      (b : ℝ → Frame17 n m) (e : ℝ → Index n m → ℝ),
      (∀ z,U (finiteFockCoherent z)=finiteSpatialLp (rate_pos hw) z) ∧
      (∀ c,spectral Γ β G a w c (b c) (e c) ∧ IsSelfAdjoint (ham (b c) (e c))) ∧
      ∀ (s : ℝ) (hs : 0<s) (ht : s<β) (c r : ℝ),
        massTrace hn Γ hs ht G a w hw U c r ≠ ⊤ ∧
        (∑' i,Real.exp (-β*e c i)) = (massTrace hn Γ hs ht G a w hw U c c).toReal ∧
        (∑' j,Real.exp (-β*e r j)) = (massTrace hn Γ hs ht G a w hw U r r).toReal ∧
        HasSum (mixedWeight β s (b c) (b r) (e c) (e r)) (massTrace hn Γ hs ht G a w hw U c r).toReal := by
  obtain ⟨U,b,e,hU,h,H⟩ := closed_traces hn Γ β G a w hw
  refine ⟨U,b,e,hU,h,?_⟩
  intro s hs ht c r
  have h' := mass_total hn hΓ hs ht G a w hw U hU
  obtain ⟨_,hc,hr,hcr⟩ := H s hs ht c r
  exact ⟨(h' c r).1,hc.trans (h' c c).2,hr.trans (h' r r).2,(h' c r).2 ▸ hcr⟩

/-- Open scalar identification, with the original arbitrary translated interval. -/
def physicalMassGoal : Prop :=
  ∀ (n m : ℕ) (hn : 0 < n) (Γ β : ℝ), 0 < Γ → ∀ hb : 0 < β,
    ∀ (g : Sample n) (a w : Fin (m+1) → ℝ), (∀ i, 0 < a i) → ∀ hw : ∀ i, 0 < w i,
    ∀ (U : FiniteBathFock (Mode n m) ≃ₗᵢ[ℝ] FiniteBathSpatial (Mode n m)),
    (∀ z,U (finiteFockCoherent z)=finiteSpatialLp (rate_pos hw) z) →
    ∀ l r ε : ℝ, 0 ≤ l → l < r → r ≤ 1 → r-l < 1 →
    let θ := r-l
    let s := β*θ
    let c₀ := 1+ε*(1-θ)
    let c₁ := 1+ε*(0-θ)
    let c := fun x => if x ∈ Ioc l r then c₀ else c₁
    let B := ∑ i : Fin m, a i.succ • probeMark hb (w i.succ)
    let K := fun t : ℝ => B + (a 0*t^2) • probeMark hb (w 0)
    let C := freeFactor n Γ β w
    ∀ (hs : 0<s) (ht : s<β),
    ∃ M : Kern,
      (∀ᵐ v ∂clock2, M v = B v + a 0 * oscillator β (w 0) v * (c v.1*c v.2)) ∧
      (massTrace hn Γ hs ht g a w hw U c₀ c₀).toReal = C * volumeZ Γ β 1 0 (K c₀) g ∧
      (massTrace hn Γ hs ht g a w hw U c₁ c₁).toReal = C * volumeZ Γ β 1 0 (K c₁) g ∧
      (massTrace hn Γ hs ht g a w hw U c₀ c₁).toReal = C * volumeZ Γ β 1 0 M g

theorem reduce_original : physicalMassGoal → SK.Next17.finiteSlabGoal := by
  intro H n m hn Γ β hΓ hb g a w ha hw l r ε hl hlr hr hlen
  have hs := mul_pos hb (sub_pos.mpr hlr)
  have ht : β*(r-l)<β := (mul_lt_mul_of_pos_left hlen hb).trans_eq (mul_one _)
  obtain ⟨U,b,e,hU,h,H'⟩ := measured_traces hn hΓ.le β g a w hw
  obtain ⟨M,hM,h₀,h₁,h₂⟩ := H n m hn Γ β hΓ hb g a w ha hw U hU l r ε hl hlr hr hlen hs ht
  let c₀ := 1+ε*(1-(r-l))
  let c₁ := 1+ε*(0-(r-l))
  obtain ⟨_,u,v,y⟩ := H' _ hs ht c₀ c₁
  exact ⟨M,b c₀,b c₁,e c₀,e c₁,hM,(h c₀).1,(h c₁).1,u.trans h₀,v.trans h₁,h₂ ▸ y⟩

/-- Zero-point convention in the spatial trace versus the normal-ordered
occupation trace. Both expressions refer to the full clock. -/
theorem oscillator_prefactor (Ω : J → ℝ) (β : ℝ) :
    originalCommonRingNormalizer Ω β = r102FreeBathPartition Ω β := by
  unfold originalCommonRingNormalizer zeroPoint freeSpatialOscillatorFactor r102FreeBathPartition
  rw [Finset.mul_sum,Real.exp_sum,←Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have eq : 2 * Real.sinh (Ω i * β / 2) =
      (1 - Real.exp (-β * Ω i)) * Real.exp (β * (Ω i / 2)) := by
    rw [Real.sinh_eq,sub_mul,one_mul,←Real.exp_add,
      show -β * Ω i + β * (Ω i / 2) = -(Ω i * β / 2) by ring,
      show β * (Ω i / 2) = Ω i * β / 2 by ring]
    ring
  rw [eq,mul_inv_rev,←mul_assoc,mul_inv_cancel₀ (Real.exp_ne_zero _),one_mul]

theorem common_prefactor (n : ℕ) (Γ β : ℝ) (w : Fin (m+1) → ℝ) :
    Micro.partition (Micro.basis (0 : Cube n → ℝ) Γ) β *
      originalCommonRingNormalizer (fun j : Fin n × Fin (m+1) => w j.2) β = freeFactor n Γ β w := by
  rw [oscillator_prefactor]
  rfl

theorem drive_native (n : ℕ) (β : ℝ) (a w : Fin (m+1) → ℝ) (c : ℝ) :
    drive n β a w c = fun j : Fin n × Fin (m+1) =>
      (if j.2=0 then c else 1) * r102ProbeCoupling β (a j.2) (w j.2) := by
  funext j
  exact mul_comm _ _

theorem calibrated_sum (hn : 0<n) (Γ : ℝ) (hs : 0<s) (ht : s<β)
    (G : Sample n) (a w : Fin (m+1) → ℝ) (hw : ∀ i,0<w i)
    (U : FiniteBathFock (Mode n m) ≃ₗᵢ[ℝ] FiniteBathSpatial (Mode n m)) (c r : ℝ) :
    massTrace hn Γ hs ht G a w hw U c r =
    ∑' x : Cube n,∑' p : ℕ × ℕ,(ENNReal.ofReal (Γ^p.1) * ENNReal.ofReal (Γ^p.2)) *
      ∑ l : Fin p.1 → Fin n,∑ k : Fin p.2 → Fin n,
        ∫⁻ z,(if ∀ j,Even (r102LabelHits l j) ↔ Even (r102LabelHits k j) then
          ENNReal.ofReal (bathRead hn hs ht (fun j : Fin n × Fin (m+1) => hw j.2) U
            (fun j => (if j.2=0 then c else 1) * r102ProbeCoupling β (a j.2) (w j.2))
            (fun j => (if j.2=0 then r else 1) * r102ProbeCoupling β (a j.2) (w j.2))
            Prod.fst (energy G) x l k z) else 0) ∂r102TwoSlabAbsoluteMeasure p.1 p.2 β s := by
  unfold massTrace massRead
  simp only [drive_native]
  rfl

end SK.Slab18
end

-- REPORTS
#check SK.Slab18.single_nonneg
#print axioms SK.Slab18.single_nonneg
#check SK.Slab18.closed_nonneg
#print axioms SK.Slab18.closed_nonneg
#check SK.Slab18.op_cont
#print axioms SK.Slab18.op_cont
#check SK.Slab18.closed_measurable
#print axioms SK.Slab18.closed_measurable
#check SK.Slab18.positive_integral
#print axioms SK.Slab18.positive_integral
#check SK.Slab18.calendar_order
#print axioms SK.Slab18.calendar_order
#check SK.Slab18.mass_cell
#print axioms SK.Slab18.mass_cell
#check SK.Slab18.mass_total
#print axioms SK.Slab18.mass_total
#check SK.Slab18.measured_traces
#print axioms SK.Slab18.measured_traces
#check SK.Slab18.reduce_original
#print axioms SK.Slab18.reduce_original
#check SK.Slab18.oscillator_prefactor
#print axioms SK.Slab18.oscillator_prefactor
#check SK.Slab18.common_prefactor
#print axioms SK.Slab18.common_prefactor
#check SK.Slab18.drive_native
#print axioms SK.Slab18.drive_native
#check SK.Slab18.calibrated_sum
#print axioms SK.Slab18.calibrated_sum
#print SK.Slab18.physicalMassGoal
