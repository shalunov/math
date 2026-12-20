module
public import SKLagMenu

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {β Γ t : ℝ} {ν : ProbabilityMeasure ℝ} {ρ : ProbabilityMeasure CompactX}
variable {c : ℝ → ℝ} {D : Set ℝ}
variable {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
variable {ι : Type} {X : Type} [TopologicalSpace X] {v : ∀ n, Ω n → SpectrumP}
variable [∀ n, IsProbabilityMeasure (P n)]

def SpectralLimit (β : ℝ) (c : ℝ → ℝ) (ν : SpectrumP) :=
  FoldedLaw β c (ν : Measure ℝ) ∧ ∀ m, FoldedLaw β c m → m = (ν : Measure ℝ)

theorem pass_menu (hb : 0 < β) (hc : NormalLag β c) (hv : ∀ n w, NonnegFreq (v n w))
    {f : ι → CompactP → ℝ} {b : ι → ℝ} (hf : ∀ i, Continuous (f i))
    (h : ∀ i, NearReal P (fun n w => f i (compactify β (v n w))) (b i))
    (sep : ∀ q, (∀ i, f i q = b i) → LagMatch β c q) :
    ∃ ν, SpectralLimit β c ν ∧ WeakInProb P v ν := by
  have e : ∃ q, ∀ i, f i q = b i := by
    by_contra ne
    obtain ⟨n,w,hw⟩ := (small_witness (finite_lag_menu hf h isCompact_univ
      (fun q _ eq => ne ⟨q,eq⟩))).exists
    exact hw (Set.mem_univ _)
  obtain ⟨q,hq⟩ := e
  have m := match_law hb hc (sep q hq)
  refine ⟨decode β q,⟨m,fun _ hm => folding_unique hb hm m⟩,fun U hu => ?_⟩
  let V := interior (decode β ⁻¹' U)
  have a : IsCompact Vᶜ := isOpen_interior.isClosed_compl.isCompact
  have g : ∀ x ∈ Vᶜ, (∀ i, f i x = b i) → False := by
    intro x hx he
    have r := sep x he
    have eq := ProbabilityMeasure.toMeasure_injective (folding_unique hb (match_law hb hc r) m)
    rw [← eq] at hu
    exact hx (mem_interior_iff_mem_nhds.mpr
      ((decode_cont β (lag_no_escape hb hc r)).preimage_mem_nhds hu))
  apply small_mono (finite_lag_menu hf h a g)
  intro n w hw hV
  have u : decode β (compactify β (v n w)) ∈ U := interior_subset (s := decode β ⁻¹' U) hV
  rw [decode_compact hb (hv n w)] at u
  exact hw u

theorem dense_in_probability (hb : 0 < β) (hc : NormalLag β c)
    (hv : ∀ n w, NonnegFreq (v n w)) (hd : D ⊆ Ioo 0 β) (hd' : Ioo 0 β ⊆ closure D)
    (h : ∀ t ∈ D, NearReal P (fun n w => thermalLag β (v n w) t) (c t)) :
    ∃ ν, SpectralLimit β c ν ∧ WeakInProb P v ν := by
  refine pass_menu (ι := ↥D) (P := P) hb hc hv (b := fun i : D => c i)
    (f := fun i q => compactLag β q i) (fun i => lag_test_cont hb (hd i.property)) ?_ ?_
  · intro i
    simp_rw [compact_test hb (hv _ _)]
    exact h _ i.property
  · exact fun _ e => match_dense hb hc hd hd' fun t ht => e ⟨t,ht⟩

def pointP (_ : ℕ) : Measure Unit := Measure.dirac ()
instance pointProb (n : ℕ) : IsProbabilityMeasure (pointP n) := by
  unfold pointP;infer_instance

theorem point_real {u : ℕ → ℝ} {a : ℝ} (h : Tendsto u atTop (𝓝 a)) :
    NearReal pointP (fun n _ => u n) a := by
  intro ε he
  apply tendsto_const_nhds.congr'
  filter_upwards [Metric.tendsto_nhds.mp h ε he] with n hn
  rw [Real.dist_eq] at hn
  simp [not_lt.mpr hn.le]

theorem point_weak {u : ℕ → SpectrumP} (h : WeakInProb pointP (fun n _ => u n) ν) :
    Tendsto u atTop (𝓝 ν) := by
  apply tendsto_def.mpr
  intro U hu
  filter_upwards [small_witness (h U hu)] with n hn
  obtain ⟨w,hw⟩ := hn
  exact not_not.mp hw

theorem dense_lag_limit (hb : 0 < β) (hc : NormalLag β c)
    {u : ℕ → SpectrumP} (hu : ∀ n, NonnegFreq (u n)) (hd : D ⊆ Ioo 0 β)
    (hd' : Ioo 0 β ⊆ closure D)
    (h : ∀ t ∈ D, Tendsto (fun n => thermalLag β (u n) t) atTop (𝓝 (c t))) :
    ∃ ν, SpectralLimit β c ν ∧ Tendsto u atTop (𝓝 ν) := by
  obtain ⟨m,a,b⟩ := dense_in_probability (v := fun n (_ : Unit) => u n) hb hc
    (fun n _ => hu n) hd hd' (fun t ht => point_real (h t ht))
  exact ⟨m,a,point_weak b⟩

-- REPORTS
end SK
end
end
#check SK.pass_menu
#print axioms SK.pass_menu
#check SK.dense_in_probability
#print axioms SK.dense_in_probability
#check SK.point_real
#print axioms SK.point_real
#check SK.point_weak
#print axioms SK.point_weak
#check SK.dense_lag_limit
#print axioms SK.dense_lag_limit
