module
public import SKHierarchy

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X D : Kern}
variable {N : ℕ → ℕ} {v : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}

variable {ι : Type} [Fintype ι]

local instance : Fact ((-1:ℝ) ≤ 1) := ⟨by norm_num⟩
abbrev boxSpace (ι : Type) := MeasurableSpace.generateFrom (Set.range (Set.Ici : (ι → ↥Band) → Set (ι → ↥Band)))

theorem band_boxes :
    (inferInstance : MeasurableSpace (ι → ↥Band)) =
      MeasurableSpace.generateFrom (Set.range (Set.Ici : (ι → ↥Band) → Set (ι → ↥Band))) := by
  have u (i : ι) : @Measurable _ _ (boxSpace ι) (inferInstance : MeasurableSpace ↥Band) (fun p : ι → ↥Band => p i) := by
    have h : (inferInstance : MeasurableSpace ↥Band) = MeasurableSpace.generateFrom (Set.range Set.Ici) :=
      (BorelSpace.measurable_eq (α:=↥Band)).trans (borel_eq_generateFrom_Ici _)
    refine (show ∀ H : MeasurableSpace ↥Band, H = MeasurableSpace.generateFrom (Set.range Set.Ici) → @Measurable _ _ (boxSpace ι) H (fun p : ι → ↥Band => p i) from ?_) _ h
    rintro H rfl
    refine @measurable_generateFrom _ _ (boxSpace ι) _ (fun p : ι → ↥Band => p i) ?_
    rintro _ ⟨a,rfl⟩
    refine @MeasurableSpace.measurableSet_generateFrom _ _ _ ?_
    refine ⟨fun j => if j = i then a else ⊥,?_⟩
    ext p
    change (∀ j, (if j = i then a else ⊥) ≤ p j) ↔ a ≤ p i
    constructor
    · intro c;simpa using c i
    intro c j
    split_ifs with e
    · rwa [e]
    exact bot_le
  apply le_antisymm
  · change MeasurableSpace.pi ≤ boxSpace ι
    rw [MeasurableSpace.pi_eq_generateFrom_projections]
    apply MeasurableSpace.generateFrom_le
    rintro _ ⟨i,A,h,rfl⟩
    exact (u i) h
  apply MeasurableSpace.generateFrom_le
  rintro _ ⟨a,rfl⟩
  exact isClosed_Ici.measurableSet

theorem band_ext {μ ν : Measure (ι → ↥Band)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ f, μ.real (Set.Ici f) = ν.real (Set.Ici f)) : μ = ν := by
  refine Measure.ext_of_generateFrom_of_iUnion _ (fun _ => Set.univ) band_boxes ?_ ?_ ?_ ?_ ?_
  · rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ _
    exact ⟨a ⊔ b,by ext x;change (a ⊔ b ≤ x) ↔ a ≤ x ∧ b ≤ x;exact sup_le_iff⟩
  · exact Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨0,trivial⟩
  · exact fun _ => ⟨⊥,Set.Ici_bot⟩
  · exact fun _ => measure_ne_top _ _
  rintro _ ⟨a,rfl⟩
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp (h a)

-- REPORTS
end SK
end
end
#check SK.band_boxes
#print axioms SK.band_boxes
#check SK.band_ext
#print axioms SK.band_ext
