module
public import SKPanelDraw

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X D : Kern}
variable {N : ℕ → ℕ} {v : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}

def replicaAvg (β : ℝ) (Γ γ : ℝ) (X : Kern) (n : ℕ) (a : ℕ → ℝ)
    (F : ReplicaPanel m → ℝ) :=
  testAvg (n:=n) Γ β γ X a (fun x => F (overlapPanel β x))

structure SelectedArray (Γ β γ : ℝ) (X : Kern) (N : ℕ → ℕ) (v : ℕ → ℕ → ℝ)
    (ρ : ProbabilityMeasure ReplicaTape) : Prop where
  matched : matchedIdentities Γ β γ X N v
  sample : ∀ {m : ℕ} (f : Fin m → ℕ), Function.Injective f →
    ∀ F : ReplicaPanel m → ℝ, Continuous F →
    Tendsto (fun i => replicaAvg β Γ γ X (N i) (v i) F) atTop
      (𝓝 (∫ x, F (subPanel f x) ∂(ρ : Measure ReplicaTape)))

theorem matched_subseq (s : matchedIdentities Γ β γ X N v) {φ : ℕ → ℕ} (h : StrictMono φ) :
    matchedIdentities Γ β γ X (N ∘ φ) (v ∘ φ) := by
  refine ⟨⟨s.1.1.comp h.tendsto_atTop,?_,fun k => (s.1.2.2 k).comp h.tendsto_atTop⟩,
    fun k δ p => h.tendsto_atTop.eventually (s.2 k δ p)⟩
  intro i
  obtain ⟨n,a,g⟩ := s.1.2.1 (φ i)
  exact ⟨n,a,g.trans_le (add_le_add le_rfl (one_div_le_one_div_of_le (by positivity)
    (add_le_add (Nat.cast_le.mpr (h.id_le i)) le_rfl)))⟩

theorem array_extract (hg : 0 ≤ Γ) (hb : 0 < β) (s : matchedIdentities Γ β γ X N v) :
    ∃ (φ : ℕ → ℕ) (ρ : ProbabilityMeasure ReplicaTape), StrictMono φ ∧
      SelectedArray Γ β γ X (N ∘ φ) (v ∘ φ) ρ := by
  let μ := fun i => paddedTape hg hb (s.1.2.1 i).1 (s.1.2.1 i).2.1 γ X i
  obtain ⟨ρ,φ,y,t⟩ := CompactSpace.tendsto_subseq μ
  refine ⟨φ,ρ,y,matched_subseq s y,?_⟩
  intro m f h F u
  let g := BoundedContinuousFunction.mkOfCompact (⟨F ∘ subPanel f,u.comp (sub_panel_cont f)⟩ : C(ReplicaTape,ℝ))
  apply ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp t) g).congr'
  have z : ∀ᶠ i in atTop, ∀ j, f j < φ i := eventually_all.mpr
    (fun j => y.tendsto_atTop.eventually (eventually_gt_atTop (f j)))
  filter_upwards [z] with i l
  exact sample_panel hg hb (s.1.2.1 (φ i)).1 (s.1.2.1 (φ i)).2.1 γ X h l (compact_tame u)

theorem selected_array (hg : 0 ≤ Γ) (hb : 0 < β) (h : γ ∈ Set.Ioo (1/4:ℝ) (1/2))
    (d : D ∈ optimizerSet β (physicalF Γ β) 0) :
    ∃ N v ρ, SelectedArray Γ β γ (shiftedMark (β^2/4) 0 D) N v ρ := by
  obtain ⟨_,_,s⟩ := selected_gg hg hb h d
  obtain ⟨_,_,_,r⟩ := array_extract hg hb s
  exact ⟨_,_,_,r⟩

-- REPORTS
end SK
end
end
#check SK.matched_subseq
#print axioms SK.matched_subseq
#check SK.array_extract
#print axioms SK.array_extract
#check SK.selected_array
#print axioms SK.selected_array
