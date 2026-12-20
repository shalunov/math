module
public import SKLagClosure

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
variable {ι : Type} {X : Type} [TopologicalSpace X] {v : ∀ n, Ω n → SpectrumP}

def SmallEvent (P : ∀ n, Measure (Ω n)) (E : ∀ n, Set (Ω n)) : Prop :=
  Tendsto (fun n => P n (E n)) atTop (𝓝 0)

def NearReal (P : ∀ n, Measure (Ω n)) (f : ∀ n, Ω n → ℝ) (a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → SmallEvent P fun n => {w | ε < |f n w - a|}

def WeakInProb (P : ∀ n, Measure (Ω n)) (v : ∀ n, Ω n → SpectrumP) (ν : SpectrumP) : Prop :=
  ∀ U ∈ 𝓝 ν, SmallEvent P fun n => {w | v n w ∉ U}

theorem small_mono {E F : ∀ n, Set (Ω n)} (h : SmallEvent P F) (l : ∀ n, E n ⊆ F n) :
    SmallEvent P E :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => bot_le) (fun n => measure_mono (l n))

theorem small_menu {B : ι → ∀ n, Set (Ω n)} (s : Finset ι) (h : ∀ i, SmallEvent P (B i)) :
    SmallEvent P (fun n => ⋃ i ∈ s, B i n) := by
  have a := tendsto_finsetSum (f := fun i n => P n (B i n)) (a := fun _ => 0) s (fun i _ => h i)
  rw [Finset.sum_const_zero] at a
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds a (fun _ => bot_le)
    fun n => measure_biUnion_finset_le s _

theorem finite_lag_menu {q : ∀ n, Ω n → X} {f : ι → X → ℝ} {b : ι → ℝ}
    (hf : ∀ i, Continuous (f i)) (h : ∀ i, NearReal P (fun n w => f i (q n w)) (b i))
    {K : Set X} (hk : IsCompact K) (bad : ∀ x ∈ K, (∀ i, f i x = b i) → False) :
    SmallEvent P (fun n => q n ⁻¹' K) := by
  let U := fun i : ι × {r : ℝ // 0 < r} => {x | i.2.val < |f i.1 x-b i.1|}
  have o : ∀ i, IsOpen (U i) := fun i =>
    isOpen_lt continuous_const ((hf i.1).sub continuous_const).abs
  have l : K ⊆ ⋃ i, U i := by
    intro x hx
    obtain ⟨i,hi⟩ := not_forall.mp (bad x hx)
    have p := abs_pos.mpr (sub_ne_zero.mpr hi)
    exact mem_iUnion.mpr ⟨(i,⟨_,half_pos p⟩),half_lt_self p⟩
  obtain ⟨s,hs⟩ := hk.elim_finite_subcover U o l
  apply small_mono (small_menu (B := fun i n => q n ⁻¹' U i) s
    (fun i => h i.1 i.2.val i.2.property))
  intro n w hw
  obtain ⟨i,hi,e⟩ := mem_iUnion₂.mp (hs hw)
  exact mem_iUnion₂.mpr ⟨i,hi,e⟩

theorem small_witness [∀ n, IsProbabilityMeasure (P n)] {E : ∀ n, Set (Ω n)}
    (h : SmallEvent P E) : ∀ᶠ n in atTop, ∃ w, w ∉ E n := by
  filter_upwards [h.eventually (gt_mem_nhds (show (0:ℝ≥0∞) < 1 by simp))] with n hn
  by_contra! e
  have g := Set.eq_univ_of_forall e
  exact hn.ne (g ▸ measure_univ)

-- REPORTS
end SK
end
end
#check SK.small_mono
#print axioms SK.small_mono
#check SK.small_menu
#print axioms SK.small_menu
#check SK.finite_lag_menu
#print axioms SK.finite_lag_menu
#check SK.small_witness
#print axioms SK.small_witness
