module
public import MarkedFinal
@[expose] public section
open Set Function Filter Topology TopologicalSpace
open scoped Topology
namespace InvariantsUniversality.CompactRectangles

/-- Compact witnesses are kept as actual relative sets with a nonempty
certificate; the topology is literal Vietoris (upper and lower open tests). -/
abbrev Candidate (Y : Type*) [TopologicalSpace Y] := {K : Set Y // IsCompact K ∧ K.Nonempty}

@[instance_reducible] def vietoris (Y : Type*) [TopologicalSpace Y] : TopologicalSpace (Candidate Y) :=
  TopologicalSpace.generateFrom
    ({U | ∃ V : Set Y, IsOpen V ∧ U = {K : Candidate Y | K.val ⊆ V}} ∪
     {U | ∃ V : Set Y, IsOpen V ∧ U = {K : Candidate Y | (K.val ∩ V).Nonempty}})

instance {Y : Type*} [TopologicalSpace Y] : TopologicalSpace (Candidate Y) := vietoris Y

def Carries {Y : Type*} [MeasurableSpace Y] {V : Set Y}
    [TopologicalSpace Y] (F : Setoid Y) (K : Candidate V) : Prop :=
  ∃ f : Y → K.val, Measurable f ∧ ∀ a b : Y, F a b ↔ F (f a).val.val (f b).val.val

def cofinalFamily {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] {V : Set Y}
    (F : Setoid Y) (A : Set (Candidate V)) : Prop :=
  (∀ K ∈ A, Carries F K) ∧
  (∀ D : Set V, MeasurableSet D → D ∈ residual V → ∃ K ∈ A, K.val ⊆ D)

theorem comeagre_sections_choose_compact {W V : Type*}
    [TopologicalSpace W] [SecondCountableTopology W] [BaireSpace W]
    [TopologicalSpace V] [SecondCountableTopology V] [BaireSpace V] [BaireSpace (W × V)]
    [MeasurableSpace V] [OpensMeasurableSpace V]
    {D : Set (W × V)} (hD : D ∈ residual (W × V))
    (P : Candidate V → Prop)
    (hP : ∀ B : Set V, MeasurableSet B → B ∈ residual V → ∃ K : Candidate V, P K ∧ K.val ⊆ B) :
    ∃ K : Candidate V, P K ∧ (∀ᵇ w : W, ∀ v ∈ K.val, (w,v) ∈ D) := by
  classical
  obtain ⟨D₀,hD₀,hG,hDense⟩ := (mem_residual (X := W × V)).mp hD
  obtain ⟨H,ho,hH⟩ := hG.eq_iInter_nat
  have hd (n) : Dense (H n) := hDense.mono (by rw [hH]; exact iInter_subset _ _)
  let Good : Set W := {w | ∀ n : ℕ, Dense ((fun v : V => (w,v)) ⁻¹' H n)}
  have hGood : Good ∈ residual W :=
    eventually_countable_forall.mpr fun n => (hd n).eventually_dense_curry_left (ho n)
  obtain ⟨Z,hZG,hZc,hZd⟩ := (dense_of_mem_residual hGood).exists_countable_dense_subset
  let B : Set V := ⋂ w ∈ Z, ⋂ n : ℕ, (fun v : V => (w,v)) ⁻¹' H n
  have hBO : MeasurableSet B :=
    MeasurableSet.biInter hZc fun w _ => MeasurableSet.iInter fun n =>
      ((ho n).preimage (continuous_const.prodMk continuous_id)).measurableSet
  have hB : B ∈ residual V := by
    change ∀ᵇ v : V, v ∈ B
    simp only [B,mem_iInter]
    exact (eventually_countable_ball hZc).mpr fun w hw => eventually_countable_forall.mpr fun n =>
      residual_of_dense_open ((ho n).preimage (continuous_const.prodMk continuous_id)) (hZG hw n)
  obtain ⟨K,hKP,hKB⟩ := hP B hBO hB
  let J (n : ℕ) : Set W := {w | ∀ v ∈ K.val, (w,v) ∈ H n}
  have hJ (n) : IsOpen (J n) := by
    refine isOpen_iff_mem_nhds.mpr fun w hw => ?_
    have hsub : ({w} : Set W) ×ˢ K.val ⊆ H n := by
      rintro ⟨w',v⟩ ⟨hw',hv⟩
      obtain rfl := hw'
      exact hw v hv
    obtain ⟨U,L,hU,_,hwU,hKL,hUL⟩ :=
      generalized_tube_lemma isCompact_singleton K.property.1 (ho n) hsub
    apply mem_of_superset (hU.mem_nhds (hwU (mem_singleton _)))
    exact fun u hu v hv => hUL ⟨hu,hKL hv⟩
  have hZdJ (n) : Dense (J n) := hZd.mono (fun w hw v hv =>
    mem_iInter.mp (mem_iInter.mp (mem_iInter.mp (hKB hv) w) hw) n)
  refine ⟨K,hKP,?_⟩
  have hz : ∀ᵇ w : W, ∀ n : ℕ, w ∈ J n :=
    eventually_countable_forall.mpr (fun n => residual_of_dense_open (hJ n) (hZdJ n))
  filter_upwards [hz] with w hw v hv
  apply hD₀
  rw [hH]
  exact mem_iInter.mpr fun n => hw n v hv

/-- Full printed compact rectangle condition. The compact subset of an
open patch is represented intrinsically inside the patch. -/
def CompactRectangle {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y] (F : Setoid Y) : Prop :=
  ∀ V : Set Y, IsOpen V → V.Nonempty →
    ∀ (W : Type) [TopologicalSpace W] [PolishSpace W] [Nonempty W],
    ∀ D : Set (W × V), D ∈ residual (W × V) →
      ∃ K : Candidate V, Carries F K ∧ (∀ᵇ w : W, ∀ v ∈ K.val, (w,v) ∈ D)

/-- Exact `tf:compactanalytic`. In fact analyticity and Borelness of the
final target (D) are not needed for this implication: the dense-open
subtests already give the Borel domain at which cofinality is used. -/
theorem compactanalytic_of_cofinal {Y : Type} [TopologicalSpace Y] [PolishSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {F : Setoid Y}
    (h : ∀ V : Set Y, IsOpen V → V.Nonempty →
      ∃ A : Set (Candidate V), cofinalFamily F A) : CompactRectangle F := by
  intro V hV hVn W _ _ _ D hD
  let _ : PolishSpace V := hV.polishSpace
  obtain ⟨A,hA₁,hA₂⟩ := h V hV hVn
  exact comeagre_sections_choose_compact hD (Carries F) (fun B hB hres => by
    obtain ⟨K,hKA,hKB⟩ := hA₂ B hB hres
    exact ⟨K,hA₁ K hKA,hKB⟩)

theorem compactanalytic {Y : Type} [TopologicalSpace Y] [PolishSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {F : Setoid Y}
    (h : ∀ V : Set Y, IsOpen V → V.Nonempty →
      ∃ A : Set (Candidate V), MeasureTheory.AnalyticSet A ∧ cofinalFamily F A) :
    CompactRectangle F := by
  apply compactanalytic_of_cofinal
  intro V ho hn
  obtain ⟨A,_,hA⟩ := h V ho hn
  exact ⟨A,hA⟩

end InvariantsUniversality.CompactRectangles
