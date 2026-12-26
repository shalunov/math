import IU11121Patterns
import IU11121Regressive

/-! Carlson §4, passing the ground filter through a ccc measure algebra.
For a Boolean-valued subset the membership value in the generated
filter is the supremum, over ground witnesses, of inclusion values.
The equality below holds at every Boolean condition. -/
open Set MeasureTheory Filter Cardinal Order
open InvariantsAndUniversality.MeasureGeometry
open InvariantsUniversality.Transport.Transfer
namespace IU11121.Carlson
variable {K I J X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

theorem countable_bounds (f : I → EventMeasureAlgebra μ) :
    ∃ C : Set I, C.Countable ∧ ∀ v, (∀ i ∈ C, f i ≤ v) → ∀ i, f i ≤ v := by
  choose A m e using fun i => (f i).property
  obtain ⟨C,c,h⟩ := finiteMeasure_countable_essential_cover μ A m
  have : Countable C := c
  refine ⟨C,c,?_⟩
  intro v le i
  obtain ⟨D,md,d⟩ := v.property
  have u (j : C) : A j ≤ᵐ[μ] D := by
    apply (restrict_le_iff_event_aeLE μ (m j) md).mp
    rw [← e,← d]
    exact le j j.property
  have cov : A i ≤ᵐ[μ] ⋃ j : C, A j := by
    change ∀ᵐ x ∂μ, x ∈ A i → x ∈ ⋃ j : C, A j
    rw [ae_iff,show {x | ¬ (x ∈ A i → x ∈ ⋃ j : C, A j)} =
      A i \ ⋃ j : C, A j from by ext x; simp]
    exact h i
  change (f i).val ≤ v.val
  rw [e,d]
  apply Measure.restrict_mono_ae
  filter_upwards [cov,ae_all_iff.mpr u] with x hx eq mem
  obtain ⟨j,hj⟩ := mem_iUnion.mp (hx mem)
  exact eq j hj

noncomputable def included (s : Set K) (a : K → EventMeasureAlgebra μ) :=
  ⨅ i : s, a i

noncomputable def generated (L : Filter K) (a : K → EventMeasureAlgebra μ) :=
  ⨆ s : {s : Set K // s ∈ L}, included s.val a

theorem below_generated {L : Filter K} {s : Set K} (hs : s ∈ L)
    (a : K → EventMeasureAlgebra μ) : included s a ≤ generated L a :=
  le_iSup (fun t : {s : Set K // s ∈ L} => included t.val a) ⟨s,hs⟩

theorem one_witness (L : Filter K) [CountableInterFilter L] (a : K → EventMeasureAlgebra μ) :
    ∃ s ∈ L, generated L a = included s a := by
  obtain ⟨C,c,h⟩ := countable_bounds (fun t : {s : Set K // s ∈ L} => included t.val a)
  have : Countable C := c
  let s := ⋂ t : C, t.val.val
  have hs : s ∈ L := countable_iInter_mem.mpr fun t => t.val.property
  refine ⟨s,hs,le_antisymm (iSup_le (h _ ?_)) (below_generated hs a)⟩
  intro t ht
  apply le_iInf
  intro j
  exact iInf_le (fun k : t.val => a k) ⟨j.val,mem_iInter.mp j.property ⟨t,ht⟩⟩


theorem generated_mono (L : Filter K) {a b : K → EventMeasureAlgebra μ}
    (h : ∀ i, a i ≤ b i) : generated L a ≤ generated L b := by
  apply iSup_le
  intro s
  apply le_trans _ (below_generated s.property b)
  exact iInf_mono fun i => h i

theorem meet_generated (L : Filter K) [CountableInterFilter L]
    (a : ℕ → K → EventMeasureAlgebra μ) :
    generated L (fun i => ⨅ n, a n i) = ⨅ n, generated L (a n) := by
  choose s hs e using fun n => one_witness L (a n)
  apply le_antisymm
  · exact le_iInf fun n => generated_mono L (fun i => iInf_le (fun m => a m i) n)
  apply le_trans _ (below_generated (countable_iInter_mem.mpr hs) _)
  apply le_iInf
  intro i
  apply le_iInf
  intro n
  apply le_trans (iInf_le (fun n => generated L (a n)) n)
  rw [e n]
  exact iInf_le (fun k : s n => a n k) ⟨i.val,mem_iInter.mp i.property n⟩

theorem proper_generated (L : Filter K) [L.NeBot] :
    generated L (fun _ => (⊥ : EventMeasureAlgebra μ)) = ⊥ := by
  apply le_bot_iff.mp
  apply iSup_le
  intro s
  obtain ⟨i,hi⟩ := Filter.nonempty_of_mem s.property
  exact iInf_le (fun _ : s.val => (⊥ : EventMeasureAlgebra μ)) ⟨i,hi⟩

open scoped Classical in
noncomputable def checkSet (μ : Measure X) [IsFiniteMeasure μ] (s : Set K) (i : K) :
    EventMeasureAlgebra μ := if i ∈ s then ⊤ else ⊥

theorem includes_ground (L : Filter K) {s : Set K} (hs : s ∈ L) :
    generated L (checkSet μ s) = ⊤ := by
  apply top_le_iff.mp
  apply le_trans _ (below_generated hs _)
  apply le_iInf
  intro i
  simp [checkSet,i.property]

/-- Combined ground statement. CH and the regular well-order are used
only to construct the filter. The Boolean equalities use the actual
fair product with the given index type J. -/
theorem random_filter_laws (J : Type)
    [LinearOrder K] [WellFoundedLT K] [IsRegularCardinalOrder K]
    (size : #K = ℵ_ 2) (ch : (𝔠 : Cardinal.{0}) = ℵ_ 1) (hi : #I ≤ ℵ_ 1)
    (S : Set K) (stat : IsStationary S) (large : ∀ a ∈ S, ℵ₀ < cof (Iio a))
    (f : I → K → K) (reg : ∀ i a, a ∈ S → f i a < a) :
    ∃ (a : K) (L : Filter K), a ∈ S ∧ L.NeBot ∧ CountableInterFilter L ∧
      (∀ c, IsClub c → generated L (checkSet (fair J) c) = ⊤) ∧
      (∀ u : Set I, u.Countable → generated L (checkSet (fair J) (fiber S f a u)) = ⊤) ∧
      generated L (fun _ => (⊥ : EventMeasureAlgebra (fair J))) = ⊥ ∧
      (∀ r : K → EventMeasureAlgebra (fair J), ∃ s ∈ L, generated L r = included s r) ∧
      (∀ r : ℕ → K → EventMeasureAlgebra (fair J),
        generated L (fun i => ⨅ n, r n i) = ⨅ n, generated L (r n)) := by
  obtain ⟨a,L,ha,ne,complete,club,matchF⟩ := carlson_filter size ch hi S stat large f reg
  exact ⟨a,L,ha,ne,complete,fun _ c => includes_ground L (club _ c),
    fun _ c => includes_ground L (matchF _ c),proper_generated L,one_witness L,meet_generated L⟩

#print axioms random_filter_laws
end IU11121.Carlson

