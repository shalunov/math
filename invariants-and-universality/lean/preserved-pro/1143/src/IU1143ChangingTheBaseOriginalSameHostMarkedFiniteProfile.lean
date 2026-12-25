module

public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Tactic.Tauto
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

@[expose] public section

open MeasureTheory Set Function Filter
open scoped ENNReal BigOperators

namespace InvariantsAndUniversality.MeasureGeometry.ChangingBase1143

section MixedCells

variable {ι X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Positive and negative tests of one finite observation profile.
The index sets may overlap: contradictory assignments are empty. -/
def mixedCell {Ω : Type*} (D : ι → Set Ω) (P N : Finset ι) : Set Ω :=
  (⋂ i ∈ P, D i) ∩ ⋂ i ∈ N, (D i)ᶜ

theorem mixedCell_empty_negative {Ω : Type*} (D : ι → Set Ω) (P : Finset ι) :
    mixedCell D P ∅ = ⋂ i ∈ P, D i := by simp [mixedCell]

theorem mixedCell_insert_positive [DecidableEq ι] {Ω : Type*}
    (D : ι → Set Ω) (P N : Finset ι) (i : ι) :
    mixedCell D (insert i P) N = mixedCell D P N ∩ D i := by
  ext x
  simp only [mixedCell,mem_inter_iff,mem_iInter,Finset.mem_insert,forall_eq_or_imp]
  tauto

theorem mixedCell_insert_negative [DecidableEq ι] {Ω : Type*}
    (D : ι → Set Ω) (P N : Finset ι) (i : ι) :
    mixedCell D P (insert i N) = mixedCell D P N \ D i := by
  ext x
  simp only [mixedCell,mem_inter_iff,mem_iInter,Finset.mem_insert,forall_eq_or_imp,
    mem_compl_iff,Set.mem_sdiff]
  tauto

/-- Exact all-positive joint masses determine every finite mixed cell.
The subtraction uses finite *actual* masses, so no cancellation at ∞
is smuggled into the proof. -/
theorem mixedCell_mass_eq
    (μ : Measure X) [IsFiniteMeasure μ] (ν : Measure Y) [IsFiniteMeasure ν]
    (A : ι → Set X) (B : ι → Set Y)
    (hA : ∀ i, MeasurableSet (A i)) (hB : ∀ i, MeasurableSet (B i))
    (hpos : ∀ F : Finset ι, μ (⋂ i ∈ F, A i) = ν (⋂ i ∈ F, B i)) :
    ∀ P N : Finset ι, μ (mixedCell A P N) = ν (mixedCell B P N) := by
  classical
  have hR (N : Finset ι) : ∀ P : Finset ι,
      μ.real (mixedCell A P N) = ν.real (mixedCell B P N) := by
    induction N using Finset.induction_on with
    | empty =>
        intro P
        simp only [mixedCell_empty_negative,Measure.real,hpos P]
    | @insert i N hi ih =>
        intro P
        have hleft := measureReal_inter_add_sdiff (μ := μ) (s := mixedCell A P N) (hA i)
        have hright := measureReal_inter_add_sdiff (μ := ν) (s := mixedCell B P N) (hB i)
        rw [← mixedCell_insert_positive,← mixedCell_insert_negative] at hleft hright
        rw [ih P, ih (insert i P)] at hleft
        exact add_left_cancel (hleft.trans hright.symm)
  exact fun P N => (measureReal_eq_measureReal_iff
    (measure_ne_top μ _) (measure_ne_top ν _)).mp (hR N P)

end MixedCells

section Profiles

variable {ι : Type*} [Fintype ι] {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

noncomputable def finiteClopenProfile {Ω : Type*} (D : ι → Set Ω) (x : Ω) (i : ι) : Bool := by
  classical
  exact if x ∈ D i then true else false

omit [Fintype ι] in
theorem finiteClopenProfile_measurable {Ω : Type*} [MeasurableSpace Ω]
    (D : ι → Set Ω) (hD : ∀ i, MeasurableSet (D i)) :
    Measurable (finiteClopenProfile D) := by
  classical
  exact measurable_pi_iff.mpr fun i => Measurable.ite (hD i) measurable_const measurable_const

theorem finiteClopenProfile_fibre {Ω : Type*} (D : ι → Set Ω) (w : ι → Bool) :
    finiteClopenProfile D ⁻¹' ({w} : Set (ι → Bool)) =
      mixedCell D (Finset.univ.filter (fun i => w i = true))
        (Finset.univ.filter (fun i => w i = false)) := by
  classical
  ext x
  constructor
  · intro hx
    have h : finiteClopenProfile D x = w := hx
    refine ⟨mem_iInter.mpr fun i => mem_iInter.mpr fun hi => ?_,
      mem_iInter.mpr fun i => mem_iInter.mpr fun hi => ?_⟩
    · have hw : w i = true := (Finset.mem_filter.mp hi).2
      have hwi := congrFun h i
      by_contra hn
      simp [finiteClopenProfile,hn,hw] at hwi
    · have hw : w i = false := (Finset.mem_filter.mp hi).2
      have hwi := congrFun h i
      intro hn
      simp [finiteClopenProfile,hn,hw] at hwi
  · intro hx
    change finiteClopenProfile D x = w
    funext i
    cases hi : w i with
    | false =>
      have hh := mem_iInter.mp (mem_iInter.mp hx.2 i) (Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩)
      simp [finiteClopenProfile,show x ∉ D i from hh]
    | true =>
      have hh := mem_iInter.mp (mem_iInter.mp hx.1 i) (Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩)
      simp [finiteClopenProfile,hh]

/-- The same physical Boolean word has the same singleton mass on both
sides; the inputs are the original event families and actual finite laws. -/
theorem finiteClopenProfile_map_apply_singleton_eq
    (μ : Measure X) [IsFiniteMeasure μ] (ν : Measure Y) [IsFiniteMeasure ν]
    (A : ι → Set X) (B : ι → Set Y)
    (hA : ∀ i, MeasurableSet (A i)) (hB : ∀ i, MeasurableSet (B i))
    (hpos : ∀ F : Finset ι, μ (⋂ i ∈ F, A i) = ν (⋂ i ∈ F, B i)) (w : ι → Bool) :
    (μ.map (finiteClopenProfile A)) {w} = (ν.map (finiteClopenProfile B)) {w} := by
  rw [Measure.map_apply (finiteClopenProfile_measurable A hA) (measurableSet_singleton w),
    Measure.map_apply (finiteClopenProfile_measurable B hB) (measurableSet_singleton w),
    finiteClopenProfile_fibre,finiteClopenProfile_fibre]
  exact mixedCell_mass_eq μ ν A B hA hB hpos _ _

/-- No independence is invoked. This is the exact shared law of a real
host/source observation vector, derived from all their intersections. -/
theorem finiteClopenProfile_map_eq
    (μ : Measure X) [IsFiniteMeasure μ] (ν : Measure Y) [IsFiniteMeasure ν]
    (A : ι → Set X) (B : ι → Set Y)
    (hA : ∀ i, MeasurableSet (A i)) (hB : ∀ i, MeasurableSet (B i))
    (hpos : ∀ F : Finset ι, μ (⋂ i ∈ F, A i) = ν (⋂ i ∈ F, B i)) :
    μ.map (finiteClopenProfile A) = ν.map (finiteClopenProfile B) := by
  exact Measure.ext_of_singleton (finiteClopenProfile_map_apply_singleton_eq μ ν A B hA hB hpos)

end Profiles



section MarkedFiniteIntersections

variable {ι S W Y : Type*}
variable [MeasurableSpace S] [MeasurableSpace W] [MeasurableSpace Y]

/-- The lattice meet of two restrictions of the *same* measure is their
true set intersection. This uses no density, regularity or countable basis. -/
theorem original_sameMeasure_restrict_inter_eq_inf
    (m : Measure W) {A B : Set W} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    m.restrict (A ∩ B) = m.restrict A ⊓ m.restrict B := by
  apply le_antisymm
  · exact le_inf (Measure.restrict_mono_set m inter_subset_left)
      (Measure.restrict_mono_set m inter_subset_right)
  · let u := m.restrict A ⊓ m.restrict B
    have h₁ : u ≤ m.restrict A := inf_le_left
    have h₂ : u ≤ m.restrict B := inf_le_right
    have aeA : ∀ᵐ w ∂u, w ∈ A :=
      (ae_restrict_mem (μ := m) hA).filter_mono (ae_mono h₁)
    have aeB : ∀ᵐ w ∂u, w ∈ B :=
      (ae_restrict_mem (μ := m) hB).filter_mono (ae_mono h₂)
    have aeAB : ∀ᵐ w ∂u, w ∈ A ∩ B := aeA.and aeB
    change u ≤ m.restrict (A ∩ B)
    calc
      u = u.restrict (A ∩ B) := (Measure.restrict_eq_self_of_ae_mem aeAB).symm
      _ ≤ m.restrict (A ∩ B) :=
        Measure.restrict_mono_measure (h₁.trans Measure.restrict_le_self) _

private theorem intersect_insert [DecidableEq ι] {V : Type*}
    (A : ι → Set V) (i : ι) (J : Finset ι) :
    (⋂ j ∈ insert i J, A j) = A i ∩ ⋂ j ∈ J, A j := by
  ext x
  simp only [mem_iInter, Finset.mem_insert, forall_eq_or_imp, mem_inter_iff]

/-- Given the original lattice action on restrictions of the source reference,
finitely many host reads retain their exact physical intersection after a
target base cut. The output remains a restriction of the same host measure. -/
theorem original_sameHost_finiteMarkedRestrict
    (m : Measure W) (R : Set S → Measure W)
    (A : ι → Set S) (E : ι → Set W) (C : ι → Set Y)
    (hA : ∀ i, MeasurableSet (A i)) (hE : ∀ i, MeasurableSet (E i))
    (hC : ∀ i, MeasurableSet (C i)) {q : W → Y} (hq : Measurable q)
    (hR₀ : R Set.univ = m)
    (hRmeet : ∀ s t, MeasurableSet s → MeasurableSet t → R (s ∩ t) = R s ⊓ R t)
    (hRead : ∀ i, m.restrict (E i) = R (A i)) (J : Finset ι) :
    m.restrict (⋂ i ∈ J, E i ∩ q ⁻¹' C i) =
      (R (⋂ i ∈ J, A i)).restrict (q ⁻¹' (⋂ i ∈ J, C i)) := by
  classical
  have unmarked (J₀ : Finset ι) :
      m.restrict (⋂ i ∈ J₀, E i) = R (⋂ i ∈ J₀, A i) := by
    induction J₀ using Finset.induction_on with
    | empty => simpa using hR₀.symm
    | @insert i J₀ _ ih =>
      rw [intersect_insert, intersect_insert,
        original_sameMeasure_restrict_inter_eq_inf m (hE i) (J₀.measurableSet_biInter (fun j _ => hE j)),
        hRmeet _ _ (hA i) (J₀.measurableSet_biInter (fun j _ => hA j)), hRead i, ih]
  have hSet : (⋂ i ∈ J, E i ∩ q ⁻¹' C i) =
      (q ⁻¹' (⋂ i ∈ J, C i)) ∩ (⋂ i ∈ J, E i) := by
    ext w
    simp only [mem_iInter, mem_inter_iff, mem_preimage]
    exact ⟨fun h => ⟨fun i hi => (h i hi).2, fun i hi => (h i hi).1⟩,
      fun h i hi => ⟨h.2 i hi, h.1 i hi⟩⟩
  rw [hSet, ← Measure.restrict_restrict
    (hq (J.measurableSet_biInter (fun i _ => hC i))), unmarked]

/-- Apply the exact checked mixed/profile constructor to the same marked host
reference. The last input is a check on the actual common channel, with no
additional measure constructed here. -/
theorem original_sameHost_markedProfile_from_projected_restrictions
    {U : Type*} [MeasurableSpace U] [Fintype ι]
    (ρ : Measure U) [IsFiniteMeasure ρ] (m : Measure W) [IsFiniteMeasure m]
    (R : Set S → Measure W) (D : ι → Set U)
    (A : ι → Set S) (E : ι → Set W) (C : ι → Set Y)
    (hD : ∀ i, MeasurableSet (D i))
    (hA : ∀ i, MeasurableSet (A i)) (hE : ∀ i, MeasurableSet (E i))
    (hC : ∀ i, MeasurableSet (C i)) {q : W → Y} (hq : Measurable q)
    (hR₀ : R Set.univ = m)
    (hRmeet : ∀ s t, MeasurableSet s → MeasurableSet t → R (s ∩ t) = R s ⊓ R t)
    (hRead : ∀ i, m.restrict (E i) = R (A i))
    (hMass : ∀ J : Finset ι, ρ (⋂ i ∈ J, D i) =
      ((R (⋂ i ∈ J, A i)).map q) (⋂ i ∈ J, C i)) :
    ρ.map (finiteClopenProfile D) =
      m.map (finiteClopenProfile (fun i => E i ∩ q ⁻¹' C i)) := by
  apply finiteClopenProfile_map_eq ρ m D _ hD (fun i => (hE i).inter (hq (hC i)))
  intro J
  calc
    ρ (⋂ i ∈ J, D i) = ((R (⋂ i ∈ J, A i)).map q) (⋂ i ∈ J, C i) := hMass J
    _ = (R (⋂ i ∈ J, A i)) (q ⁻¹' (⋂ i ∈ J, C i)) :=
      Measure.map_apply hq (J.measurableSet_biInter (fun i _ => hC i))
    _ = ((R (⋂ i ∈ J, A i)).restrict (q ⁻¹' (⋂ i ∈ J, C i))) Set.univ :=
      (Measure.restrict_apply_univ _).symm
    _ = m (⋂ i ∈ J, E i ∩ q ⁻¹' C i) :=
      (congrArg (fun w : Measure W => w Set.univ)
        (original_sameHost_finiteMarkedRestrict m R A E C hA hE hC hq hR₀ hRmeet hRead J)).symm.trans
        (Measure.restrict_apply_univ _)

end MarkedFiniteIntersections

#print axioms original_sameMeasure_restrict_inter_eq_inf
#print axioms original_sameHost_finiteMarkedRestrict
#print axioms original_sameHost_markedProfile_from_projected_restrictions

end InvariantsAndUniversality.MeasureGeometry.ChangingBase1143
