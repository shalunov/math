import IU11121Shared

/-! A single sampling rule is chosen before quantification over first
marginals. The color and the support exceptions give both directions of
the countability test on actual Borel events. -/
open Set Cardinal Function MeasureTheory ProbabilityTheory unitInterval
namespace IU11121.Colored
variable {X Y J : Type} [MeasurableSpace X] [MeasurableSpace Y]

def active (Q : Kernel X Y) (D : Set (X × Y)) : Set X :=
  {x | Q x (Prod.mk x ⁻¹' D) ≠ 0}

def read (f : X → Y) (D : Set (X × Y)) : Set X := {x | (x,f x) ∈ D}

theorem active_measurable (Q : Kernel X Y) [IsMarkovKernel Q] {D : Set (X × Y)}
    (h : MeasurableSet D) : MeasurableSet (active Q D) :=
  (Kernel.measurable_kernel_prodMk_left (κ := Q) h) (measurableSet_singleton 0).compl

theorem active_iff (Q : Kernel X Y) [IsMarkovKernel Q] (μ : Measure X) [IsProbabilityMeasure μ]
    {D : Set (X × Y)} (h : MeasurableSet D) :
    (μ ⊗ₘ Q) D = 0 ↔ μ (active Q D) = 0 := by
  rw [Measure.compProd_apply h, lintegral_eq_zero_iff
    (Kernel.measurable_kernel_prodMk_left h)]
  exact ae_iff

theorem supporting [StandardBorelSpace X] {S : Set X}
    (h : MeasurableSet S) (big : ¬S.Countable) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ NullSingletonClass μ ∧ μ S = 1 := by
  have hi : ¬ Countable I := by
    intro hc
    have bad := (countable_univ (α := I)).measure_zero (volume : Measure I)
    rw [measure_univ] at bad
    exact one_ne_zero bad
  let := h.standardBorel
  let e : I ≃ᵐ S := PolishSpace.measurableEquivOfNotCountable hi big
  let f : I → X := fun z => (e z).val
  have mf : Measurable f := measurable_subtype_coe.comp e.measurable
  have inj : Injective f := Subtype.val_injective.comp e.injective
  refine ⟨volume.map f,?_,?_,?_⟩
  · constructor
    rw [Measure.map_apply mf MeasurableSet.univ, preimage_univ, measure_univ]
  · constructor
    intro x
    rw [Measure.map_apply mf (measurableSet_singleton x)]
    exact ((countable_singleton x).preimage inj).measure_zero _
  · have eq : f ⁻¹' S = Set.univ := Set.eq_univ_of_forall fun z => (e z).property
    rw [Measure.map_apply mf h, eq, measure_univ]

theorem common_ideal [StandardBorelSpace X] (Q : Kernel X Y) [IsMarkovKernel Q]
    {D : Set (X × Y)} (h : MeasurableSet D) :
    (active Q D).Countable ↔
      ∀ μ : Measure X, IsProbabilityMeasure μ → NullSingletonClass μ → (μ ⊗ₘ Q) D = 0 := by
  constructor
  · intro hsmall μ hp hn
    exact (active_iff Q μ h).mpr (hsmall.measure_zero μ)
  · intro all
    by_contra big
    obtain ⟨μ,hp,hn,pos⟩ := supporting (active_measurable Q h) big
    exact one_ne_zero (pos.symm.trans ((active_iff Q μ h).mp (all μ hp hn)))

def UniversalTrace (Q : Kernel X Y) (f : X → Y) : Prop :=
  ∀ D : Set (X × Y), MeasurableSet D →
    (read f D \ active Q D).Countable ∧
    ((read f D).Countable ↔ (active Q D).Countable)

theorem readout [StandardBorelSpace Y] [Nonempty Y] {s : X → I} {col : X → J}
    (hcol : ¬ Countable J) (seed : ColoredSeed s col) (Q : Kernel X Y) [IsMarkovKernel Q] :
    ∃ T : X → I → Y, Measurable (uncurry T) ∧ (∀ x, volume.map (T x) = Q x) ∧
      UniversalTrace Q (fun x => T x (s x)) := by
  obtain ⟨T,mt,law⟩ := Q.exists_measurable_map_eq_unitInterval
  refine ⟨T,mt,law,?_⟩
  intro D mD
  let F : X × I → X × Y := fun z => (z.1, T z.1 z.2)
  let E := F ⁻¹' D
  let f (x : X) := T x (s x)
  have mE : MeasurableSet E := mD.preimage (measurable_fst.prodMk mt)
  have sec (x : X) : volume (Prod.mk x ⁻¹' E) = Q x (Prod.mk x ⁻¹' D) := by
    have ms : Measurable (T x) := mt.comp measurable_prodMk_left
    rw [← law x, Measure.map_apply ms (measurable_prodMk_left mD)]
    rfl
  have off : (read f D \ active Q D).Countable := by
    apply (seed.2 E mE).mono
    rintro x ⟨hx,hn⟩
    exact ⟨hx,(sec x).trans (not_not.mp hn)⟩
  refine ⟨off,?_,?_⟩
  · intro small
    by_contra big
    have many : ¬(live E).Countable := by
      intro h
      exact big (h.mono (fun x hx => fun z => hx ((sec x).symm.trans z)))
    have surj : col '' (read f D) = Set.univ := by
      apply Set.eq_univ_of_forall
      intro j
      obtain ⟨x,he,hit⟩ := seed.1 E mE many j
      exact ⟨x,hit,he⟩
    have hc : (col '' (read f D)).Countable := small.image col
    rw [surj] at hc
    exact hcol (countable_univ_iff.mp hc)
  · intro sc
    exact (off.union sc).mono (fun x hx => (Classical.em (x ∈ active Q D)).elim
      Or.inr (fun hn => Or.inl ⟨hx,hn⟩))

#print axioms common_ideal
#print axioms readout
end IU11121.Colored
