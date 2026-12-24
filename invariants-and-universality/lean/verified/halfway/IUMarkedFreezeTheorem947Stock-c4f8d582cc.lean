import IUMarkedFreezeEOneNotCountableRangesStock
import MarkedRank

namespace InvariantsUniversality.MarkedFreeze

open Set Function MeasureTheory
open MarkedRoster (Base Marked T)
open JPCube (Cantor)

def BorelRed {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (A : X → X → Prop) (B : Y → Y → Prop) : Prop :=
  ∃ f : X → Y, Measurable f ∧ ∀ x y, A x y ↔ B (f x) (f y)

def EOneThree (x y : Matrix × Matrix) : Prop :=
  EOne x.1 y.1 ∧ CubeTrace.E3 x.2 y.2

def actualTPower (p q : MarkedRows) : Prop := ∀ r, T (p r) (q r)

theorem marked_to_eOneThree : BorelRed T.r EOneThree := by
  obtain ⟨v,hv,_,hVR⟩ := MarkedRoster.exists_embedding_base_to_EThree
  let p : Marked → Matrix × Matrix := fun x => (x.val.2,v x.val.1)
  refine ⟨p,(measurable_snd.comp measurable_subtype_coe).prodMk
    (hv.comp (measurable_fst.comp measurable_subtype_coe)),?_⟩
  intro x y
  exact and_comm.trans (and_congr_right fun _ => hVR x.val.1 y.val.1)

theorem marked_not_eThree : ¬ BorelRed T.r CubeTrace.E3 := by
  rintro ⟨f,hf,hEq⟩
  obtain ⟨e,he,hR⟩ := MarkedRoster.exists_reduction_eThree_to_epi
  exact FreshMarked.marked_not_epi ⟨e ∘ f,he.comp hf,fun x y => (hEq x y).trans (hR _ _)⟩

theorem eOne_not_marked : ¬ BorelRed EOne T.r := by
  rintro ⟨f,hf,hEq⟩
  obtain ⟨e,he,hR⟩ := MarkedRank.marked_to_jOne
  exact eOne_not_countableRanges ⟨e ∘ f,he.comp hf,fun x y => (hEq x y).trans (hR _ _)⟩

theorem marked_power_not_eOneThree : ¬ BorelRed actualTPower EOneThree := by
  rintro ⟨f,hf,hEq⟩
  let E : Setoid Matrix := ⟨CubeTrace.E3,MarkedRoster.eThree_equivalence⟩
  let G : Setoid Matrix := ⟨EOne,MarkedRoster.eventuallyEqual_equivalence⟩
  exact marked_countable_product_not_prod E G MarkedRoster.measurableSet_eventuallyEqual
    MarkedRoster.exists_reduction_eThree_to_epi eThree_not_eOne
      ⟨Prod.swap ∘ f,measurable_swap.comp hf,fun p q => (hEq p q).trans and_comm⟩

/-- Corollary 9.4.7 (mr:kanovei-cone) with its actual marked witness T.
The countable-power nonclosure refers to the lower cone of E₁ × E₃,
not to nonclosure of the whole meager spectrum. -/
theorem kanovei_stronger_dichotomy_counterexample :
    MeasurableSet {p : Marked × Marked | T p.1 p.2} ∧
    BorelRed T.r EOneThree ∧ ¬ BorelRed T.r CubeTrace.E3 ∧
    ¬ BorelRed EOne T.r ∧ ¬ BorelRed actualTPower EOneThree :=
  ⟨MarkedRoster.measurableSet_T,marked_to_eOneThree,marked_not_eThree,
    eOne_not_marked,marked_power_not_eOneThree⟩

#print axioms kanovei_stronger_dichotomy_counterexample
end InvariantsUniversality.MarkedFreeze
