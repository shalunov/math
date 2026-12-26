import IU1075Whole

/-! The identity specialization of §10.7.5. Keep the actual subgroup
conjugation relation fixed in the conclusion for arbitrary Borel sources. -/
namespace IU1075
open MeasureTheory MulAction Function Set
open InvariantsUniversality.JPCube (Cantor)
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic

variable {G Q : Type} [Group G] [Group Q] [Countable G] [Countable Q]

theorem trivial_kernel (K : Type) [Group K] [Subsingleton K] : Amenable K := by
  intro E ε hε
  refine ⟨{1},Finset.singleton_nonempty _,?_⟩
  intro g _
  have hg : g = 1 := Subsingleton.elim _ _
  rw [hg]
  have h : overlap ({1} : Finset K) 1 = {1} := by ext; simp [overlap]
  rw [h,Finset.card_singleton]
  simpa using hε

theorem identity_amenable (G : Type) [Group G] : Amenable (MonoidHom.id G).ker := by
  rw [MonoidHom.ker_id]
  exact trivial_kernel _

theorem stabilizer_thin_iff {X : Type} [MeasurableSpace X] [StandardBorelSpace X]
    [MulAction G X] [MeasurableConstSMul G X] (f : Cantor → X)
    (mf : Measurable f) (hom : ∀ x y, actualTapeDegreeSame x y → f x ∈ orbit G (f y)) :
    ThinOnCone f ↔ ThinOnCone (fun x => stabilizer G (f x)) := by
  simpa only [Subgroup.map_id] using thin_iff (MonoidHom.id G) surjective_id
    (identity_amenable G) f mf hom

def WeakConjugation (G : Type) [Group G] : Prop :=
  ∀ (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y] (E : Y → Y → Prop),
    Equivalence E → MeasurableSet {p : Y × Y | E p.1 p.2} →
    (∀ y, {z | E y z}.Countable) →
    ∃ f : Y → Subgroup G, Measurable f ∧ (∀ H, {y | f y = H}.Countable) ∧
      ∀ y z, E y z → f y ∈ orbit G (f z)

theorem conjugation_witness (π : G →* Q) (onto : Surjective π)
    (amen : Amenable π.ker) (weak : WeakActionUniversal G) : WeakConjugation Q := by
  obtain ⟨X,mX,sX,act,mact,u⟩ := weak
  obtain ⟨f,mf,cf,hf⟩ := u Cantor actualTapeDegreeSame actualTapeDegreeSame_equivalence
    actualTapeDegreeSame_borel actualTapeDegreeSame_countable
  have thin : ThinOnCone f := ⟨fun _ => false,fun x => (cf x).mono fun _ h => h.2⟩
  obtain ⟨b,hb⟩ := forward π onto amen f mf hf thin
  intro Y _ _ E he me ce
  obtain ⟨w,mw,iw,hw⟩ := into_turing E he me ce
  let l := physicalInterleaveTape b ∘ w
  have ml : Measurable l := (actualFixedSection_measurable false b).comp mw
  have il : Injective l := (actualFixedSection_injective false b).comp iw
  refine ⟨projected π ∘ f ∘ l,(projected_borel π).comp (mf.comp ml),
    fun H => ((hb H).preimage il).mono ?_,?_⟩
  · intro y hy
    exact ⟨physicalInterleaveTape_left_reduces b (w y),hy⟩
  intro y z yz
  obtain ⟨h,k⟩ := hw y z yz
  exact projected_hom π hf _ _
    ⟨physicalInterleaveTape_least (physicalInterleaveTape_left_reduces b (w z))
      (physicalTapeReducesTo_trans h (physicalInterleaveTape_right_reduces b (w z))),
      physicalInterleaveTape_least (physicalInterleaveTape_left_reduces b (w y))
      (physicalTapeReducesTo_trans k (physicalInterleaveTape_right_reduces b (w y)))⟩

theorem identity_quotient (G : Type) [Group G] [Countable G] :
    WeakActionUniversal G ↔ WeakConjugation G :=
  ⟨conjugation_witness (MonoidHom.id G) surjective_id (identity_amenable G),
    fun h => ⟨Subgroup G,sigmaMeasurable,sigmaStandard,conjugation,measurableConjugation,h⟩⟩

end IU1075
