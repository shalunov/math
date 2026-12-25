import IUGregoryBorelActualPairAtomShapes
import IUGregoryActualGammaRawNumeralDecoder
import IUGregoryActualRawBorelTestSetCalculus
import Mathlib.Data.Set.Countable

namespace InvariantsUniversality.GregoryFragment
open Set Function MeasureTheory
open scoped Classical
universe gammaLocalHeaderX

section
variable {X : Type gammaLocalHeaderX} [MeasurableSpace X]
variable (E : X→ℕ→ℕ→Bool) (hE : ∀ a b,Measurable (fun z=>E z a b))
variable (nums : X→ℕ→ℕ) (mNum : ∀ i,Measurable (fun z=>nums z i))
variable (chart : X→List ℕ→ℕ) (mChart : ∀ w,Measurable (fun z=>chart z w))
include hE mNum mChart

private theorem gammaLocal_equalHeader_borel (w : List ℕ) (n i j : ℕ) :
    MeasurableSet {z | ∃ hi : i<n,∃ hj : j<n,
      TypedRawAtomTape (E:=E z) (nums z) (chart z w) (nums z 0) (nums z 0)
        ![⟨i,hi⟩,⟨j,hj⟩]} := by
  by_cases hi : i<n
  · by_cases hj : j<n
    · have eq : {z | ∃ hi' : i<n,∃ hj' : j<n,
          TypedRawAtomTape (E:=E z) (nums z) (chart z w) (nums z 0) (nums z 0)
            ![⟨i,hi'⟩,⟨j,hj'⟩]} =
          {z | TypedRawAtomTape (E:=E z) (nums z) (chart z w) (nums z 0) (nums z 0)
            ![⟨i,hi⟩,⟨j,hj⟩]} := by
        ext z
        exact ⟨fun ⟨_,_,h⟩=>h,fun h=>⟨hi,hj,h⟩⟩
      rw [eq]
      exact raw_typed_atom_borel E hE nums mNum (fun z=>chart z w) (fun z=>nums z 0) (fun z=>nums z 0)
        (mChart w) (mNum 0) (mNum 0) ![⟨i,hi⟩,⟨j,hj⟩]
    · have p (z : X) : ¬ (∃ hi' : i<n,∃ hj' : j<n,
          TypedRawAtomTape (E:=E z) (nums z) (chart z w) (nums z 0) (nums z 0)
            ![⟨i,hi'⟩,⟨j,hj'⟩]) :=
        fun ⟨_,hj',_⟩=>hj hj'
      exact (RawBorelTest.constTest (Z:=X) False).of_pointwise (fun z=>⟨False.elim,p z⟩)
  · have p (z : X) : ¬ (∃ hi' : i<n,∃ hj' : j<n,
        TypedRawAtomTape (E:=E z) (nums z) (chart z w) (nums z 0) (nums z 0)
          ![⟨i,hi'⟩,⟨j,hj'⟩]) :=
      fun ⟨hi',_,_⟩=>hi hi'
    exact (RawBorelTest.constTest (Z:=X) False).of_pointwise (fun z=>⟨False.elim,p z⟩)

private theorem gammaLocal_relationHeader_borel
    (w : List ℕ) (n arity label : ℕ) (args : List ℕ) :
    MeasurableSet {z | ∃ e : Fin arity→Fin n,List.ofFn (fun i=>(e i).val)=args ∧
      TypedRawAtomTape (E:=E z) (nums z) (chart z w) (nums z 0) (nums z (label+1)) e} :=
  RawBorelTest.existsTest fun e=>RawBorelTest.conjunction (RawBorelTest.constTest _)
    (raw_typed_atom_borel E hE nums mNum (fun z=>chart z w) (fun z=>nums z 0) (fun z=>nums z (label+1))
      (mChart w) (mNum 0) (mNum (label+1)) e)

private theorem gammaLocal_conjunctionHeader_borel (w : List ℕ) :
    MeasurableSet {z | ∃ c,ModelsSetPair (rawMem (E z)) (chart z w) (nums z 3) c ∧
      ∀ r,rawMem (E z) r c↔∃ i,chart z (w++[i])=r} := by
  refine RawBorelTest.existsTest fun c=>RawBorelTest.conjunction
    (raw_model_pair_borel E hE (fun z=>chart z w) (fun z=>nums z 3) (fun _=>c)
       (mChart w) (mNum 3) measurable_const) ?_
  refine RawBorelTest.allTest fun r=>RawBorelTest.iffTest
    (measurableSet_rawMem_varying E (fun _=>r) (fun _=>c) hE measurable_const measurable_const) ?_
  refine RawBorelTest.existsTest fun i=>?_
  change MeasurableSet ((fun z=>chart z (w++[i])) ⁻¹' {r})
  exact (measurableSet_singleton r).preimage (mChart (w++[i]))

/-- The *same* raw numeric test, with exactly the physical atoms,
binder, and the whole conjunction roster. Fixed digit first. -/
theorem rawGammaNumeralAddressLocalCheck_fixedDigit_borel (w : List ℕ) (d : ℕ) :
    MeasurableSet {z | RawGammaNumeralAddressLocalCheck (E:=E z) (nums z) (chart z) w d} := by
  cases d with
  | zero => exact RawBorelTest.constTest True
  | succ d =>
    simp only [RawGammaNumeralAddressLocalCheck]
    split
    · exact gammaLocal_equalHeader_borel E hE nums mNum chart mChart w _ _ _
    · exact gammaLocal_relationHeader_borel E hE nums mNum chart mChart w _ _ _ _
    · exact raw_model_pair_borel E hE (fun z=>chart z w) (fun z=>nums z 1) (fun z=>chart z (w++[0]))
        (mChart w) (mNum 1) (mChart (w++[0]))
    · exact gammaLocal_conjunctionHeader_borel E hE nums mNum chart mChart w
    · exact raw_model_pair_borel E hE (fun z=>chart z w) (fun z=>nums z 2) (fun z=>chart z (w++[0]))
        (mChart w) (mNum 2) (mChart (w++[0]))
    · exact RawBorelTest.constTest False

theorem rawGammaNumeralAddressLocalCheck_borel (w : List ℕ) (d : X→ℕ) (mD : Measurable d) :
    MeasurableSet {z | RawGammaNumeralAddressLocalCheck (E:=E z) (nums z) (chart z) w (d z)} := by
  have eq : {z | RawGammaNumeralAddressLocalCheck (E:=E z) (nums z) (chart z) w (d z)} =
      ⋃ k : ℕ,(d ⁻¹' {k}) ∩
        {z | RawGammaNumeralAddressLocalCheck (E:=E z) (nums z) (chart z) w k} := by
    ext z
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_preimage,Set.mem_singleton_iff]
    exact ⟨fun h=>⟨d z,rfl,h⟩,fun ⟨k,hk,h⟩=>hk.symm ▸ h⟩
  rw [eq]
  exact MeasurableSet.iUnion fun k=>((measurableSet_singleton k).preimage mD).inter
    (rawGammaNumeralAddressLocalCheck_fixedDigit_borel E hE nums mNum chart mChart w k)

/-- Countable visible positivity test of the candidate local chart,
with any literal Borel source of numerical digits. This is not WF,
a claim that all the environment/saturation predicates are Borel,
or Borel choice of a chart. -/
theorem rawGammaNumeralAddressChart_borel
    (digit : X→List ℕ→ℕ) (mDigit : ∀ w,Measurable (fun z=>digit z w)) :
    MeasurableSet {z | ∀ w,RawGammaNumeralAddressLocalCheck (E:=E z) (nums z) (chart z) w
      (digit z w)} :=
  RawBorelTest.allTest fun w=>
    rawGammaNumeralAddressLocalCheck_borel E hE nums mNum chart mChart w _ (mDigit w)

end
end InvariantsUniversality.GregoryFragment
#print axioms InvariantsUniversality.GregoryFragment.rawGammaNumeralAddressChart_borel
