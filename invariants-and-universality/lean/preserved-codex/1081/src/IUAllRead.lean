import IU1071Corrected
import IUActualGround
import IUCore

/-!
# Weak universality and recovery of an arbitrary real

The source used here is Turing equivalence on all of Cantor space.
The two target filters in the decoder are actual generics. The external
numberings of conditions and ground tables need not belong to the ground.
-/

set_option autoImplicit false

noncomputable section
namespace IU1081

open IUActualGroundForcing IU1082 IU1071Corrected MeasureTheory Set Filter
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.InvariantChoice.FiniteSlices
open scoped Classical ENNReal

variable {M : ZFSet.{0}}

/-- A countable Borel equivalence relation on a standard Borel space. -/
structure CBER (X : Type) [MeasurableSpace X] [StandardBorelSpace X] where
  rel : X → X → Prop
  equiv : Equivalence rel
  borel : MeasurableSet {p : X × X | rel p.1 p.2}
  classes : ∀ x : X, {y : X | rel x y}.Countable

abbrev Generics (P : InternalForcing M) := {G : Set P.Conditions // Generic P G}

def E (P : InternalForcing M) (G H : Generics P) : Prop :=
  extension P G.val = extension P H.val

/-- The homomorphism is measurable for the subspace of actual generic filters. -/
def Reduces {X : Type} [MeasurableSpace X] [StandardBorelSpace X]
    (R : CBER X) (P : InternalForcing M) : Prop :=
  ∃ f : X → Generics P, Measurable f ∧
    (∀ G : Generics P, {x : X | f x = G}.Countable) ∧
    ∀ x y : X, R.rel x y → E P (f x) (f y)

def WeaklyUniversal (P : InternalForcing M) : Prop :=
  ∀ (X : Type) [MeasurableSpace X] [StandardBorelSpace X] (R : CBER X), Reduces R P

def turing : CBER Cantor where
  rel := actualTapeDegreeSame
  equiv := actualTapeDegreeSame_equivalence
  borel := actualTapeDegreeSame_borel
  classes := actualTapeDegreeSame_countable

theorem finite_case (P : InternalForcing M) [Finite P.Conditions] : ¬ Reduces turing P := by
  intro hu
  obtain ⟨f,_,count,_⟩ := hu
  have hc : (univ : Set Cantor).Countable :=
    (countable_iUnion count).mono fun x _ => mem_iUnion.mpr ⟨f x,rfl⟩
  let _ : NullSingletonClass fairHaar :=
    InvariantsUniversality.Chapter8.ClassHitTests.fairHaar_atomless
  exact one_ne_zero (measure_univ.symm.trans (hc.measure_zero fairHaar))

/-- The same enumeration gives total Borel maps on arbitrary subsets and
on arbitrary tapes, with simultaneous exact recovery for equivalent generics. -/
theorem countable_readers (P : InternalForcing M) (hM : ModelsGround M)
    [Countable P.Conditions] [Countable (GroundTable P)]
    (e : ℕ → P.Conditions) (he : Function.Surjective e) :
    ∃ t : ℕ → GroundTable P, Function.Surjective t ∧
      (∀ j, Measurable (readTable P (t j).val)) ∧
      (∀ j, Measurable (readTape P e (t j).val)) ∧
      ∀ G H : Set P.Conditions, Generic P G → Generic P H →
        extension P G = extension P H → ∃ j,
          readTable P (t j).val G = H ∧
          readTape P e (t j).val (setTape P e G) = setTape P e H := by
  let _ : Nonempty (GroundTable P) :=
    ⟨⟨_,(ground_table P hM P.carrier_mem).1,groundMembershipTable_subset P _⟩⟩
  obtain ⟨t,ht⟩ := exists_surjective_nat (GroundTable P)
  refine ⟨t,ht,fun j => measurable_readTable P _,fun j => measurable_readTape P e _,?_⟩
  intro G H hG hH h
  obtain ⟨_,τ,_,_,_,hτ,hr⟩ := same_extension_reader P hM hG hH h
  obtain ⟨j,hj⟩ := ht ⟨_,hτ,groundMembershipTable_subset P τ⟩
  refine ⟨j,?_,?_⟩
  · rw [hj]
    exact hr
  · rw [readTape_setTape P e he,hj]
    exact congrArg (setTape P e) hr

private theorem measurable_numbered (P : InternalForcing M) (e : ℕ → P.Conditions) :
    Measurable (setTape P e) := by
  refine measurable_pi_iff.mpr fun i => measurable_to_bool ?_
  change MeasurableSet {G : Set P.Conditions | setTape P e G i = true}
  simp only [setTape_true]
  exact measurableSet_setOfPred.mpr (measurable_set_mem (e i))

private theorem measurable_interleave (b : Cantor) : Measurable (physicalInterleaveTape b) := by
  refine measurable_pi_iff.mpr fun i => ?_
  by_cases hi : i % 2 = 0
  · simp only [physicalInterleaveTape,hi,ite_true]
    exact measurable_const
  · simp only [physicalInterleaveTape,hi,ite_false]
    exact measurable_pi_apply _

private theorem interleave_injective (b : Cantor) :
    Function.Injective (fun p : Cantor × Fin 1 => physicalInterleaveTape b p.1) := by
  intro p q h
  refine Prod.ext (funext fun i => ?_) (Subsingleton.elim _ _)
  have hd : (2*i+1)/2 = i := by omega
  simpa [physicalInterleaveTape,hd] using congrFun h (2*i+1)

private theorem numbered_fibres (P : InternalForcing M) (e : ℕ → P.Conditions)
    (he : Function.Surjective e) (f : Cantor → Generics P)
    (count : ∀ G : Generics P, {x : Cantor | f x = G}.Countable) (b q : Cantor) :
    {p : Cantor × Fin 1 | p.1 ∈ (univ : Set Cantor) ∧
      setTape P e (f (physicalInterleaveTape b p.1)).val = q}.Countable := by
  by_cases hq : ∃ G : Generics P, setTape P e G.val = q
  · obtain ⟨G,rfl⟩ := hq
    refine ((count G).preimage (interleave_injective b)).mono ?_
    rintro p ⟨_,h⟩
    apply Subtype.ext
    simpa only [tapeSet_setTape P e he] using congrArg (tapeSet P e) h
  · exact countable_empty.mono fun p h => (hq ⟨_,h.2⟩).elim

/-- Every real is the output of a finite table applied to two records
from generic filters yielding a single actual extension. -/
theorem successful (P : InternalForcing M) (hM : ModelsGround M)
    [Countable P.Conditions] [Countable (GroundTable P)]
    (hu : Reduces turing P) (b : Cantor) :
    ∃ e : ℕ → P.Conditions, Function.Surjective e ∧
      ∃ (t : ℕ → GroundTable P) (n : ℕ) (T : Table n)
        (G H : Set P.Conditions) (d d' : Bool) (u u' : ℕ),
        Generic P G ∧ Generic P H ∧ extension P G = extension P H ∧
        totalDecode (fun j => readTape P e (t j).val) T
          (taggedPhysicalRecord d u (setTape P e G),
           taggedPhysicalRecord d' u' (setTape P e H)) = b := by
  obtain ⟨f,hf,count,hom⟩ := hu
  obtain ⟨e,he⟩ := exists_numbering P (f b).property
  obtain ⟨t,_,_,ht,cover⟩ := countable_readers P hM e he
  let θ := fun j => readTape P e (t j).val
  let a := physicalArithmeticAddress
  let s := physicalLetterDigits.symm
  let g (w : Cantor) := f (physicalInterleaveTape b w)
  let y (p : Cantor × Fin 1) := setTape P e (g p.1).val
  have hy : Measurable y :=
    (measurable_numbered P e).comp (measurable_subtype_coe.comp
      (hf.comp ((measurable_interleave b).comp measurable_fst)))
  obtain ⟨tag,_,_,decode,_⟩ := printed_finite_readout_10_7_1 (k := 1)
    Nat.one_pos a s univ MeasurableSet.univ (by simp) y
    (hy.comp measurable_subtype_coe) (numbered_fibres P e he f count b)
  have edges : ∀ᵐ w ∂fairHaar, ∀ (i : Fin 1) (l : Fin 64), ∃ (j : ℕ) (r : Fin 1),
      θ j (y (w,i)) = y (physicalFreeGroupChild a (s l) w,r) := by
    apply ae_of_all
    intro w i l
    let z := physicalFreeGroupChild a (s l) w
    have h : E P (g w) (g z) :=
      hom _ _ (actualTapeDegreeSame_equivalence.symm (physicalArithmeticShift_join_sameTuring b w (s l)))
    obtain ⟨j,_,hj⟩ := cover _ _ (g w).property (g z).property h
    exact ⟨j,0,hj⟩
  obtain ⟨n,T,_,works⟩ := decode θ ht edges (1/64)
    (ENNReal.div_pos one_ne_zero (by norm_num)) (by norm_num)
  let c := physicalRosterInitialMask b
  obtain ⟨B,_,hb,read⟩ := works c
  have hs : fairHaar B < 1 := hb.trans_lt (by
    rw [one_div, ← div_eq_mul_inv, ENNReal.div_lt_iff (by simp) (by simp)]
    norm_num)
  obtain ⟨w,hw⟩ : ∃ w, w ∉ B := by
    by_contra! hall
    rw [Set.eq_univ_of_forall hall,measure_univ] at hs
    exact lt_irrefl _ hs
  let v := physicalRosterMask a c w
  have h : E P (g w) (g v) :=
    hom _ _ (actualTapeDegreeSame_equivalence.symm (physicalArithmeticMask_join_sameTuring b w))
  refine ⟨e,he,t,n,T,(g w).val,(g v).val,w (a.symm (0,1)),v (a.symm (0,1)),
    tag (w,0),tag (v,0),(g w).property,(g v).property,h,?_⟩
  exact funext fun m => ((read w hw).2.2 0 0 m).trans (physicalRosterInitialMask_bits b m)

end IU1081
