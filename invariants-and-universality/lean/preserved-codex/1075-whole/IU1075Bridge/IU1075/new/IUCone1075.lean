import IU1073Actual
import IUSigma1075
import IUChen1075

/-! §10.7.5, the high base, the fixed real and the exceptional family. -/
namespace IU1075
open MeasureTheory MulAction Set
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.Chapter8.ClassHitTests (fairHaar_atomless)
open InvariantsUniversality.Chapter8.DiagonalEvaluation
open scoped Classical

namespace Bank

noncomputable def words : ℕ → F₂ := (exists_surjective_nat F₂).choose
theorem words_onto : Function.Surjective words := (exists_surjective_nat F₂).choose_spec

noncomputable def table (r : Cantor) : Cantor := fun n => decide (words n ∈ bank r)

theorem table_continuous : Continuous table := by
  apply continuous_pi
  intro n
  obtain ⟨k,hk⟩ := local_mem (words n)
  apply continuous_def.mpr
  intro U _
  apply isOpen_iff_forall_mem_open.mpr
  intro r hr
  refine ⟨PiNat.cylinder r k, ?_, PiNat.isOpen_cylinder _ _ _, PiNat.self_mem_cylinder _ _⟩
  intro s hs
  have h : words n ∈ bank s ↔ words n ∈ bank r := Iff.of_eq (hk s r hs)
  change table s n ∈ U
  simpa only [table, h] using (show table r n ∈ U from hr)

theorem one_code :
    ∃ code : Cantor, ∀ b, physicalTapeReducesTo code b →
      ∀ r, physicalTapeReducesTo (table r) (physicalInterleaveTape b r) := by
  obtain ⟨c,hc⟩ := prefix_read_single_oracle table (fun _ => univ)
    (fun _ => hasPrefixReads_of_continuousOn _ _ table_continuous.continuousOn)
  refine ⟨c,fun b hb r => physicalTapeReducesTo_trans (hc r ⟨0,mem_univ _⟩) ?_⟩
  exact physicalInterleaveTape_least
    (physicalTapeReducesTo_trans hb (physicalInterleaveTape_left_reduces b r))
    (physicalInterleaveTape_right_reduces b r)

end Bank

variable {G Q X : Type} [Group G] [Group Q] [MulAction G X]

theorem thin_of_projected (π : G →* Q) {f : Cantor → X}
    (h : ThinOnCone (fun x => (stabilizer G (f x)).map π)) : ThinOnCone f := by
  obtain ⟨b,hb⟩ := h
  refine ⟨b,fun y => (hb ((stabilizer G y).map π)).mono ?_⟩
  exact fun x hx => ⟨hx.1,congrArg (projected π) hx.2⟩

theorem projected_hom (π : G →* Q) {f : Cantor → X}
    (hom : ∀ x y, actualTapeDegreeSame x y → f x ∈ orbit G (f y)) :
    ∀ x y, actualTapeDegreeSame x y → projected π (f x) ∈ orbit Q (projected π (f y)) := by
  intro x y h
  obtain ⟨g,hg⟩ := mem_orbit_iff.mp (hom x y h)
  exact mem_orbit_iff.mpr ⟨π g, (projected_smul π g (f y)).symm.trans
    (congrArg (projected π) hg)⟩

variable [Countable G] [Countable Q] [MeasurableSpace X] [StandardBorelSpace X]
  [MeasurableConstSMul G X]

theorem high_bases (π : G →* Q) {f : Cantor → X} (mf : Measurable f)
    (hom : ∀ x y, actualTapeDegreeSame x y → f x ∈ orbit G (f y))
    (hf : ThinOnCone f) (hs : ¬ ThinOnCone (fun x => (stabilizer G (f x)).map π))
    (code : Cantor) :
    ∃ a, ∀ b, physicalTapeReducesTo a b →
      physicalTapeReducesTo code b ∧
      (∀ y, {s | f (physicalInterleaveTape b s) = y}.Countable) ∧
      ∀ᵐ s ∂fairHaar, projected π (f (physicalInterleaveTape b s)) ∈
        orbit Q (projected π (f b)) := by
  have dich := printed_dichotomy_10_7_3 (orbitRel Q (Subgroup Q))
    (orbitRel Q (Subgroup Q)).iseqv (orbit_borel Q (Subgroup Q)) (orbit_count Q)
    (projected π ∘ f) ((projected_borel π).comp mf) (projected_hom π hom)
  obtain ⟨d,hd⟩ := dich.1.resolve_left hs
  obtain ⟨e,he⟩ := hf
  let w := physicalInterleaveTape e d
  refine ⟨physicalInterleaveTape code w,fun b hb => ?_⟩
  have hw := physicalTapeReducesTo_trans (physicalInterleaveTape_right_reduces code w) hb
  have hed := physicalTapeReducesTo_trans (physicalInterleaveTape_left_reduces e d) hw
  refine ⟨physicalTapeReducesTo_trans (physicalInterleaveTape_left_reduces code w) hb,
    fun y => ((he y).preimage (actualFixedSection_injective false b)).mono ?_,
    hd b (physicalTapeReducesTo_trans (physicalInterleaveTape_right_reduces e d) hw)⟩
  exact fun s h => ⟨physicalTapeReducesTo_trans hed (physicalInterleaveTape_left_reduces b s),h⟩

theorem choose_parameter (π : G →* Q) {f : Cantor → X} (mf : Measurable f)
    (hom : ∀ x y, actualTapeDegreeSame x y → f x ∈ orbit G (f y))
    (hf : ThinOnCone f) (hs : ¬ ThinOnCone (fun x => (stabilizer G (f x)).map π)) :
    ∃ a, ∀ b, physicalTapeReducesTo a b →
      let F := projected π (f b)
      ∃ r, (¬ ∃ φ : (Bank.F₂ ⧸ Bank.bank r) →* IUPostPopa.D₀ F, Function.Injective φ) ∧
        physicalTapeReducesTo (Bank.table r) (physicalInterleaveTape b r) ∧
        let h := fun u => f (physicalInterleaveTape b (physicalInterleaveTape r u))
        Measurable h ∧ (∀ y, {u | h u = y}.Countable) ∧
        ∀ᵐ u ∂fairHaar, projected π (h u) ∈ orbit Q F := by
  obtain ⟨code,hcode⟩ := Bank.one_code
  obtain ⟨a,ha⟩ := high_bases π mf hom hf hs code
  refine ⟨a,fun b hb => ?_⟩
  intro F
  obtain ⟨hc,hfib,hstable⟩ := ha b hb
  have : Countable (IUPostPopa.D₀ F) :=
    (QuotientGroup.mk'_surjective (F.subgroupOf (IUPostPopa.N F))).countable
  let _ : NullSingletonClass fairHaar := fairHaar_atomless
  have good := measure_eq_zero_iff_ae_notMem.mp
    ((Bank.countable_exception (IUPostPopa.D₀ F)).measure_zero fairHaar)
  obtain ⟨r,hr,hsec⟩ := (good.and (actualFixedSection_ae false _ hstable)).exists
  refine ⟨r,hr,hcode b hc r,?_⟩
  intro h
  exact ⟨mf.comp ((actualFixedSection_measurable false b).comp
    (actualFixedSection_measurable false r)), fun y =>
    (hfib y).preimage (actualFixedSection_injective false r), hsec⟩

end IU1075
