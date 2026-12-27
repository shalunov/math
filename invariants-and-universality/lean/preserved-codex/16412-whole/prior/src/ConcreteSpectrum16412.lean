import ThresholdGraph16412
import CohenConcreteExtension16410
import SkolemTransfer16410

/-! §16.4.12 on the literal same-filter quotient. The graph, its name, both
power comparisons, the small minima and a large covering list are produced
without any omission premise. The iff records exactly the remaining join. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3400000
namespace IU16410.Spectrum
open ZFCModel
universe u

open CohenRealization
variable {V : ZFCModel.{0}}

/-- Use the published quotient itself so its ground and filter are preserved
definitionally and by the original membership theorem, respectively. -/
noncomputable def onFilter (g : V.GCH) (F : GenericFilter V) : CohenExtension.{0} :=
  let cov := ground_transitive_cover V
  let ready := BinaryNames.ordinary_cohen_filter_is_truth_ready cov F
  (concrete_cohen_full_generic_pair cov ready).cohen (concrete_full_pair_relation_names cov ready) g

theorem filter_iff (g : V.GCH) (F : GenericFilter V) (p : V.obj) :
    F.holds p ↔ (onFilter g F).extension.mem ((onFilter g F).includeGround p) (onFilter g F).generic :=
  concrete_full_pair_keeps_filter (ground_transitive_cover V)
    (BinaryNames.ordinary_cohen_filter_is_truth_ready (ground_transitive_cover V) F) p

def LargeValues (N : ZFCModel.{0}) (b f : N.obj) : Prop :=
  ∀ l, N.InfiniteCard l → N.sub l N.K → N.sub N.omegaTwo l → AllValues N f l b

theorem values_iff_spectrum (E : CohenExtension.{0}) {b D f : E.extension.obj}
    (hb : E.extension.Next E.extension.K b) (h : SpectrumMap E.extension b D f) :
    LargeValues E.extension b f ↔ ExactSpectrum E.extension := by
  let N := E.extension
  constructor
  · intro large
    apply (threshold_iff E hb h).mp
    exact (large _ (omegaTwo_infinite N) (N.laws.K_spec.1.1.1.1 _ (two_lt_K N))
      (fun _ x => x)).2
  · rintro ⟨q,hq,formula⟩
    obtain rfl := next_unique (M := N) hb hq
    intro l hi hk hl
    exact (h.values hi hk).mpr ((formula _ hi hk).2.2 hl).2

def Computation (E : CohenExtension.{0}) : Prop :=
  let N := E.extension
  E.Preserves ∧ N.IsAleph N.omegaOne N.K ∧ N.Cofinality N.omegaOne N.K ∧
    N.Equinum (N.power N.omega) N.K ∧ OrdinarySubsetNames E ∧
    ∃ b D f, N.Next N.K b ∧ SpectrumMap N b D f ∧ NamedSchedule E b f ∧
      (∃ A : HostList N, A.index = b ∧ Covers (unrestricted N) N.K N.K A) ∧
      (∀ l, N.InfiniteCard l → N.sub l N.K →
        (N.sub l N.omegaOne ∨ N.sub N.omegaTwo l) ∧
        (N.sub l N.omegaOne → AllValues N f l N.one ∧ ExactAt N l N.one) ∧
        (N.sub N.omegaTwo l → N.Equinum (N.power l) b ∧ LargeNames E l b)) ∧
      (PrimeThreshold N b f ↔ ExactSpectrum N) ∧ (LargeValues N b f ↔ ExactSpectrum N) ∧
      (ExactSpectrum N ↔ DiscreteOmission N) ∧ (ContinuumOmission N ↔ ExactSpectrum N) ∧
      (¬ ExactSpectrum N ↔ ∃ p, Prime N p ∧ NamedObstruction E p)

theorem compute (E : CohenExtension.{0}) : Computation E := by
  let N := E.extension
  obtain ⟨b,hb,_⟩ := successor_bound E
  obtain ⟨D,f,h⟩ := spectrum_map E hb
  refine ⟨E.preserve E.ccc,N.laws.K_spec,N.fixed_cof,extension_continuum E,
    ordinarySubsetNames_of_model E,b,D,f,hb,h,name_schedule E hb h,large_list E hb,?_,
    threshold_iff E hb h,values_iff_spectrum E hb h,spectrum_iff_discrete E,
    (spectrum_iff_corollary E).symm,failure_iff E⟩
  intro l hi hk
  refine ⟨exhaustive (M := N) hi,?_,fun hl =>
    ⟨powers_large E hi hk hl hb,comparison E hb hi hk hl⟩⟩
  intro hl
  have hs := h.small (extension_continuum E) hi hk hl
  exact ⟨hs,(h.values hi hk).mp hs⟩

/-- The fixed GCH ground, original generic, actual quotient and all internal
graphs occur in a single conclusion. No realization parameter is needed. -/
theorem concrete_16412 (g : V.GCH) (F : GenericFilter V) :
    let E := onFilter g F
    (∀ p : V.obj, F.holds p ↔ E.extension.mem (E.includeGround p) E.generic) ∧
      Computation E ∧ (ContinuumOmission E.extension ↔ ExactSpectrum E.extension) :=
  ⟨filter_iff g F,compute (onFilter g F),(spectrum_iff_corollary (onFilter g F)).symm⟩

/-- Start with an arbitrary GCH model. The published countable hull has
an actual ordinary generic. No separate filter, truth or cardinal input. -/
theorem from_GCH (V : ZFCModel.{0}) (g : V.GCH) :
    ∃ F : GenericFilter (IU16410.Hull.model V),
      let E := onFilter (IU16410.Hull.gch g) F
      (∀ p : (IU16410.Hull.model V).obj,
        F.holds p ↔ E.extension.mem (E.includeGround p) E.generic) ∧
        Computation E ∧ (ContinuumOmission E.extension ↔ ExactSpectrum E.extension) := by
  obtain ⟨F⟩ := generic_exists (IU16410.Hull.small V)
  exact ⟨F,concrete_16412 (IU16410.Hull.gch g) F⟩

end IU16410.Spectrum
