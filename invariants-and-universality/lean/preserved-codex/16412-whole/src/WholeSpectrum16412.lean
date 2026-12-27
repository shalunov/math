import GroundValues16412
import CentralOmission16410

/-! §16.4.12, uni:mbg:spectrum, lines 3792–3815.
Use the continuum of the given extension on its own membership model.
One list per branch attains all the unrestricted and restricted minima. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
namespace IU16410.Spectrum
open ZFCModel
universe u

/-- No extra contrast, omission, or name-coverage parameter. -/
theorem exact_spectrum_16412 (E : CohenExtension.{u}) : ExactSpectrum E.extension :=
  (spectrum_iff_corollary E).mpr
    (internal_omission_and_negatives E.extension (extension_continuum E)).1

/-- A single displayed list attains both kinds of minimum. The comparison
in Minimum ranges over every internal host list, with any index set. -/
def Attains (N : ZFCModel.{u}) (f l q : N.obj) (A : HostList N) : Prop :=
  A.index = q ∧ AllValues N f l q ∧
    (Minimum (unrestricted N) l N.K q ∧ Covers (unrestricted N) l N.K A) ∧
    ∀ p, Prime N p →
      Minimum (literalGuests N p) l N.K q ∧ Covers (literalGuests N p) l N.K A

theorem common_attainment {N : ZFCModel.{u}} {b D f l q a : N.obj} {A : HostList N}
    (graph : SpectrumMap N b D f) (hi : N.InfiniteCard l) (hk : N.sub l N.K)
    (m : ExactAt N l q) (he : A.index = q) (le : N.sub l a)
    (cov : Covers (unrestricted N) a N.K A) : Attains N f l q A := by
  have all (C : Guests N) : Covers C l N.K A :=
    ⟨cov.1,fun G size _ =>
      cov.2 G (trans (M := N) size (sub_bound (M := N) le)) trivial⟩
  exact ⟨he,(graph.values hi hk).mpr m,⟨m.1,all _⟩,fun p hp => ⟨m.2 p hp,all _⟩⟩

/-- The two lists and the successor are fixed simultaneously for every λ
and prime. The old and new power-set comparisons use this same successor. -/
def BothBranches (E : CohenExtension.{u}) (b f : E.extension.obj) : Prop :=
  let N := E.extension
  ∃ U A : HostList N, U.index = N.one ∧ A.index = b ∧
    ∀ l, N.InfiniteCard l → N.sub l N.K →
      (N.sub l N.omegaOne ∨ N.sub N.omegaTwo l) ∧
      (N.sub l N.omegaOne → Attains N f l N.one U) ∧
      (N.sub N.omegaTwo l →
        N.Equinum (N.power l) b ∧ LargeNames E l b ∧ Attains N f l b A)

theorem both_branches (E : CohenExtension.{u}) {b D f : E.extension.obj}
    (hb : E.extension.Next E.extension.K b) (h : SpectrumMap E.extension b D f) :
    BothBranches E b f := by
  let N := E.extension
  obtain ⟨q,hq,formula⟩ := exact_spectrum_16412 E
  obtain rfl := next_unique (M := N) hb hq
  have hi : N.InfiniteCard N.omegaOne :=
    ⟨N.laws.omegaOne_spec.1,.inr N.laws.omegaOne_spec.2.1⟩
  have hk := N.laws.K_spec.1.1.1.1 _ (one_lt_K N)
  obtain ⟨B,size,cover⟩ := ((formula _ hi hk).2.1 (fun _ x => x)).1.2.1
  obtain ⟨j,hj,_⟩ := sym_bound (M := N) size
  obtain ⟨U,hu,small⟩ := reindex B (small_of_equinum (M := N) size)
    ⟨_,(hj.2 _ (zero_in_one N)).1⟩ cover
  obtain ⟨A,ha,large⟩ := large_list E hb
  refine ⟨U,A,hu,ha,?_⟩
  intro l il kl
  obtain ⟨split,lo,up⟩ := formula _ il kl
  exact ⟨split,fun s => common_attainment h il kl (lo s) hu s small,
    fun g => ⟨(up g).1,comparison E hb il kl g,common_attainment h il kl (up g).2 ha kl large⟩⟩

/-- The actual graph has an ordinary name and agrees with the lifted
ground formula. All filter-dependent witnesses live in this extension. -/
def ExactSchedule (E : CohenExtension.{0}) (k r : E.ground.obj) : Prop :=
  let N := E.extension
  let b := E.includeGround k
  let t := E.includeGround r
  N.Next N.K b ∧ TwoValues N b t ∧
    ∃ D f, SpectrumMap N b D f ∧ NamedSchedule E b f ∧ Agrees N f t ∧
      PrimeThreshold N b f ∧ LargeValues N b f ∧ BothBranches E b f

/-- The formula is fixed before the generic is chosen. -/
theorem uniform_exact_16412 (V : ZFCModel.{0}) (g : V.GCH) :
    ∃ k r, V.Next V.K k ∧ TwoValues V k r ∧ ∀ F : GenericFilter V,
      ExactSchedule (onFilter g F) k r := by
  obtain ⟨k,r,hk,hr,all⟩ := uniform_16412 V g
  refine ⟨k,r,hk,hr,?_⟩
  intro F
  let E := onFilter g F
  obtain ⟨_,_,hb,ht,D,f,h,name,agree,_⟩ := all F
  have result := exact_spectrum_16412 E
  exact ⟨hb,ht,D,f,h,name,agree.mpr result,(threshold_iff E hb h).mpr result,
    (values_iff_spectrum E hb h).mpr result,both_branches E hb h⟩

/-- §16.4.12 on the literal quotient of the given ordinary filter. -/
theorem whole_16412 {V : ZFCModel.{0}} (g : V.GCH) (F : GenericFilter V) :
    let E := onFilter g F
    let N := E.extension
    (∀ p : V.obj, F.holds p ↔ N.mem (E.includeGround p) E.generic) ∧
      Computation E ∧ E.Preserves ∧ ContinuumOmission N ∧ DiscreteOmission N ∧
      ExactSpectrum N ∧
      ∃ k r, V.Next V.K k ∧ TwoValues V k r ∧ ExactSchedule E k r := by
  let E := onFilter g F
  obtain ⟨same,comp,_⟩ := concrete_16412 g F
  obtain ⟨k,r,hk,hr,each⟩ := uniform_exact_16412 V g
  have result := exact_spectrum_16412 E
  exact ⟨same,comp,comp.1,(spectrum_iff_corollary E).mp result,
    (spectrum_iff_discrete E).mp result,result,k,r,hk,hr,each F⟩

/-- A GCH model also suffices to produce the filter on its published
countable hull. The witness here is exactly the one returned by from_GCH. -/
theorem whole_from_GCH_16412 (V : ZFCModel.{0}) (g : V.GCH) :
    ∃ F : GenericFilter (IU16410.Hull.model V),
      let E := onFilter (IU16410.Hull.gch g) F
      let N := E.extension
      (∀ p, F.holds p ↔ N.mem (E.includeGround p) E.generic) ∧
        Computation E ∧ E.Preserves ∧ ContinuumOmission N ∧ DiscreteOmission N ∧
        ExactSpectrum N ∧
        ∃ k r, E.ground.Next E.ground.K k ∧ TwoValues E.ground k r ∧ ExactSchedule E k r := by
  obtain ⟨F,same,comp,_⟩ := from_GCH V g
  exact ⟨F,same,comp,(whole_16412 (IU16410.Hull.gch g) F).2.2⟩

end IU16410.Spectrum
