import IUMarkedSoleckiRosterOrbitStock
import IUTSINormalBasisStock
import IUTSIContinuousOpponentStock
import SharpRepairFrontierMaps

/-! Theorem 9.4.1(iii), marked-roster classification, Source/marked-roster.tex.
The positive case and the non-P obstruction are the two existing Solecki
endpoints. The remaining exclusion uses the countable quotients of the
opponent group, the Π⁰₃ orbit comparison, and the marked-roster obstruction. -/

namespace InvariantsUniversality.MarkedFreeze

open Set Function TopologicalSpace MeasureTheory
open scoped Topology
open MarkedRoster (Base Row)
open BorelCategory (sourceOrbit)
open NonarchimedeanTSI
open ExhaustionRoster (CLI IsPi03)
open Solecki (PIdeal)

universe u v

/-- The quotient homomorphisms from the open normal basis give all the
countable discrete levels required by the Π⁰₃ comparison. -/
private theorem quotientChartsOfTSI {G : Type u} [Group G] [MetricSpace G]
    [IsTopologicalGroup G] [SecondCountableTopology G]
    (hNA : HasOpenSubgroupBasis G) (hD : BiInvariantDist G) :
    ∃ B : QuotientChartBasis.{u,u} G, ∀ n, Countable (B.K n) := by
  obtain ⟨N,normal,op,_,basis⟩ := exists_open_normal_sequence hNA hD
  let normalN (n : ℕ) : (N n).Normal := normal n
  let q (n : ℕ) := QuotientGroup.mk' (N n)
  have fiber (n : ℕ) (g : G) :
      cosetFiber (q n) (q n g) = (fun x => g⁻¹ * x) ⁻¹' (N n : Set G) := by
    ext x
    change q n x = q n g ↔ g⁻¹ * x ∈ N n
    exact eq_comm.trans QuotientGroup.eq
  have hOpen (n : ℕ) (a : G ⧸ N n) : IsOpen (cosetFiber (q n) a) := by
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (N n) a
    change IsOpen (cosetFiber (q n) (q n g))
    rw [fiber]
    exact (op n).preimage (continuous_const.mul continuous_id)
  have hBasis (V : Set G) (hV : IsOpen V) (g : G) (hg : g ∈ V) :
      ∃ n, cosetFiber (q n) (q n g) ⊆ V := by
    have hv : (fun x => g * x) ⁻¹' V ∈ 𝓝 (1 : G) :=
      (hV.preimage (continuous_const.mul continuous_id)).mem_nhds (by simpa using hg)
    obtain ⟨n,hn⟩ := basis _ hv
    refine ⟨n,?_⟩
    rw [fiber]
    intro z hz
    have h : g * (g⁻¹ * z) ∈ V := hn hz
    simpa using h
  let B : QuotientChartBasis.{u,u} G := {
    K := fun n => G ⧸ N n
    groupK := fun n => inferInstance
    q := q
    surj := fun n => QuotientGroup.mk'_surjective (N n)
    openFiber := hOpen
    basis := hBasis }
  exact ⟨B,fun n => countable_open_cosets (N n) (op n)⟩

/-- Allow a jointly Borel target action on an arbitrary standard Borel
space. The compact realization preserves the group and reflects orbits. -/
theorem idealHead_not_nonarchimedean_TSI (I : BorelNatIdeal)
    {G : Type u} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [CompleteSpace G] [MeasurableSpace G] [BorelSpace G]
    (hNA : HasOpenSubgroupBasis G) (hD : BiInvariantDist G)
    {Y : Type v} [MeasurableSpace Y] [StandardBorelSpace Y] [MulAction G Y]
    (mact : Measurable (fun p : G × Y => p.1 • p.2)) :
    ¬ BorelRed (IdealHead I) (sourceOrbit G : Setoid Y) := by
  by_cases hp : PIdeal I
  case neg => exact Solecki.idealHead_not_polish_orbit_of_not_pIdeal I hp mact
  obtain ⟨M,_,hOrbit,hPi⟩ := Solecki.idealHead_exhaustion_of_pIdeal I hp
  obtain ⟨B,hB⟩ := quotientChartsOfTSI hNA hD
  let countableK (n : ℕ) : Countable (B.K n) := hB n
  let : PolishSpace Base := t_has_meager_spectrum_presentation.1
  let : PolishSpace Row := polishRoster
  let : BorelSpace Base := (inferInstance : BorelSpace (ℕ → Row))
  let : Nonempty Base := ⟨defaultBase⟩
  let : MeasurableSpace (CLI M) := borel _
  let : BorelSpace (CLI M) := ⟨rfl⟩
  have hEq : IdealHead I = (sourceOrbit (CLI M) : Setoid Base).r :=
    funext fun x => funext fun y => propext (hOrbit x y)
  have hGraph := idealHead_borel I
  rw [hEq] at hGraph hPi
  have hClasses (z : Base) : IsPi03 {w : Base | sourceOrbit (CLI M) z w} := by
    obtain ⟨F,hF,he⟩ := hPi
    refine ⟨fun i j => Prod.mk z ⁻¹' F i j,
      fun i j => (hF i j).preimage (continuous_const.prodMk continuous_id),?_⟩
    change Prod.mk z ⁻¹' {p : Base × Base | sourceOrbit (CLI M) p.1 p.2} = _
    rw [he]
    simp only [preimage_iInter,preimage_iUnion]
  obtain ⟨A⟩ := Transport.Transfer.borel_action_compact_continuous_realization mact
  let : TopologicalSpace A.Space := A.topology
  let : PolishSpace A.Space := A.polish
  let : MeasurableSpace A.Space := borel _
  let : BorelSpace A.Space := ⟨rfl⟩
  let : MulAction G A.Space := A.action
  let : ContinuousSMul G A.Space := A.continuousAction
  have hEmbed : BorelRed (sourceOrbit G : Setoid Y) (sourceOrbit G : Setoid A.Space) := by
    refine ⟨A.embed,A.embedding.measurable,fun x y => ?_⟩
    constructor
    · rintro ⟨g,rfl⟩
      exact ⟨g,(A.equivariant g x).symm⟩
    · rintro ⟨g,hg⟩
      exact ⟨g,A.embedding.injective ((A.equivariant g x).trans hg)⟩
  intro hRed
  have hTarget := hRed.trans hEmbed
  rw [hEq] at hTarget
  have hEpi := pi03_source_orbit_reducing_to_quotient_chart_reduces_epi B
    (H := CLI M) (Z := Base) (X := A.Space)
    continuous_smul.measurable hGraph hClasses hTarget
  rw [← hEq] at hEpi
  exact FreshMarked.marked_not_epi ((idealHead_t_and_no_epi_nonmeagre I).1.trans hEpi)

/-- Existence of a reduction to the orbit relation of a Polish group.
No regularity of the orbit graph is required of the target. -/
def PolishOrbitReducible (I : BorelNatIdeal) : Prop :=
  ∃ (G Y : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : PolishSpace G)
    (_ : IsTopologicalGroup G) (_ : MeasurableSpace G) (_ : BorelSpace G)
    (_ : MeasurableSpace Y) (_ : StandardBorelSpace Y) (_ : MulAction G Y),
    Measurable (fun p : G × Y => p.1 • p.2) ∧ BorelRed (IdealHead I) (sourceOrbit G : Setoid Y)

/-- All of clause (iii). The CLI action is on the original head space
and the Π⁰₃ statement refers to its original topology. -/
theorem printed_9_4_1_iii (I : BorelNatIdeal) :
    (PolishOrbitReducible I ↔ PIdeal I) ∧
    (PIdeal I → ∃ M : Submeasure.ExhaustionMass,
      IsTopologicalGroup (CLI M) ∧ PolishSpace (CLI M) ∧ CompleteSpace (CLI M) ∧
      (∀ g x y : CLI M, dist (g*x) (g*y) = dist x y) ∧
      ContinuousSMul (CLI M) Base ∧
      (∀ x y : Base, IdealHead I x y ↔ ∃ g : CLI M, g • x = y) ∧
      IsPi03 {p : Base × Base | IdealHead I p.1 p.2}) ∧
    (∀ (G : Type u) [Group G] [MetricSpace G] [IsTopologicalGroup G]
      [SecondCountableTopology G] [CompleteSpace G] [MeasurableSpace G] [BorelSpace G],
      HasOpenSubgroupBasis G → BiInvariantDist G →
      ∀ (Y : Type v) [MeasurableSpace Y] [StandardBorelSpace Y] [MulAction G Y],
      Measurable (fun p : G × Y => p.1 • p.2) →
      ¬ BorelRed (IdealHead I) (sourceOrbit G : Setoid Y)) := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · rintro ⟨G,Y,g,t,p,a,m,b,s,d,r,mact,hRed⟩
    by_contra h
    exact Solecki.idealHead_not_polish_orbit_of_not_pIdeal I h mact hRed
  · intro hp
    obtain ⟨M,_,hOrbit,_⟩ := Solecki.idealHead_exhaustion_of_pIdeal I hp
    let : PolishSpace Row := polishRoster
    let : BorelSpace Base := (inferInstance : BorelSpace (ℕ → Row))
    let : MeasurableSpace (CLI M) := borel _
    let : BorelSpace (CLI M) := ⟨rfl⟩
    exact ⟨CLI M,Base,inferInstance,inferInstance,inferInstance,inferInstance,
      inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
      continuous_smul.measurable,id,measurable_id,hOrbit⟩
  · intro hp
    obtain ⟨M,hDist,hOrbit,hPi⟩ := Solecki.idealHead_exhaustion_of_pIdeal I hp
    exact ⟨M,inferInstance,inferInstance,inferInstance,hDist,inferInstance,hOrbit,hPi⟩
  · intro G _ _ _ _ _ _ _ hNA hD Y _ _ _ mact
    exact idealHead_not_nonarchimedean_TSI I hNA hD mact

end InvariantsUniversality.MarkedFreeze

#print axioms InvariantsUniversality.MarkedFreeze.idealHead_not_nonarchimedean_TSI
#print axioms InvariantsUniversality.MarkedFreeze.printed_9_4_1_iii
