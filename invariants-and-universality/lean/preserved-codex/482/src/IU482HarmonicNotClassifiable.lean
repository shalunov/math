import IUPrintedIdealChoice9101
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import IU482HarmonicNotHF
import Batteries.Tactic.OpenPrivate

namespace InvariantsUniversality.MarkedFreeze.G12
open Set Submeasure ClosedBankErgodicity TailTurbulence IdealChoice
open BorelCategory (sourceOrbit)
open PolishPermutation (permTopology permTopology_polish permTopology_group)
open scoped Classical
noncomputable section
universe u

def harmonicE2 (x y : ℕ → Bool) : Prop :=
  Summable (fun n : ℕ =>
    if x n = y n then (0 : ℝ) else 1 / ((n : ℝ) + 1))

open private IU482.weight IU482.harmonic IU482.exh_iff IU482.proper IU482.costs
  from IU482HarmonicNotHF

/-- Regularization preserves the harmonic ideal and its full-coordinate tail relation. -/
theorem harmonic_source :
    ∃ P : RawSubmeasure,
      (∀ s : Set ℕ, P.mass s =
        ∑' n : ℕ, if n ∈ s then
          ENNReal.ofReal (1 / ((n : ℝ) + 1)) else 0) ∧
      (∀ s : Set ℕ, P.Exh s ↔
        Summable (fun n : ℕ =>
          if n ∈ s then 1 / ((n : ℝ) + 1) else 0)) ∧
      CostsVanishOn P univ ∧
      ¬ (regularize P).Exh univ ∧
      SingletonTailSmall (regularize P) univ ∧
      (∃ I : BorelNatIdeal,
        ∀ s : Set ℕ, I.small s ↔ (regularize P).Exh s) ∧
      (∀ x y : TailBits (univ : Set ℕ),
        harmonicE2 (univTailHomeo x) (univTailHomeo y) ↔
          (regularize P).Exh (tailDiff univ x y)) := by
  have hproper : ¬ (regularize IU482.harmonic).Exh univ :=
    fun h => IU482.proper ((regularize_preserves_exh _ _).mp h)
  refine ⟨IU482.harmonic, ?_, ?_, IU482.costs, hproper,
    singleton_small_of_tall _ (tall_of_costsVanishOn _ IU482.costs), ?_, ?_⟩
  · intro s
    exact tsum_congr fun n => indicator_apply s (ENNReal.ofReal ∘ IU482.weight) n
  · intro s
    exact (IU482.exh_iff s).trans (summable_congr fun n => indicator_apply s IU482.weight n)
  · have hb : MeasurableSet {x : JPCube.Cantor | (regularize IU482.harmonic).Exh (support x)} := by
      simp only [regularize_preserves_exh]
      exact rawExhaustion_cantor_Borel IU482.harmonic
    let M := regularize IU482.harmonic
    let I : BorelNatIdeal :=
      { small := M.Exh
        finite := fun _ h => M.exh_finite h
        mono := fun _ _ h => M.exh_mono h
        union := fun _ _ => M.exh_union
        proper := hproper
        borel := hb }
    exact ⟨I, fun _ => Iff.rfl⟩
  · intro x y
    rw [univTail_diff, regularize_preserves_exh, IU482.exh_iff, harmonicE2]
    apply summable_congr
    intro n
    simp [rawDisagree, indicator, ne_eq, IU482.weight]

/-- A classifier would have a nonmeagre permutation-orbit fibre contained
in a single meagre harmonic class. -/
theorem harmonicE2_not_relIso
    {L : Type u} [Countable L] (arity : L → ℕ) :
    ¬ BorelRed harmonicE2 (RelIso arity) := by
  rintro ⟨f, mf, hred⟩
  obtain ⟨P, _, _, _, hproper, hsmall, ⟨I, hI⟩, htail⟩ := harmonic_source
  let : TopologicalSpace (Equiv.Perm ℕ) := permTopology
  let : PolishSpace (Equiv.Perm ℕ) := permTopology_polish
  let : IsTopologicalGroup (Equiv.Perm ℕ) := permTopology_group
  let : PolishSpace (RelModel arity) := relModel_polish arity
  let F : TailBits (univ : Set ℕ) → RelModel arity := f ∘ univTailHomeo
  have mF : Measurable F := mf.comp univTailHomeo.continuous.measurable
  have horbit (x y : TailBits (univ : Set ℕ)) :
      (regularize P).Exh (tailDiff univ x y) ↔ sourceOrbit (Equiv.Perm ℕ) (F x) (F y) :=
    (htail x y).symm.trans ((hred _ _).trans (relIso_eq_actual_orbit arity _ _))
  obtain ⟨a, ha⟩ := nonmeagre_tail_permutation_orbit_fiber hsmall F mF
    (fun g x => (horbit x (g • x)).mp ((tailDiff_orbit _ _ _ _).mpr ⟨g, rfl⟩))
  exact ha ((tall_tail_classes_meagre (regularize P) univ hproper I hI a).mono
    fun y hy => (horbit a y).mpr hy)

end
end InvariantsUniversality.MarkedFreeze.G12
