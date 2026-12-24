import IUTailTurbulenceActualFusionStock
import IURelationalModelPermutationStock
import IUMarkedRankOneUnaryModelsStock
import IUMarkedSoleckiRosterOrbitStock
import IUMarkedThreeSingletonIdealTypesStock
import IUMarkedPowerPCPStock
import IUTallTailMeagreStock

namespace InvariantsUniversality.MarkedFreeze
open Set Filter Function Topology TopologicalSpace MeasureTheory
open BorelCategory (sourceOrbit)
open TailTurbulence (RelModel RelIso relIso_eq_actual_orbit relModel_polish
  nonmeagre_tail_permutation_orbit_fiber)
open ClosedBankErgodicity
open Submeasure
open PolishPermutation (permTopology permTopology_polish permTopology_group)
open scoped Classical Topology
noncomputable section
universe u

local instance : TopologicalSpace (Equiv.Perm ℕ) := permTopology
local instance : PolishSpace (Equiv.Perm ℕ) := permTopology_polish
local instance : IsTopologicalGroup (Equiv.Perm ℕ) := permTopology_group

theorem represented_idealHead_not_SInf_of_tall_tail (I : BorelNatIdeal)
    (M : ExhaustionMass) (hM : ∀ s : Set ℕ,I.small s↔M.Exh s) (S : Set ℕ)
    (hS : SingletonTailSmall M S) (hNot : ¬M.Exh S)
    {Y : Type u} [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [MulAction (Equiv.Perm ℕ) Y] [ContinuousSMul (Equiv.Perm ℕ) Y] :
    ¬BorelRed (IdealHead I) (sourceOrbit (Equiv.Perm ℕ) : Setoid Y) := by
  rintro ⟨f,mf,hf⟩
  let g : TailBits S→Y := f ∘ tailRoster S
  have mg : Measurable g := mf.comp (tailRoster_measurable S)
  have hg (x y : TailBits S) : M.Exh (tailDiff S x y) ↔ sourceOrbit (Equiv.Perm ℕ) (g x) (g y) :=
    (hM _).symm.trans ((tailRoster_exact I S x y).symm.trans (hf _ _))
  obtain ⟨x,hx⟩ := nonmeagre_tail_permutation_orbit_fiber hS g mg
    (fun a z=>(hg _ _).mp ((tailDiff_orbit M S _ _).mpr ⟨a,rfl⟩))
  exact hx ((tall_tail_classes_meagre M S hNot I hM x).mono (fun y hy=>(hg x y).mpr hy))

def standardMarkedIdeal (I : BorelNatIdeal) : Prop :=
  IsFinIdeal I ∨ IsFinPlusFullIdeal I ∨ IsJThreeIdeal I

def markedModelClassifiable (I : BorelNatIdeal) : Prop :=
  ∃ arity : ℕ→ℕ,BorelRed (IdealHead I) (RelIso arity)

theorem unaryIso_to_relIso :
    BorelRed MarkedRank.unaryIso (RelIso (fun _ : ℕ=>1)) := by
  let f (M : MarkedRank.UnaryModels) : RelModel (fun _ : ℕ=>1) := fun t=>M t.1 (t.2 0)
  refine ⟨f,measurable_pi_iff.mpr (fun t => (measurable_pi_apply (t.2 0)).comp (measurable_pi_apply t.1)),?_⟩
  intro M N
  exact ⟨fun ⟨p,hp⟩=>⟨p,fun i t=>hp i (t 0)⟩,
    fun ⟨p,hp⟩=>⟨p,fun i n=>hp i (fun _=>n)⟩⟩

theorem standardMarked_to_jOne (I : BorelNatIdeal) (h : standardMarkedIdeal I) :
    BorelRed (IdealHead I) MarkedRank.jOne := by
  rcases h with h| h|h
  · exact (idealHead_fin_bireduction I h).1.trans MarkedRank.marked_to_jOne
  · exact (idealHead_finPlusFull_bireduction I h).1.trans MarkedRank.marked_to_jOne
  · exact (idealHead_jThree_bireduction I h).1.trans MarkedRank.markedPower_to_jOne

theorem model_classification_threshold (I : BorelNatIdeal) :
    markedModelClassifiable I ↔ standardMarkedIdeal I := by
  constructor
  · rintro ⟨arity,h⟩
    let : PolishSpace (RelModel arity) := relModel_polish arity
    let : MeasurableSpace (Equiv.Perm ℕ) := borel _
    let : BorelSpace (Equiv.Perm ℕ) := ⟨rfl⟩
    have mAct : Measurable (fun p : Equiv.Perm ℕ×RelModel arity=>p.1 • p.2) := continuous_smul.measurable
    obtain ⟨f,mf,hf⟩ := h
    have hF : BorelRed (IdealHead I) (sourceOrbit (Equiv.Perm ℕ) : Setoid (RelModel arity)) :=
      ⟨f,mf,fun x y=>(hf x y).trans (relIso_eq_actual_orbit arity _ _)⟩
    have hP : Solecki.PIdeal I := by
      by_contra hNot
      exact Solecki.idealHead_not_polish_orbit_of_not_pIdeal I hNot mAct hF
    by_contra hNon
    obtain ⟨P,_,hP₁⟩ := Solecki.rawExhaustion_of_pIdeal I hP
    let M := Submeasure.regularize P
    have hM : ∀ s : Set ℕ,I.small s↔M.Exh s :=
      fun s=>(hP₁ s).trans (Submeasure.regularize_preserves_exh P s).symm
    obtain ⟨S,hS,hNo⟩ := nonstandard_exhausted_ideal_has_nonexhausting_singleton_tail I M hM hNon
    exact represented_idealHead_not_SInf_of_tall_tail I M hM S hS
      (fun h=>hNo ((hM S).mpr h)) hF
  · intro h
    exact ⟨fun _=>1,(standardMarked_to_jOne I h).trans
      (MarkedRank.jOne_classifiable_unary.trans unaryIso_to_relIso)⟩

end
end InvariantsUniversality.MarkedFreeze

#print axioms InvariantsUniversality.MarkedFreeze.model_classification_threshold
