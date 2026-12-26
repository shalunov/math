import IU1077Multiplier
import IU1077Cocycle

set_option autoImplicit false
open scoped Classical Pointwise commutatorElement
namespace IU1077
noncomputable section
open Subgroup Function InvariantsUniversality.RankCut

abbrev Witness (J D : Type) [Group J] := Wr (Cover.U J × D)

variable {J D K : Type} [Group J] [Group D] [Group K]
    [Infinite J] [IsSimpleGroup J] [Group.FG J] [Group.FG D]

theorem witness_fg : Group.FG (Witness J D) := by
  have : Group.IsPerfect J := simple_perfect
  have : Group.FG (Cover.U J) := Cover.fg
  exact Wr.fg

theorem witness_countable : Countable (Witness J D) := by
  have : Group.FG (Witness J D) := witness_fg
  exact countable_fg _

def witnessMap (J D : Type) [Group J] [Group D] : Witness J D →* J × D :=
  baseMap (Cover.π J) D

theorem witness_base (hj : QuasiFinite J) (hd : QuasiFinite D) :
    Surjective (witnessMap J D) ∧ Countable (Subgroup (J × D)) ∧
    ⁅⁅(witnessMap J D).ker,(witnessMap J D).ker⁆,⁅(witnessMap J D).ker,(witnessMap J D).ker⁆⁆ =
      (⊥ : Subgroup (Witness J D)) := by
  have : Group.IsPerfect J := simple_perfect
  exact ⟨baseMap_onto _ Cover.onto,countable_subgroups hj hd,
    baseMap_metabelian _ Cover.central⟩

variable [Infinite D] [IsSimpleGroup D]

/-- For *each* countable host there is a prime set whose marked quotient cannot
map to that host with finite kernel. The host is quantified before the prime set. -/
theorem missed_layer (e : center (Cover.U J) ≃* FreeCentre)
    (D K : Type) [Group D] [Group.FG D] [Infinite D] [IsSimpleGroup D]
    [Group K] [Countable K] :
    ∃ P : Pr, ∀ ρ : L e P D →* K, ¬ Finite ρ.ker := by
  have : Group.IsPerfect J := simple_perfect
  have : Group.FG (Cover.U J) := Cover.fg
  have hker := Cover.kernel (simple_center J)
  have h := IU1077FiniteKernelCountability.no_common_countable_host
    (fun P => L e P D) (fun _ => inferInstance)
    (fun P => prod_noFiniteNormal
      (layer_noFiniteNormal e P _ hker Cover.onto (simple_center J) simple_noFiniteNormal)
      simple_noFiniteNormal)
    (fun P Q => separate e P _ hker Cover.onto (simple_center J) (simple_center D) Q) K
  exact not_forall.mp h |>.imp fun _ hP ρ hf => hP ⟨ρ,hf⟩

/-- A reduction of subgroup conjugacy to any free countable action would
produce an actual binary-shift cocycle with no measurable untwisting.
This uses the precise countability obstruction and does not assume rigidity. -/
theorem obstruction [Countable K] {X : Type} [MeasurableSpace X] [StandardBorelSpace X]
    [MulAction K X] [MeasurableConstSMul K X] [IsCancelSMul K X]
    (e : center (Cover.U J) ≃* FreeCentre)
    (f : Subgroup (Witness J D) → X)
    (h : BorelReduction (sigmaRel (Witness J D)) (MulAction.orbitRel K X) f) :
    ∃ (P : Pr) (c : Cocycle (L e P D) K),
      ∀ ρ : L e P D →* K, ∀ t : (L e P D → Bool) → K, ¬ Untwists c ρ t := by
  have : Group.IsPerfect J := simple_perfect
  have : Group.FG (Cover.U J) := Cover.fg
  obtain ⟨P,hP⟩ := missed_layer e D K
  have : Countable (L e P D) := countable_fg _
  let g (b : L e P D → Bool) := (Wr.lampsOn b).comap (Wr.push (quotientMove e P D))
  have hg : BorelReduction (bernoulli (L e P D)) (sigmaRel (Witness J D)) g :=
    Wr.shift_reduction _ (quotientMove_onto e P)
  have hr : BorelReduction (bernoulli (L e P D)) (MulAction.orbitRel K X) (f ∘ g) :=
    ⟨h.1.comp hg.1,fun b a => (hg.2 b a).trans (h.2 _ _)⟩
  obtain ⟨c,hc⟩ := extract_cocycle hr
  exact ⟨P,c,fun ρ t he => hP ρ (kernel_finite hr c hc ρ t he)⟩

end
end IU1077
