import Directed.ObservationCriterion
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000

namespace Observation
variable {F : Obs M} {μ : Real M → Real M → Real M} {w₀ : Fn M}
variable {E E₁ E₂ : Real M → Prop} {L : N M → Real M → Prop}
open FirstJump.Internal.Estimates
set_option maxHeartbeats 1600000
set_option maxRecDepth 4200

open Reading Predictor
variable {σ : Real M → Real M} {D₀ : FullClass M}
variable {K G₀ I I₀ : M.obj} {v v₀ : Γ → M.obj}

def singularMass (X P R : Real M) (μ : Real M → Real M → Real M) (I : M.obj) :=
  ∃ i, Positive (fun Y => ∃ Z, Finite.Implements (join (join X (join P R)) Y) i (bit Z) ∧
    protectedAt X (experiment μ) (join R Z) ∧ ¬event M I Z)

/-- A failed total-output full event on the protected part has one
actual program index with positive mass. This argument keeps the
protected outputs together before choosing an index. -/
theorem positive_program (ad : AD M) (s : Sampler μ)
    (o : ¬outputLaw (join X (join P R)) (fun Z =>
      protectedAt X (experiment μ) (join R Z) → event M I Z)) :
    singularMass X P R μ I := by
  have d : Region M (fun Z => protectedAt X (experiment μ) (join R Z) → event M I Z) :=
    fun z => (protectedR (experimentD s) X ((RV.const R).join z)).imp (eventD _ _ z)
  obtain ⟨i,l⟩ := not_forall.mp (fun h => o ((output_iff ad d).mpr h))
  refine ⟨i,?_⟩
  apply byContradiction
  intro p
  apply l
  intro k
  apply byContradiction
  intro b
  apply p
  refine ⟨k,fun t => b (t.sub ?_)⟩
  intro y q
  exact byContradiction fun v => q (fun z h a => byContradiction fun e => v ⟨z,h,a,e⟩)

theorem protected_mass (ad : AD M) (s : Sampler μ) (p : probability (F X))
    (v : AC (F X) (outputLaw (join X (join P R))))
    (q : F X (fun z => protectedAt X (experiment μ) (join R z)))
    (w : ¬F X (event M I)) : singularMass X P R μ I := by
  let E₀ := fun z => protectedAt X (experiment μ) (join R z)
  have d : Region M E₀ := fun z => protectedR (experimentD s) X ((RV.const R).join z)
  have e : Region M (fun z => E₀ z → event M I z) := fun z => (d z).imp (eventD _ _ z)
  apply positive_program ad s
  intro t
  have a := p.filter ad
  exact w (a.upward _ _ (fun z => (d z).and (e z)) (eventD M I)
    (a.inter _ _ d e q (v _ e t)) fun _ b => b.2 b.1)

end Observation

end Directed
