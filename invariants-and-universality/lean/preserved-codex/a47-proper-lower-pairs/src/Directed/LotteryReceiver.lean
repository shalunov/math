import Directed.LotteryBound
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

namespace Game
variable {a₀ b₀ : Γ → Fn M} {r : Γ → N M}

def measuresEveryPart (D₀ : FullClass M) :=
  ∀ B, Region M B → ¬D₀ (fun y => ¬B y) → ∃ σ, MapD σ ∧ AC (law σ) D₀ ∧ law σ B

def slowPart (D₀ : FullClass M) :=
  ∃ B, Region M B ∧ ¬D₀ (fun y => ¬B y) ∧ slow (restrictTo D₀ B)

theorem concentrated (ad : AD M) (dc : DC M) (a : classD D₀)
    (b : FilterLaw D₀) (t : tested D₀) :
    measuresEveryPart D₀ ∨ dualFailure M ∨ slowPart D₀ := by
  by_cases l : dualFailure M
  · exact .inr (.inl l)
  by_cases z : slowPart D₀
  · exact .inr (.inr z)
  left
  intro B d q
  have u : ¬slow (restrictTo D₀ B) := fun r => z ⟨B,d,q,r⟩
  obtain ⟨σ,s,w⟩ := ((alternatives ad dc (restrict_coded a d) (restrict_filter dc b d)
    (restrict_proper q) (restrict_tested t d)).resolve_right (not_or.mpr ⟨l,u⟩))
  refine ⟨σ,s,fun E e h => w E e ?_,w B d ?_⟩
  · exact b.upward _ _ e (fun x => (d x).imp (e x)) h (fun _ z _ => z)
  exact b.upward _ _ (univR M) (fun x => (d x).imp (d x)) b.full (fun _ _ => id)

theorem tested_field (ad : AD M) (dc : DC M) (r : regular F) :
    measuresEveryPart (idealFull F) ∨ dualFailure M ∨ slowPart (idealFull F) :=
  concentrated ad dc (ideal_coded r.1) (ideal_filter ad r) (fun _ => test_condition ad r)

theorem tested_joint (ad : AD M) (dc : DC M) (g : DegreeMap J) (h : imageLaw J P)
    (t : High J P C) (r : regular F) :
    measuresEveryPart (idealFull (joint J F P)) ∨ dualFailure M ∨
      slowPart (idealFull (joint J F P)) :=
  tested_field ad dc (joint_regular ad g h t r)

end Game

end Observation

end Directed
