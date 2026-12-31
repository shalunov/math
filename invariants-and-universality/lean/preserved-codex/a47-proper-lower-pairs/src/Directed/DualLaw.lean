import Directed.DualContent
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
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid RR.Internal.Cubical
open FirstJump.Transfer.Internal (plus_eq)
variable {a₁ b₁ c₁ d₁ u v w₁ : N M} {f₁ g₁ : Fn M} {U₀ : N M → Prop}
set_option maxHeartbeats 2300000
set_option maxRecDepth 4900

theorem single_law (ad : AD M) (a : LocalPred M U₀) (z : blocked U₀ n) :
    ∃ σ : Real M → Real M, MapD σ ∧
      ∀ t, U₀ t → ¬Thin (fun x => ¬Shift.panel t (σ x)) (S (S (S n))) := by
  obtain ⟨m,F,d,v,o⟩ := finite_sequence ad a z
  let H₁ := fun k => allocation k (m k) (F k)
  have h : FamilyD M H₁ := fun i x => allocationD i ((FnV.fixed d).call i) (v i) x
  have t (j) : Inside (F j) := (v (Num.const (A:=base M) j)).internal M.empty
  obtain ⟨σ,s,y⟩ := ordered_compact h (fun j => allocation_ordered (t j) _ _)
  refine ⟨σ,s,?_⟩
  intro u r p
  obtain ⟨j,l,g⟩ := y (lo u) (further (S (S n))) (S u)
  apply nlt _ (o j u r (Sle.mp l))
  apply cover_errors (interruptR u j (m j) (t j)) (interruptL _ _ _ _) p g
  intro x e
  exact or_iff_not_imp_left.mpr fun b q => e (panelL u _ _ q (not_not.mp b))

theorem no_dual_failure (ad : AD M) : ¬dualFailure M := by
  rintro ⟨n,U,a,z,h⟩
  obtain ⟨σ,d,v⟩ := single_law ad a z
  obtain ⟨t,p,q⟩ := h σ d
  exact v t p q

theorem tested_joint_bound (ad : AD M) (dc : DC M) (g : DegreeMap J)
    (h : imageLaw J P) (t : High J P C) (r : regular F) :
    measuresEveryPart (idealFull (joint J F P)) ∨ slowPart (idealFull (joint J F P)) :=
  (tested_joint ad dc g h t r).imp id (fun q => q.resolve_left (no_dual_failure ad))

end Game

end Observation

end Directed
