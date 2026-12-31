import Directed.PauseContest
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

def lateBound (H : M.obj) (g : Fn M) (Y : Real M) :=
  ∃ k, ∀ i, k < i → expiry H Y i ≤ g i

def avoided (H : M.obj) (b : Fn M) (X Y : Real M) :=
  ∃ k, ∀ i, k < i → ¬collision H b Y i X

theorem avoidedD (H : M.obj) (v : Inside b) : BiRegion M (avoided H b) := by
  intro Γ A _ _ x y
  apply D.exN
  apply D.allN
  let i := Num.norm (V.last A.up)
  exact ((Num.norm (V.last A)).up.lt i).imp (collisionD H (FnV.fixed v) y.up.up i x.up.up).neg

theorem lateBoundR (H : M.obj) (h : Inside f) : Region M (lateBound H f) := by
  intro Γ A _ x
  apply D.exN
  apply D.allN
  let i := Num.norm (V.last A.up)
  exact ((Num.norm (V.last A)).up.lt i).imp
    ((expiryD H x.up.up i).le ((FnV.fixed h).call i))

theorem avoid_full (ad : AD M) (t : tested D₀) (h : Inside b) (H : M.obj) :
    AE (fun X => D₀ (avoided H b X)) := by
  apply t _ (avoidedD H h)
  intro Y
  exact summable_avoid ad (L:=collision H b Y)
    (fun i x => collisionD H (FnV.fixed h) (RV.const Y) i x)
    (fun i => rank_thin _ _)

theorem pause_strategy (ad : AD M) (a : classD D₀) (d : FilterLaw D₀) (t : tested D₀)
    (w : ∀ g, Inside g → ¬D₀ (lateBound H g)) :
    ∃ f, Inside f ∧ ∀ p q, Inside p → Inside q → PlaysII f p q → scenario D₀ H p q := by
  rcases determine ad (P:=fun p q => ¬scenario D₀ H p q) (scenarioD a H) with ⟨f,h,l⟩|⟨f,h,l⟩
  · have v := proposed_in h
    obtain ⟨X,b⟩ := AE.exists_mem (avoid_full ad t v H)
    have u := told_in v X
    refine (l _ _ (runI_in h u) u (playsI h u) ⟨X,?_,?_⟩).elim
    · intro i
      simp only [stakes,told,lo_cp,hi_cp]
      exact ⟨leP _ _,reported h X i,trivial⟩
    intro z r
    rw [show stakes (told (proposed f) X) = proposed f from
      funext fun j => lo_cp _ _] at r
    have r₁ : Region M (avoided H (proposed f) X) := fun y => avoidedD H v (RV.const _) y
    have r₂ : Region M (outlook H (proposed f) X (val M z)) :=
      fun y => outlookD H (FnV.fixed v) (RV.const _) (FnV.fixed (fnVal _ _)) y
    apply w _ (fnVal M z)
    apply d.upward _ _ (fun y => (r₁ y).and (r₂ y)) (lateBoundR H (fnVal M z))
      (d.inter _ _ r₁ r₂ b r)
    rintro y ⟨⟨i,p⟩,⟨j,q⟩⟩
    exact ⟨plus i j,fun n e =>
      (q _ (llt (leQ _ _) e)).resolve_right (p _ (llt (leP _ _) e))⟩
  exact ⟨f,h,fun p q u v i => not_not.mp (l p q u v i)⟩

end Game

end Observation

end Directed
