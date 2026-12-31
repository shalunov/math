import Directed.PositiveCarrier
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

/-- The compact image is identified using only finite coordinate covers.
The quantifier over output coordinates is internal. -/
theorem closed_image (s : MapD σ)
    (v : ∀ x, safe U x → ∀ i z, (bit (σ x) i ≠ z ↔ OpenAt C (cp i z) x)) :
    ∃ V, ∀ y, safe V y ↔ ∃ x, safe U x ∧ σ x = y := by
  let E₀ := fun y => ¬ ∃ x, safe U x ∧ σ x = y
  have r : Region M E₀ := by
    intro Γ A _ y
    apply D.neg
    apply D.exR
    let x := RV.view (V.last A)
    exact (openR U 0 x).neg.and (((s x).v.eq y.up.v).congr fun _ =>
      ⟨Real.ext,fun p => congrArg Real.v p⟩)
  have a : Overt E₀ := by
    intro y h
    let i := Num.norm (V.root M)
    obtain ⟨W,w⟩ := mark_set (fun j t => Mark C (cp (hi j) (bit y (hi j))) t)
      (IU821FO.markD (RV.const _) (i.lo.hi.cp (bitD (RV.const y) i.lo.hi)) i.hi)
    have e (x) (u : safe U x) (j) : OpenAt W (cp 0 j) x ↔ bit (σ x) j ≠ bit y j := by
      rw [v x u]
      simp only [OpenAt,w,hi_cp]
    have b (x) (u : safe U x) : ∃ j, OpenAt W (cp 0 j) x := by
      apply byContradiction
      intro p
      exact h ⟨x,u,Real.by_bit (fun j => not_not.mp (fun q => p ⟨j,(e x u j).mpr q⟩))⟩
    obtain ⟨n,p⟩ := finite_subcover b
    refine ⟨n,?_⟩
    rintro z t ⟨x,u,rfl⟩
    obtain ⟨j,l,d⟩ := p _ u
    exact (e _ u _).mp d (t j l).symm
  obtain ⟨V,p⟩ := solo_open r a
  exact ⟨V,fun y => by simp only [safe,p,E₀,not_not]⟩

end Observation

end Directed
