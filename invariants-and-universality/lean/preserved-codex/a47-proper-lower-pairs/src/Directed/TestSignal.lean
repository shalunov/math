import Directed.TestAttempt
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
open LeastPredecessor.Internal IU8114.Finite FirstJump.Minima.Internal _root_.Edge
variable {T₀ : N M → N M → Real M → Prop}
variable {ρ : Real M → Real M → Prop}
variable {φ ψ : Real M → Real M}

def signalAt (T₀ : N M → N M → Real M → Prop) (φ ψ : Real M → Real M) (j t : N M) (W : Real M) :=
  valAt T₀ φ ψ (lo j) (hi j) 0 t W ∧
    ∃ i, i < t ∧ hi j < i ∧ valAt T₀ φ ψ (lo j) i 1 t W

def byIndex (T₀ : N M → N M → Real M → Prop) (e i : N M) := T₀ (cp e i)

theorem byIndex_stages (d : Stages X T₀) (e : N M) : Stages X (byIndex T₀ e) :=
  ⟨fun _ => d.localAt _,fun _ => d.grow _,
    d.check ((kon e).pair ident.left) ident.right.left ident.right.right⟩

theorem signal_stages (p : twoScan X φ) (q : twoScan X ψ) (d : Stages X T₀) :
    Stages X (signalAt T₀ φ ψ) := by
  constructor
  · rintro _ _ _ _ h ⟨u,i,l,b,a⟩
    exact ⟨valAtL p q d _ _ _ _ _ _ h u,i,l,b,valAtL p q d _ _ _ _ _ _ h a⟩
  · rintro _ _ _ h _ ⟨u,i,l,b,a⟩
    exact ⟨valAtG d h u,i,tll l h,b,valAtG d h a⟩
  unfold signalAt
  apply (valAtPC p q d _ ident.left.left ident.left.right ident.right.left ident.right.right).both
  apply checkSome _ ident.right.left
  exact (Check.lt ident.left.left.right ident.right).both
    (valAtPC p q d _ ident.left.left.left ident.right ident.left.right.left ident.left.right.right)

def pricesAt (T₀ : N M → N M → Real M → Prop) (W : Real M) (σ : Real M → Real M) :=
  ∀ i w, feeOK σ i w ↔ ∃ t, T₀ (cp i w) t W

theorem signal_valid (a : pricesAt T₀ W σ)
    (u : lim (byIndex (signalAt T₀ φ ψ) e) W) :
    ∃ f, Computes (bit (φ W)) f ∧ priced σ f ∧ ¬rejects f (ψ W) := by
  have v (i) : ∃ w t, firstAnswer (φ W) e i w ∧ T₀ (cp i (hi w)) t W := by
    obtain ⟨t,h⟩ := u i
    simp only [byIndex,signalAt,lo_cp,hi_cp] at h
    obtain ⟨w,_,_,p,q,_⟩ := h.1
    exact ⟨w,t,p,q⟩
  obtain ⟨f,c,b⟩ := answers_total (φ W) e
    (fun i => by obtain ⟨w,_,h,_⟩ := v i; exact ⟨w,h⟩)
  refine ⟨f,c,fun i => (a _ _).mpr ?_,?_⟩
  · obtain ⟨w,t,h,q⟩ := v i
    rw [←b _ _ h]
    exact ⟨t,q⟩
  rintro ⟨k,h⟩
  obtain ⟨t,s⟩ := u k
  simp only [byIndex,signalAt,lo_cp,hi_cp] at s
  obtain ⟨i,_,l,w,_,_,g,_,p⟩ := s.2
  apply h i l
  rw [←b _ _ g]
  exact (p rfl).2

end Game

end Observation

end Directed
