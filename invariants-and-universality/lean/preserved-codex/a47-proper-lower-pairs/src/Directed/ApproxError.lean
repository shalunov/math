import Directed.ApproxStage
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

def after (T₀ : N M → N M → Real M → Prop) (m : N M) (i t : N M) (Z : Real M) :=
  m ≤ t ∧ T₀ i t Z ∧ ¬T₀ i m Z

theorem after_stage (d : Stages X T₀) (m : N M) : Stages X (after T₀ m) := by
  constructor
  · rintro _ _ _ _ e ⟨p,h,g⟩
    exact ⟨p,d.localAt _ _ _ _ e h,fun z => g (d.localAt _ _ _ _ (flip (e.mono p)) z)⟩
  · rintro _ _ _ e _ ⟨p,h,g⟩
    exact ⟨ll p e,d.grow _ _ _ e _ h,g⟩
  exact (Check.le (kon _) ident.right.left).both
    ((d.check ident.left ident.right.left ident.right.right).both
      (d.check ident.left (kon _) ident.right.right).neg)

theorem late_thin (d : Stages X T₀) (u : realizes T₀ U) (p : NearStage U i (S k) m) :
    Thin (fun Z => ¬T₀ i m Z ∧ ∃ n, T₀ i n Z) (S k) := by
  have c : _root_.Edge.cheap (after T₀ m) i k := by
    intro t
    rcases total m t with l|l
    · have e : after T₀ m i t = Tail U i m t := by
        funext Z
        simp only [after,Tail,l,true_and,u _ _ _]
      rw [e]
      exact near_tail p l
    have h : size (after T₀ m i t) t = 0 :=
      (Card.zero (P:=slice (after T₀ m i t) t) (fun _ ⟨_,_,e⟩ => nlt e.1 l)).value
    rw [h,zero_stretch]
    exact zle _
  apply (row_thin (after_stage d m) c).sub
  rintro Z ⟨a,t,g⟩
  exact ⟨plus m t,leP _ _,d.grow _ _ _ (leQ _ _) Z g,a⟩

def PiThree (T₀ : N M → N M → Real M → Prop) (Z : Real M) :=
  ∀ i, ∃ j, ∀ t, ¬T₀ (cp i j) t Z

def rounded (T₀ : N M → N M → Real M → Prop) (f : Fn M) (v t : N M) (Z : Real M) :=
  ∃ j, j < t ∧ f (cp (cp (lo v) j) (S (plus (hi v) (cp (lo v) j)))) ≤ t ∧
    ¬T₀ (cp (lo v) j) (f (cp (cp (lo v) j) (S (plus (hi v) (cp (lo v) j))))) Z

end Game

end Observation

end Directed
