import Directed.TestSignal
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

theorem valAt_some (d : Stages X T₀) (a : pricesAt T₀ W σ)
    (g : Implements (φ W) e f) (p : priced σ f) (i z : N M)
    (v : z = 1 → Shift.panel (f i) (ψ W)) : ∃ t, valAt T₀ φ ψ e i z t W := by
  obtain ⟨w,l,u⟩ := answer_exists g i
  obtain ⟨t,q⟩ := (a i _).mp (p i)
  let m := plus (ev (lo (hi w))) t
  refine ⟨plus (S w) (plus (ev w) m),w,tll (next _) (leP _ _),ll (leP _ _) (leQ _ _),l,?_,?_⟩
  · rw [u]
    exact d.grow _ _ _ (ll (leQ _ _) (ll (leQ _ _) (leQ _ _))) _ q
  intro r
  exact ⟨ll (leP _ _) (ll (leQ _ _) (leQ _ _)),by rw [u];exact v r⟩

theorem signal_reached (d : Stages X T₀) (a : pricesAt T₀ W σ)
    (g : Implements (φ W) e f) (p : priced σ f) (u : ¬rejects f (ψ W)) :
    lim (byIndex (signalAt T₀ φ ψ) e) W := by
  intro j
  obtain ⟨i,l,m⟩ : ∃ i, j < i ∧ Shift.panel (f i) (ψ W) :=
    byContradiction fun v => u ⟨j,fun i t b => v ⟨i,t,b⟩⟩
  obtain ⟨t,c⟩ := valAt_some (ψ:=ψ) d a g p j 0 (fun h => (nz h.symm).elim)
  obtain ⟨s,b⟩ := valAt_some (ψ:=ψ) d a g p i 1 (fun _ => m)
  refine ⟨plus t (plus (S i) s),?_⟩
  simp only [byIndex,signalAt,lo_cp,hi_cp]
  exact ⟨valAtG d (leP _ _) c,i,tll (next _) (ll (leP _ _) (leQ _ _)),l,
    valAtG d (ll (leQ _ _) (leQ _ _)) b⟩

theorem signal_iff (d : Stages X T₀) (a : pricesAt T₀ W σ) :
    protectedAt (φ W) σ (ψ W) ↔ ∀ e, ¬lim (byIndex (signalAt T₀ φ ψ) e) W := by
  constructor
  · intro b e h
    obtain ⟨f,g,p,r⟩ := signal_valid a h
    exact r (b f g p)
  intro c f g p
  obtain ⟨e,w⟩ := Finite.compile g
  exact byContradiction fun r => c e (signal_reached d a w p r)

end Game

end Observation

end Directed
