import Directed.PriceStage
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

def augmented (X P W : Real M) := join X (join P (fstTape W))

theorem augment_scan (p : TLe P X) : twoScan X (augmented X P) := by
  refine ⟨((Scan.fixed (TLe.refl X)).pair ((Scan.fixed p).pair (Scan.first X))).1,?_⟩
  intro V W n v
  exact LeastPredecessor.Internal.weave (same _ _)
    (LeastPredecessor.Internal.weave (same _ _) (first_agree v))

theorem answer_scan (X : Real M) : twoScan X sndTape := by
  refine ⟨(Scan.second X).1,?_⟩
  intro V W n h
  obtain ⟨Z,A,rfl⟩ := join_surj V
  obtain ⟨Y,B,rfl⟩ := join_surj W
  rw [snd_join,snd_join]
  exact (Energy.agree_parts h).2

def localSignal (X P C : Real M) :=
  signalAt (feeStage C) (augmented X P) sndTape

theorem all_local (P : Real M) (c : TLe C X) (h : priceAt μ (fstTape W) C) :
    protectedAt (augmented X P W) (μ (fstTape W)) (sndTape W) ↔
      ∀ i, ¬lim (byIndex (localSignal X P C) i) W :=
  signal_iff (feeStage_stages c) (stage_prices h)

def localException (X P U C : Real M) (i : N M) (W : Real M) :=
  ¬OpenAt U 0 (fstTape W) ∧ lim (byIndex (localSignal X P C) i) W

theorem local_presented (p : TLe P X) (c : TLe C X) (u : TLe U X) (i : N M) :
    Presented X (localException X P U C i) :=
  (off_open u).both ⟨_,byIndex_stages
    (signal_stages (augment_scan p) (answer_scan X) (feeStage_stages c)) i,fun _ => Iff.rfl⟩

theorem test_full (ad : AD M) (s : MapD σ) (X : Real M) : law σ (protectedAt X σ) := by
  let L₀ i Y := passes X σ i (σ Y)
  have d : ChoiceDef M L₀ := fun i x => passesD s X i (s x)
  apply AE.mono (P:=fun t => ∀ i, L₀ i t) _ (fun _ t => protected_iff.mpr t)
  apply all_fair ad d
  intro i
  by_cases g : ∃ f, selectedTest X σ i f
  · obtain ⟨f,a,c,h⟩ := g
    apply (priced_full ad s c.1 h).mono
    intro t v G w
    have e : val M G = f := funext fun n => (w.1 _ _).mp (a.gives n)
    rwa [e]
  exact certain fun _ G v => (g ⟨_,v⟩).elim

end Game

end Observation

end Directed
