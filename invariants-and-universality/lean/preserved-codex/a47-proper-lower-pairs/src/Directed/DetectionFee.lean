import Directed.DetectionStep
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

def feeOK (σ : Real M → Real M) (i w : N M) :=
  Thin (fun t => Shift.panel w (σ t)) (ev (S i))

def feePC (X : Real M) (σ : Real M → Real M) :=
  Check (bit X) (fun i => feeOK σ (lo i) (hi i))

theorem feeOKD (s : MapD σ) (a : Num A p) (b : Num A q) :
    D A (fun z => feeOK σ (p z) (q z)) := by
  apply coverD (a.s.add a.s)
  exact panelD b.up.up (s (RV.view (IU823FO.V.last _)))

theorem feeCheck (h : feePC X σ) (a : Computes (bit X) f) (b : Computes (bit X) g₁) :
    Check (bit X) (fun i => feeOK σ (f i) (g₁ i)) := by
  apply (Check.pre h (a.pair b)).congr
  intro i
  simp only [lo_cp,hi_cp]

def feeHit (T₀ : N M → N M → Real M → Prop) (i w : N M) :=
  T₀ (cp i (lo w)) (hi w)

def feeThreshold (T₀ : N M → N M → Real M → Prop) (σ : Real M → Real M)
    (k n i w : N M) := feeOK σ i (lo w) ∧ atleast (feeHit T₀ i w) (hi w) k n

def feasible (T₀ : N M → N M → Real M → Prop) (σ : Real M → Real M) (k n : N M) :=
  ∀ i, ∃ w, feeThreshold T₀ σ k n i w

theorem feeHitD (d : Stages X T₀) (a : Num A p) (b : Num A q) (c : RV A x) :
    D A (fun z => feeHit T₀ (p z) (q z) (x z)) :=
  by unfold feeHit; exact CohenInternal.stageVarD d (a.cp b.lo) b.hi c

theorem feeThresholdCheck (d : Stages X T₀) (s : feePC X σ) (k n : N M) :
    Check (bit X) (fun i => feeThreshold T₀ σ k n (lo i) (hi i)) := by
  have u : Computes (bit X) (fun i => size (feeHit T₀ (lo i) (hi i)) (hi (hi i))) := by
    apply sizePC (P:=fun i => feeHit T₀ (lo i) (hi i)) ident.right.right (fun _ => d.localAt _ _)
    exact d.check (ident.left.left.pair ident.left.right.left) ident.left.right.right ident.right
  exact (feeCheck s ident.left ident.right.left).both
    (Check.le (shiftPC (kon n) ident.right.right) (shiftPC u (kon k)))


theorem feeThresholdD (d : Stages X T₀) (s : MapD σ) (k : N M)
    (n : Num A p) (a : Num A q) (b : Num A r) :
    D A (fun w => feeThreshold T₀ σ k (p w) (q w) (r w)) := by
  have g : Num A (fun w => size (feeHit T₀ (q w) (r w)) (hi (r w))) :=
    Predictor.measureD (P:=fun w => feeHit T₀ (q w) (r w)) b.hi
      (feeHitD d a.up.up b.up.up (RV.view (IU823FO.V.last _)))
  unfold feeThreshold atleast
  exact (feeOKD s a b.lo).and ((stretchD n b.hi).le (stretchD g (Num.const k)))

theorem feasibleD (d : Stages X T₀) (s : MapD σ) (k : N M) :
    LocalPred M (feasible T₀ σ k) := by
  intro Γ A _ n
  unfold feasible
  apply IU823FO.D.allN
  apply IU823FO.D.exN
  exact feeThresholdD d s k n.up.up (Num.norm (IU823FO.V.last A)).up
    (Num.norm (IU823FO.V.last A.up))

end Game

end Observation

end Directed
