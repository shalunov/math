import Directed.DetectionFee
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

theorem feasible_max (d : Stages X T₀) (s : MapD σ) (k : N M) :
    ∃ n, feasible T₀ σ k n ∧ ¬feasible T₀ σ k (S n) := by
  apply max_index (feasibleD d s k)
  · intro i
    obtain ⟨t,h⟩ := encode (n:=0) (U:=fun _ : Real M => False)
      (fun _ => ((Num.const (0 : N M)).eq (Num.const 1)).congr fun _ => iff_of_false (Ne.symm nz) id) (fun _ _ _ => id)
    refine ⟨cp t 0,?_,?_⟩
    · apply ((certain (M:=M) (F:=fun _ => True) (fun _ => trivial)) (ev (S i))).sub
      intro V u
      rw [lo_cp] at u
      exact ((h _).mp u).elim
    unfold atleast
    rw [zero_stretch]
    exact zle _
  refine ⟨S (pow k),fun i e => ?_⟩
  obtain ⟨w,_,h⟩ := e 0
  have p := ll h (stretch_mono k (size_le (stagesRegion d (cp 0 (lo w)) (hi w)) _))
  rw [scaled_pow] at p
  exact ltS.mpr (cancel_stretch p)

def frequent (T₀ : N M → N M → Real M → Prop) (f : Fn M) :=
  recurs (fun i => feeHit T₀ i (f i))

theorem frequentD (d : Stages X T₀) (g : Inside f) :
    ChoiceDef M (fun i => feeHit T₀ i (f i)) :=
  fun i x => feeHitD d i ((FnV.fixed g).call i) x

theorem frequentR (d : Stages X T₀) (g : Inside f) :
    Region M (frequent T₀ f) := recursR (frequentD d g)

theorem access_max (d : Stages X T₀) (s : MapD σ) (u : feePC X σ) (k : N M) :
    ∃ n f, Computes (bit X) f ∧ (∀ i, feeThreshold T₀ σ k n i (f i)) ∧
      ¬feasible T₀ σ k (S n) := by
  obtain ⟨n,h,b⟩ := feasible_max d s k
  obtain ⟨f,q,p⟩ := choose_check (P:=feeThreshold T₀ σ k n) (feeThresholdCheck d u k n) h
  exact ⟨n,f,q,p,b⟩

end Game

end Observation

end Directed
