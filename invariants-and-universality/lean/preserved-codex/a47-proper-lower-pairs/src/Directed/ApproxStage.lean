import Directed.StrongRoot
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

def realizes (T₀ : N M → N M → Real M → Prop) (U : Real M) :=
  ∀ i n Z, stage U i n Z ↔ T₀ i n Z

theorem chargePC (d : Stages X T₀) (u : realizes T₀ U)
    (p : Computes (bit X) a) (q : Computes (bit X) b) :
    Computes (bit X) (fun i => charge U (a i) (b i)) := by
  apply sizePC (P:=fun i => stage U (a i) (b i)) q (fun _ => stageL _ _ _)
  exact (d.check (p.ap ident.left) (q.ap ident.left) ident.right).congr fun _ => (u _ _ _).symm

theorem stageChoice (d : Stages X T₀) (u : realizes T₀ U) :
    ∃ f : Fn M, Computes (bit (jump X)) f ∧ ∀ i k, NearStage U i k (f (cp i k)) := by
  let H v t := Reaches U (lo (lo v)) (hi (lo v)) (S (lo (hi v))) t
  have c : Check (bit X) (fun i => H (lo i) (hi i)) :=
    Check.le (shiftPC ident.left.right.left.succ ident.right)
      (shiftPC (chargePC d u ident.left.left.left ident.right) ident.left.left.right)
  let L v w := Reaches U (lo v) (hi v) (lo w) (hi w) ∧ ¬∃ t, H (cp v w) t
  have b : Check (bit (jump X)) (fun i => L (lo i) (hi i)) := by
    apply Check.both
    · exact Check.le (shiftPC ident.right.left ident.right.right)
        (shiftPC (chargePC (raiseStages (le_jump _) d) u ident.left.left ident.right.right) ident.left.right)
    apply ((jump_query (P:=H) c).neg).congr
    intro i
    simp only [H,lo_cp,hi_cp]
  have e (v) : ∃ w, L v w := by
    obtain ⟨m,t,p,q⟩ := near_stage U (lo v) (hi v)
    refine ⟨cp t m,?_⟩
    simp only [H,L,lo_cp,hi_cp]
    exact ⟨p,q⟩
  obtain ⟨f,y,p⟩ := choose_check (P:=L) b e
  refine ⟨_,y.right,fun i k => ⟨lo (f (cp i k)),?_⟩⟩
  simpa only [H,L,lo_cp,hi_cp] using p (cp i k)

end Game

end Observation

end Directed
