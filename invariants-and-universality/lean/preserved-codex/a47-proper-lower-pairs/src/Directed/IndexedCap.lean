import Directed.FiberReceiver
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

theorem indexed_out {Y₁ : N M → Real M} (d : Computes (bit X) c) (y : LeastPredecessor.Internal.Digits X Y₁)
    (t : Computes (bit X) a) (j : Computes (bit X) b) (r : Computes (bit X) f) :
    Check (bit X) (fun i => out (c i) (Y₁ i) (a i) (b i) (f i)) := by
  unfold out
  apply checkSome _ t
  exact (varyingVerified (y.pre ident.left) ident.right).both
    (rowPC ident.right (d.ap ident.left) (j.ap ident.left) (r.ap ident.left))

theorem indexed_writes {Y₁ Z₁ : N M → Real M} (d : Computes (bit X) c) (y : LeastPredecessor.Internal.Digits X Y₁)
    (t : Computes (bit X) a) (j : Computes (bit X) b) (z : LeastPredecessor.Internal.Digits X Z₁) :
    Check (bit X) (fun i => writes (c i) (Y₁ i) (a i) (b i) (Z₁ i)) := by
  unfold writes
  apply checkEvery _ j
  exact indexed_out (d.ap ident.left) (y.pre ident.left) (t.ap ident.left) ident.right
    (z.get ident.left ident.right)

theorem indexed_trial {Y₁ : N M → Real M} (d : Computes (bit X) c) (p : TLe P X)
    (y : LeastPredecessor.Internal.Digits X Y₁) (j : Computes (bit X) b) (t : Computes (bit X) a) :
    Computes (bit X) (fun i => size (trial (c i) P (Y₁ i) (b i) (a i)) (a i)) := by
  apply sizePC t (fun _ => trialL _ _ _ _ _)
  exact indexed_writes (d.ap ident.left) ((Digits.fixed p).weave (Digits.word ident.right))
    (t.ap ident.left) (j.ap ident.left) (y.pre ident.left)

theorem indexed_cross (d : Computes (bit X) c) (p : TLe P X) (k : Computes (bit X) f)
    (j : Computes (bit X) b) (t : Computes (bit X) a) :
    Check (bit X) (fun i => cross (c i) P (f i) (a i) (sample (b i))) := by
  unfold cross
  apply checkSome _ t.succ
  exact Check.lt (shiftPC
    (box_count (Digits.word (j.ap ident.left)) ident.right (t.ap ident.left))
    (k.ap ident.left))
    (indexed_trial (d.ap ident.left) p (Digits.word (j.ap ident.left)) ident.right (t.ap ident.left))

end Game

end Observation

end Directed
