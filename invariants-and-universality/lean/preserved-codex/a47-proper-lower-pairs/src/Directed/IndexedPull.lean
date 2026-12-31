import Directed.IndexedCap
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

def layer (P : Real M) (T₀ : N M → N M → Real M → Prop) (i : N M) :=
  through (lo i) P (underCap (lo i) P (hi i) T₀)

def atlas (P : Real M) (T₀ : N M → N M → Real M → Prop) (j : N M) :=
  front (layer P T₀ (lo j)) (hi j)

theorem layer_stage (p : TLe P X) (d : Stages X T₀) (i : N M) :
    Stages X (layer P T₀ i) :=
  through_stages _ p (underCap_stages _ _ p d)

theorem layer_check (p : TLe P X) (d : Stages X T₀) (x : Computes (bit X) a)
    (y : Computes (bit X) b) (z : Computes (bit X) c) (w : Computes (bit X) f) :
    Check (bit X) (fun i => layer P T₀ (a i) (b i) (c i) (sample (f i))) := by
  unfold layer _root_.Edge.through underCap
  apply checkSome _ z
  exact ((Check.le (y.ap ident.left) ident.right.left).both
    ((indexed_cross (x.left.ap ident.left) p (x.right.ap ident.left) ident.right.right
      (y.ap ident.left)).neg.both (d.check (y.ap ident.left) ident.right.left ident.right.right))).both
    (indexed_writes (x.left.ap ident.left) ((Digits.fixed p).weave (Digits.word (w.ap ident.left)))
      (z.ap ident.left) ((y.ap ident.left).add ident.right.left) (Digits.word ident.right.right))

theorem atlas_stage (p : TLe P X) (d : Stages X T₀) : Stages X (atlas P T₀) := by
  have z := fun i => front_stages (layer_stage p d i)
  refine ⟨fun j => (z _).localAt _,fun j => (z _).grow _,?_⟩
  unfold atlas front
  apply checkEvery _ ident.left.right
  exact layer_check p d ident.left.left.left ident.right ident.left.right.left ident.left.right.right

theorem cheap_layers (ad : AD M) (p : TLe P X) (d : Stages X T₀)
    (z : ∀ k, Thin (lim T₀) k) (i k : N M) :
    ∃ n, _root_.Edge.cheap (atlas P T₀) (cp i n) k := by
  have null (j) : Thin (lim (layer P T₀ i)) j := by
    apply (pull_null ad (lo i) P (hi i) (limR d) z j).sub
    intro V w
    obtain ⟨Y,y,t⟩ := (through_iff (underCap_stages (lo i) (hi i) p d)).mp w
    exact ⟨Y,y,(underCap_iff d).mp t⟩
  obtain ⟨n,h⟩ := front_cheap ad (layer_stage p d i) null (S k)
  have a := front_stages (layer_stage p d i)
  refine ⟨n,?_⟩
  simp only [_root_.Edge.cheap,atlas,lo_cp,hi_cp]
  intro t
  exact clopen_price (checked_region (a.localAt _ _) (a.check (kon _) (kon _) ident))
    (a.localAt _ _) (h.sub fun _ r => ⟨t,r⟩)

end Game

end Observation

end Directed
