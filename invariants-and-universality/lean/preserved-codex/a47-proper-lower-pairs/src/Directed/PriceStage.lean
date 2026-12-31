import Directed.PriceDecide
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

def feeStage (C : Real M) (i t : N M) (W : Real M) :=
  ∃ w, w < t ∧ ev (lo w) ≤ t ∧ listed C (cp i 1) w (fstTape W)

theorem first_agree (g : Agree V W (ev n)) : Agree (fstTape V) (fstTape W) n := by
  obtain ⟨Z,X,rfl⟩ := join_surj V
  obtain ⟨Y,B,rfl⟩ := join_surj W
  rw [fst_join,fst_join]
  exact (Energy.agree_parts g).1

theorem listed_transfer (g : Agree V W (ev (lo w))) (p : listed C i w (fstTape V)) :
    listed C i w (fstTape W) :=
  ⟨p.1,fun j l => ((first_agree g) j l).symm.trans (p.2 j l)⟩

theorem feeStage_stages (c : TLe C X) : Stages X (feeStage C) := by
  constructor
  · rintro _ _ _ _ h ⟨w,l,v,g⟩
    exact ⟨w,l,v,listed_transfer (h.mono v) g⟩
  · rintro _ _ _ h _ ⟨w,l,v,g⟩
    exact ⟨w,tll l h,ll v h,g⟩
  unfold feeStage
  apply checkSome _ ident.right.left
  exact (Check.le (ident.right.left.add ident.right.left) ident.left.right.left).both
    (listedPC c (ident.left.left.pair (kon 1)) ident.right
      ((Scan.first X).1 (Digits.word ident.left.right.right)))

theorem stage_prices (p : priceAt μ (fstTape W) C) :
    pricesAt (feeStage C) W (μ (fstTape W)) := by
  intro i w
  rw [price_affirm p,listed_open]
  constructor
  · rintro ⟨y,u⟩
    exact ⟨plus (S y) (ev (lo y)),y,tll (next _) (leP _ _),leQ _ _,u⟩
  rintro ⟨_,y,_,_,u⟩
  exact ⟨y,u⟩

theorem off_open (c : TLe C X) : Presented X (fun W => ¬OpenAt C 0 (fstTape W)) := by
  let H (j t : N M) (W : Real M) := ev (lo j) ≤ t ∧ ¬listed C 0 j (fstTape W)
  have d : Stages X H := by
    constructor
    · exact fun _ _ _ _ g a => ⟨a.1,fun y => a.2 (listed_transfer (flip (g.mono a.1)) y)⟩
    · exact fun _ _ _ g _ a => ⟨ll a.1 g,a.2⟩
    exact (Check.le (ident.left.left.add ident.left.left) ident.right.left).both
      (listedPC c (kon _) ident.left ((Scan.first X).1 (Digits.word ident.right.right))).neg
  refine ⟨H,d,fun W => ?_⟩
  simp only [listed_open]
  exact ⟨fun h ⟨j,t⟩ => (h j).choose_spec.2 t,fun h j => ⟨_,refl _,fun y => h ⟨j,y⟩⟩⟩

end Game

end Observation

end Directed
