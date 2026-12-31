import Directed.CommonReceiver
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

def slots (E : Real M → Prop) (k j : N M) := if E (atom k j) then (1 : N M) else 0

theorem slots_in (d : Region M E) (k : N M) : Inside (slots E k) :=
  graph_exists (Num.cond (d (atomD (Num.const k) (Num.norm (V.root M))))
    (Num.const _) (Num.const _))

theorem slots_sum (d : Region M E) (l : Local k E) :
    sigma (pow k) (slots E k) = size E k := by
  have h : LocalPred M (fun i => E (atom k i)) := fun i => d (atomD (Num.const _) i)
  have u := tally_card (P:=fun i => E (atom k i)) h (pow k)
  have v := size_card d k
  unfold slots
  rw [Energy.tally_eq]
  apply anti
  · apply u.le v (f:=Product.binaryWord k) (graph_exists (Product.binaryWordD _ (Num.norm (V.root M))))
    · rintro i ⟨e,z⟩
      refine ⟨atom k i,?_,e⟩
      exact number_inj _ _ (Product.binary_spec z).1 ⟨_,rfl⟩
        (by rw [number_cyl,atom_rank z];exact (Product.binary_spec z).2)
    rintro i j ⟨_,a⟩ ⟨_,b⟩ e
    exact (Product.binary_spec a).2.symm.trans
      ((congrArg (number k) e).trans (Product.binary_spec b).2)
  apply v.le u (number_in k)
  · rintro _ ⟨X,rfl,q⟩
    rw [number_cyl]
    refine ⟨l X _ (agreeCyl ?_) q,rank_bound _ _⟩
    rw [rank_inj (atom_rank (rank_bound X k)).symm]
    exact own _ _
  rintro _ _ ⟨X,rfl,_⟩ ⟨Y,rfl,_⟩ a
  exact number_inj _ _ ⟨X,rfl⟩ ⟨Y,rfl⟩ a

theorem fee_sum (d : Region M E) (l : Local k E) (a : lo t ≤ k) :
    sigma (pow k) (fee (slots E k) k t) =
      size (meet E (fun x => ¬Shift.panel t x)) k := by
  rw [← slots_sum (meetR d (fun x => (panelR t x).neg))
    (meetL l ((panelL t).neg.upward a))]
  congr 1
  funext i
  by_cases h : Shift.panel t (atom k i) <;> simp [fee,slots,meet,h]

end Game

end Observation

end Directed
