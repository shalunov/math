import Directed.DualCrossings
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

theorem crossing_size (h : MapD σ) (a : ordered σ k) (m : N M) :
    size (crossing σ k m) m ≤ pow k := by
  let f := fun w => minim (crossAt σ k m w)
  have u : Inside f := graph_exists (minD (P:=fun z => crossAt σ k m (asN M z))
    (crossD h k m (Num.norm (V.root M)).up (Num.norm (V.last _))))
  have e (w) (p : slice (crossing σ k m) m w) : crossAt σ k m w (f w) := by
    obtain ⟨x,rfl,v⟩ := p
    exact (min_spec (SeqDef.row (crossD h k m) _) v).1
  apply (size_card (crossingR h k m) m).le (segment_card _) u
  · intro w p
    obtain ⟨x,y,_,_,eq,_⟩ := e w p
    rw [← eq]
    exact rank_bound _ _
  · intro i j p q t
    exact distinct_crossings a (e i p) (t.symm ▸ e j q : crossAt σ k m j (f i))

theorem crossing_thin (h : MapD σ) (a : ordered σ k) (l : N M) :
    Thin (crossing σ k (plus k l)) l :=
  Reading.clopen_thin (crossingR h _ _) (crossingL _ _ _)
    (ll (stretch_mono _ (crossing_size h a _)) (.inl (stretch_assoc 1 k l).symm))

theorem stable_rank (d : ¬crossing σ k m X) (t : Cyl X m = Cyl Y m) :
    Agree (σ X) (σ Y) k := by
  have e : rank (σ X) k = rank (σ Y) k := by
    apply anti
    · exact (total _ _).resolve_right fun q => d ⟨_,Y,X,t,rfl,rfl,q⟩
    · exact (total _ _).resolve_right fun q => d ⟨_,X,Y,rfl,t,rfl,q⟩
  apply agreeCyl
  rw [rank_inj e]
  exact own _ _

end Game

end Observation

end Directed
