import B2CofinalRead
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}


open IU13B1.Large
variable {δ i j m n d e χ κ z r w t₀ I J E : V.obj}
variable {𝓙 : V.obj → Prop} {N₀ : ZFCModel.{0}}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height IU13B1.NativeProjection
variable {p q r₁ r₂ : V.obj}
variable {j' i' L' E' D' Q' T' U' W' w' H' : V.obj}
open RankSets IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
variable {ℓ θ u₀ v₀ Z₀ : V.obj}

variable {G : SharpEMDecoder V} {a₀ : actualAlphabet V δ} {A₀ B₀ : V.obj}
variable {ι : Inclusion V N₀} {x' y' n' f' : N₀.obj}
variable {Λ μ ν η Φ Ψ Γ Ω : V.obj}
variable {Δ J₀ K₀ : V.obj}
variable {xx yy PP II JJ RR KK LL ii nn ww kk bb : a₀.ext.obj}
variable {ee oo uu aa : a₀.ext.obj}
variable {rules states : a₀.ext.obj}

variable {π₀ Q₀ s₀ p₁ Y₁ c₁ r₀ : N₀.obj} {Z₁ Z₂ : V.obj}

variable {κ' ℓ' θ' R' Y' Z' F' σ A' : V.obj}

variable {a₁ : localMove V δ W H κ ℓ θ R Y j A} {G₁ W₁ : V.obj}


variable {g₀ g₁ g₂ h₀ h₁ h₂ C C' D₁ D₂ a' b' c' : V.obj}
variable (c₀ : fiberModel V η H σ H' A B X T f I K Z P E F W p ℓ)

include c₀ in
theorem fiberModel.span (l : subtreeQuotient V A B f I K E F L q)
    (inc : V.sub L W) (sub : V.sub A X) (low : NominalSpan V A B f I)
    (d : fiberConstants V X T K p j) : NominalSpan V X T j I := by
  intro y t
  obtain ⟨a,D,g,i,m,rfl⟩ := c₀.pull t
  have h := c₀.highRead l inc sub low d i m
  have dx := sub _ (c₀.lowSubset i.sub)
  have ai : V.mem a T := by
    have z := i.hit
    rw [← c₀.diagonalAgree l inc sub d (c₀.lowSubset i.sub)] at z
    exact c₀.target _ (d.1.2 _ dx).1 _ z
  have x := c₀.highRow i.sub m
  have r : relativeTicket V (fun _ s => ∀ i a, V.atPair (s 0) i a →
      ∀ k b, V.atPair (s 0) k b → i = k → a = b) := by
    repeat' first | apply relativeTicket.eachEdge | apply relativeTicket.imp | apply relativeTicket.eq
  have e := (innerEmbedding.ofFull (c₀.elementary d) c₀.ambient c₀.target).read r
    (V.env g) (fun _ => x)
  refine .inr ⟨_,_,x,i.label,ai,h,fun b v => e.mp ?_ _ _ v _ _ h rfl⟩
  intro i' a' u k b' w eq
  subst k
  exact (map_at m u).symm.trans (map_at m w)


end IU13B2.Dyadic.InternalTree.Loom
