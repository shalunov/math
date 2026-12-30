import B2CofinalConstant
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
theorem fiberModel.diagonalAgree (l : subtreeQuotient V A B f I K E F L q)
    (inc : V.sub L W) (sub : V.sub A X) (d : fiberConstants V X T K p j)
    (m : V.mem x A) : V.app j x = V.app f x := by
  obtain ⟨s',h,g,_,n,t,w,o,rfl⟩ := l.diagonal _ _ (c₀.base.arrow.1.2 _ m).2
  have hit := c₀.constantCompare d (c₀.allRows h)
    (show V.Map g K X from ⟨n.1,fun _ z => ⟨sub _ (n.2 _ z).1,(n.2 _ z).2⟩⟩)
    (sub _ m) (fun _ v => map_at n (t _ v))
  exact hit.symm.trans ((c₀.agree l inc sub d (pair_domain l.map o).1).trans (map_at l.map o))

include c₀ in
theorem fiberModel.grows (l : subtreeQuotient V A B f I K E F L q)
    (inc : V.sub L W) (sub : V.sub A X) (d : fiberConstants V X T K p j) :
    V.sub B T := by
  intro y z
  obtain ⟨x,i,rfl⟩ := l.onto _ z
  rw [← c₀.agree l inc sub d i]
  exact (c₀.map.2 _ (inc _ i)).1


end IU13B2.Dyadic.InternalTree.Loom
