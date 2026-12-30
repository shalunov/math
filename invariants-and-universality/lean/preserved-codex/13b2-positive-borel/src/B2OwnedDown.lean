import B2OwnedSequence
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


variable {S₀ : returnData V}

theorem ownedBridge.founded
    (a : ownedBridge V X A k w S₀)
    (p : upperPath V D X j δ W) (c : chartLists V X)
    (l : V.mem w X) (ed : V.mem η δ) (x : widthGuard V X V.omega η)
    (u : V.mem A X) (v : stageLevel V X η A)
    (r : subtreeRoster V X S₀.I S₀.K S₀.E L) (d : subtreeDown V S₀.F L R) :
    ¬ ∃ b, Branch V L R b := by
  rintro ⟨b,m,h⟩
  obtain ⟨g,o,y⟩ := a.sequence p c l ed x u v r m
  obtain ⟨R',d'⟩ := subtreeDown.build V S₀.F S₀.L
  apply a.short.noBranch d' (b:=g)
  refine ⟨o,?_⟩
  intro i t
  have n := V.laws.infinity.1.2 _ t
  exact (d'.2 _ _ (o.2 _ t).1 (o.2 _ n).1).mpr ((y _ _ n t S₀.F false).mp
    ((d.2 _ _ (m.2 _ t).1 (m.2 _ n).1).mp (h i t)))

end IU13B2.Dyadic.InternalTree.Loom
