import B2FactorLiftConnect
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


variable {g₀ g₁ g₂ C C' P' p' h₀ h₁ N₁ N₂ E₀ F₀ S₀ : V.obj}
variable (c₀ : fiberModel V η H σ H' A B X T f I K Z P E F W p ℓ)


include c₀ in
theorem fiberModel.arrowConstants (l : subtreeQuotient V X T i I K E F W p)
    (a : V.Map i X T) : fiberConstants V X T K p i := by
  obtain ⟨j,d⟩ := c₀.constants
  have eq : j = i := by
    refine V.map_ext d.1 a ?_
    intro x m
    obtain ⟨s',h,g,_,n,t,w,o,rfl⟩ := l.diagonal _ _ (a.2 _ m).2
    have hit := c₀.constantCompare d (c₀.allRows h) n m (fun _ v => map_at n (t _ v))
    exact hit.symm.trans (map_at l.map o)
  exact eq ▸ d

def matchingFactor (V : ZFCModel.{0}) (X T T' i i' β π u B : V.obj) :=
  ∃ j g, Elementary V T T' j ∧ Elementary V (V.app β T') T g ∧
    (∀ z, V.mem z X → V.app j (V.app i z) = V.app i' z) ∧
    (∀ x, V.mem x (V.app β T') → V.app j (V.app g x) = V.app π x) ∧
    ∀ x, V.mem x (V.app β B) → V.mem x (V.app β T') ∧ V.app g x = V.app u x

end IU13B2.Dyadic.InternalTree.Loom
