import B2RowBoundOrdinal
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


theorem subtreeCarrier.keepsHigh
    (c : subtreeCarrier V X T i κ ℓ I K Z P E F W q)
    (b : seedBridge V A B f I K Z P E F)
    (o : Inaccessible V η) (v : levels V η H) (a : A = V.app H η)
    (u : ampleCarrier V δ L X) (l : V.mem ℓ δ) (z : V.mem δ X) :
    V.app i δ = δ ∧ ∀ x, V.mem x δ → V.mem (V.app i x) δ := by
  have k := tuplesLow u.base u.large (u.large.1.1.1 _ l _ c.owns.less)
    (fun _ h => (c.owns.tuples _).mp h)
  have s : V.mem I (V.app L δ) := by
    apply tuplesLow u.base u.large l
    intro x w
    obtain ⟨n,e,m⟩ := ((c.owns.labels _).mp w).1
    exact ⟨_,e,m.map⟩
  have t : rowQuotient V η H A B X T f I K Z P E F W q ℓ :=
    ⟨o,v,a,u.stocks _ k,c.owns.labels,fun _ x => by
      obtain ⟨n,w,g⟩ := (c.owns.tuples _).mp x
      exact ⟨_,_,w,g⟩,b,c.classes.classes,c.target,c.classes.map,
      c.classes.onto,c.classes.read⟩
  exact ⟨t.fixesInaccessible c u.large u.base s k z,
    fun _ x => t.belowInaccessible c u.large u.base s k z x⟩

end IU13B2.Dyadic.InternalTree.Loom
