import B2DecodeFootprint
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



theorem returnCut.width (r : returnCut V A k ℓ i I K E F W q B f L j)
    (u : V.mem k A) (o : V.Ordinal ℓ) (m : V.mem k ℓ) : V.mem ℓ B := by
  have v := (r.arrow.1.2 _ u).1
  rcases V.ord_compare o (r.arrow.map_ordinal r.target u (ord_mem o m)) with b|b
  · exact (V.laws.ext _ _ (fun x => Iff.intro (b x) (r.jump x))) ▸ v
  exact r.target _ v _ b

theorem smallTransfer.lift (h : smallTransfer V T ℓ B) (d : V.sub B Q) :
    smallTransfer V T ℓ Q := by
  refine ⟨fun _ m b => d _ (h.1 _ m b),?_⟩
  intro t a u p m v w
  have g := h.2 _ a u _ m v w
  exact ⟨d _ g.1,d _ g.2⟩

theorem subtreeCarrier.common (c : subtreeCarrier V X Y i k ℓ I K Z P E F W q)
    (b : returnCut V A k ℓ i I K E F W q B f L j)
    (h : scaleCodes V X) (m : V.mem A X) (k₀ : V.mem k A) (o : V.Ordinal ℓ)
    (s' : stageSquare V X k A) (v : scaleCodes V A) : smallTransfer V Y ℓ B :=
  (b.readSquare c.arrow c.trans c.target k₀ m s').small o
    (issuerTargetOrdinal c.arrow c.trans c.target o c.owns.width).1
    (b.width k₀ o c.owns.less) (h.image c.target c.arrow m).encode
    (v.image b.target b.arrow k₀).decode

structure commonCode (V : ZFCModel.{0}) (X Q T U ℓ B L j : V.obj) : Prop where
  inX : V.mem L X ∧ V.mem B X ∧ V.mem j X
  inQ : V.mem L Q ∧ V.mem B Q ∧ V.mem j Q
  shifted : smallTransfer V T ℓ B
  larger : smallTransfer V U ℓ B
  target : V.mem B T ∧ V.mem B U
  toCurrent : smallTransfer V U ℓ Q
  toEarlier : smallTransfer V T ℓ X
  down : smallTransfer V U ℓ T
  up : smallTransfer V T ℓ U

end IU13B2.Dyadic.InternalTree.Loom
