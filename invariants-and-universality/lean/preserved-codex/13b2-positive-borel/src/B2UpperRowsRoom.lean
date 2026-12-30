import B2UpperRowsLift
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


structure ampleCarrier (V : ZFCModel.{0}) (δ W X : V.obj) : Prop where
  large : Inaccessible V δ
  base : levels V δ W
  contains : V.sub (V.app W δ) X
  stocks : ∀ K, V.mem K (V.app W δ) → carrierRows V X K
  sets : ∀ P, V.mem P (V.app W δ) → ∀ B, V.AtMost B P → V.sub B X → V.mem B X

theorem scaleLadder.ample (h : scaleLadder V p ρ κ f)
    (v : levels V κ H) (d : Inaccessible V δ)
    (e : levels V δ W) (b : V.mem δ ρ) (j : V.mem δ κ) :
    ampleCarrier V δ W (V.app H κ) := by
  refine ⟨d,e,h.contains v e j,fun _ k => h.stock v d e b j k,?_⟩
  intro P t B m s
  obtain ⟨α,a,u⟩ := rank_member_small d e t
  exact h.smallSet v (h.length.1.1.1 _ b _ a) (ZFCModel.trans m u) s

theorem ampleCarrier.owner (h : ampleCarrier V δ W X)
    (t : lowCopy V A B f k ℓ I K Z P E F L q) (l : V.mem ℓ δ) :
    subtreeOwner V X k ℓ I K Z P E F := by
  have a := t.owner h.large h.base l
  exact ⟨h.contains _ a.crit,h.contains _ a.width,a.less,a.labels,a.tuples,a.src,a.dst,
    a.unary.raiseRank h.base h.contains,a.binary.raiseRank h.base h.contains⟩

end IU13B2.Dyadic.InternalTree.Loom
