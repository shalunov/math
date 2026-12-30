import B2IssuerBookExact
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


variable {C J₁ O₁ U₁ F₁ ω₁ ζ : V.obj}

def issuerRow (V : ZFCModel.{0}) (t ω₁ W L J k m : V.obj) :=
  ∃ n X Y Z j C B N μ ℓ J₁ K η E,
    n = V.succ m ∧ V.atPair L k X ∧ V.atPair L m Y ∧ V.atPair L n Z ∧
    StageArrow V J k n j ∧ t = issuerOctet V C B N μ ℓ J₁ K η ∧
    issuerTest V ω₁ W X Y Z j k m C B N μ ℓ J₁ K η E

theorem issuerOctet.definable (t c b n a l i q u : Nat) :
    V.D (fun s => s t = issuerOctet V (s c) (s b) (s n) (s a) (s l) (s i) (s q) (s u)) := by
  have h : (fun s : Nat → V.obj => s t = issuerOctet V (s c) (s b) (s n) (s a) (s l) (s i) (s q) (s u)) =
      (fun s => ∃ x y z w j k, x = V.ordered (s c) (s b) ∧ y = V.ordered (s n) (s a) ∧
        z = V.ordered (s l) (s i) ∧ w = V.ordered (s q) (s u) ∧ j = V.ordered x y ∧
        k = V.ordered z w ∧ s t = V.ordered j k) := by
    funext s
    apply propext
    constructor
    · exact fun g => ⟨_,_,_,_,_,_,rfl,rfl,rfl,rfl,rfl,rfl,g⟩
    rintro ⟨_,_,_,_,_,_,rfl,rfl,rfl,rfl,rfl,rfl,g⟩
    exact g
  rw [h]
  sets16410

theorem issuerRow.definable (t w d l j k m : Nat) :
    V.D (fun s => issuerRow V (s t) (s w) (s d) (s l) (s j) (s k) (s m)) := by
  unfold issuerRow
  repeat' apply ZFCModel.D.some
  repeat' first | apply issuerTest.definable | apply issuerOctet.definable |
    apply ZFCModel.D.both | unfold StageArrow | sets16410

end IU13B2.Dyadic.InternalTree.Loom
