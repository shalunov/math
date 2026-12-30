import B2SectionHistoryAt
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


def readRow (V : ZFCModel.{0}) (G k X v c : V.obj) :=
  V.atPair G k (V.ordered X (V.ordered v c))

def readLag (V : ZFCModel.{0}) (E X c Y e : V.obj) :=
  ∀ x y, V.mem x X → V.mem y E → V.atPair c x y → V.mem x Y ∧ V.atPair e x y

def readChain (V : ZFCModel.{0}) (w B Q D R W n G : V.obj) :=
  (∀ k, V.mem k n → ∃ X v c, readRow V G k X v c) ∧
  (∀ k X v c, readRow V G k X v c → V.mem k n ∧ readAt V w B Q D R k X v c) ∧
  (∀ k m X v c Y u e, readRow V G k X v c → readRow V G m Y u e → V.mem k m →
    ∃ E, V.atPair W k E ∧ readLag V E X c Y e)

theorem readRow.definable (V : ZFCModel.{0}) (g k x v c : Nat) :
    V.D (fun s => readRow V (s g) (s k) (s x) (s v) (s c)) := by
  unfold readRow
  refine ZFCModel.D.congr (P := fun s => ∃ a b, a = V.ordered (s v) (s c) ∧
    b = V.ordered (s x) a ∧ V.atPair (s g) (s k) b) (by int16410) ?_
  exact fun _ => ⟨by rintro ⟨_,_,rfl,rfl,h⟩; exact h,fun h => ⟨_,_,rfl,rfl,h⟩⟩

theorem readLag.definable (V : ZFCModel.{0}) (w x c y e : Nat) :
    V.D (fun s => readLag V (s w) (s x) (s c) (s y) (s e)) := by
  unfold readLag
  int16410

theorem readChain.definable (V : ZFCModel.{0}) (w b q d r h n g : Nat) :
    V.D (fun s => readChain V (s w) (s b) (s q) (s d) (s r) (s h) (s n) (s g)) := by
  unfold readChain
  repeat' first | apply readRow.definable | apply readLag.definable | apply readAt.definable |
    apply ZFCModel.D.atom | apply ZFCModel.D.atPair | apply ZFCModel.D.both |
    apply ZFCModel.D.imp | apply ZFCModel.D.some | apply ZFCModel.D.every

end IU13B2.Dyadic.InternalTree.Loom
