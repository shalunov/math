import B2DecodeComplete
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



def smallTransfer (V : ZFCModel.{0}) (Y ℓ P : V.obj) :=
  stageSquare V Y ℓ P ∧
  ∀ T, V.mem T Y → V.isTrans T → ∀ p, V.mem p Y →
    V.Map p ℓ T → V.Onto p ℓ T → V.mem T P ∧ V.mem p P

theorem stageSquare.small (s' : stageSquare V Y ℓ P)
    (o : V.Ordinal ℓ) (x : V.mem ℓ Y) (y : V.mem ℓ P)
    (l : stageEncoder V Y) (r : stageDecoder V P) :
    smallTransfer V Y ℓ P := by
  refine ⟨s',?_⟩
  intro T ty t p py m u
  obtain ⟨E,e,c⟩ := l _ x _ ty _ py m u
  exact s'.uncode o y r c t e

theorem scaleCodes.ofReturn (h : scaleCodes V Q)
    (c : subtreeCarrier V Q T i k ℓ I K Z P E F W q)
    (b : returnCut V A k ℓ i I K E F W q B f L j)
    (m : V.mem A Q) :
    V.mem L Q ∧ V.mem B Q ∧ V.mem j Q :=
  (h.records _ m _ c.owns.unary.output _ c.owns.unary.input _
    c.owns.unary.owns _ c.owns.binary.owns).recovers b.target b.classes

theorem subtreeCarrier.transfer (c : subtreeCarrier V X Y i k ℓ I K Z P E F W q)
    (b : returnCut V A k ℓ i I K E F W q B f L j)
    (h : scaleCodes V X) (m : V.mem A X) (k₀ : V.mem k A) (o : V.Ordinal ℓ)
    (s' : stageSquare V X k A) (z : V.mem B D) (l : V.mem ℓ D) (a : V.isTrans D)
    (d : stageDecoder V D) : smallTransfer V Y ℓ D := by
  have t := b.readSquare c.arrow c.trans c.target k₀ m s'
  have u : stageSquare V Y ℓ D := fun _ w e => a _ z _ (t _ w e)
  have y := (issuerTargetOrdinal c.arrow c.trans c.target o c.owns.width).1
  exact u.small o y l (h.image c.target c.arrow m).encode d

end IU13B2.Dyadic.InternalTree.Loom
