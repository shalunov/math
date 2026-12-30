import B2OwnShiftPlacement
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


/-- A term is represented by the graph of a function of its increasing
tuple. Values away from genuine arguments have no significance. -/
def wordOperation (V : ZFCModel.{0}) (J W n f : V.obj) :=
  ∀ t, risingTuple V n J t → V.mem (V.app f t) W ∧ V.atPair f t (V.app f t) ∧
    ∀ x, V.atPair f t x → V.app f t = x

structure wordSystem (V : ZFCModel.{0}) (κ J W U N Z F : V.obj) : Prop where
  widths : V.Map N U V.omega
  supports : ∃ D, V.Map Z U D
  symbols : ∃ E, V.Map F U E
  valid : ∀ x, V.mem x U → risingTuple V (V.app N x) κ (V.app Z x)
  total : ∀ x, V.mem x U → wordOperation V J W (V.app N x) (V.app F x)

def wordRead (V : ZFCModel.{0}) (Z F H x y : V.obj) :=
  ∃ z f t, V.atPair Z x z ∧ V.atPair F x f ∧ shortComposite V z H t ∧ V.atPair f t y

theorem wordSystem.decode (r : wordSystem V κ J W U N Z F) (u : V.mem x U)
    (c : shortComposite V (V.app Z x) H T) (l : risingTuple V (V.app N x) J T) :
    wordRead V Z F H x y ↔ V.app (V.app F x) T = y := by
  obtain ⟨_,p⟩ := r.supports
  obtain ⟨_,q⟩ := r.symbols
  have a := r.total _ u _ l
  constructor
  · rintro ⟨z,f,t,b,d,w,g⟩
    rw [← map_at p b] at w
    rw [← map_at q d,w.unique c] at g
    exact a.2.2 _ g
  rintro rfl
  exact ⟨_,_,_,(p.2 _ u).2,(q.2 _ u).2,c,a.2.1⟩

theorem wordSystem.read (r : wordSystem V κ J W U N Z F) (u : V.mem x U)
    (p : blockPlacement V X J H) (l : risingTuple V (V.app N x) X (V.app Z x)) :
    ∃ y, V.mem y W ∧ wordRead V Z F H x y ∧ ∀ b, wordRead V Z F H x b → y = b := by
  obtain ⟨t,m,c,_⟩ := p.pull l
  exact ⟨_,(r.total _ u _ m).1,(r.decode u c m).mpr rfl,fun _ => (r.decode u c m).mp⟩

end IU13B2.Dyadic.InternalTree.Loom
