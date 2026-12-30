import B2OwnShiftSelect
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


structure jointDomain (V : ZFCModel.{0}) (κ N Z x y X n z : V.obj) : Prop where
  finite : wordSupport V κ X
  left : risingTuple V (V.app N x) X (V.app Z x)
  right : risingTuple V (V.app N y) X (V.app Z y)
  least : ∀ Y, wordCovered V Z x Y → wordCovered V Z y Y → V.sub X Y
  width : V.mem n V.omega
  row : risingTuple V n X z
  onto : V.Onto z n X

theorem wordSystem.joint (r : wordSystem V κ J W U N Z F) (o : V.Ordinal κ)
    (u : V.mem x U) (v : V.mem y U) : ∃ X n z, jointDomain V κ N Z x y X n z := by
  obtain ⟨_,a,b,c⟩ := r.support u
  obtain ⟨_,d,e,g⟩ := r.support v
  obtain ⟨X,l,i,j,q⟩ := a.merge d
  obtain ⟨n,z,w,s,m⟩ := l.address o
  exact ⟨X,n,z,l,(r.cover u).mp (b.larger i),(r.cover v).mp (e.larger j),
    fun _ f h x k => (q _ k).elim (c _ f x) (g _ h x),w,s,m⟩

def wordIndexed (V : ZFCModel.{0}) (κ W A : V.obj) :=
  ∀ m n p f, V.mem m V.omega → V.mem n V.omega → risingTuple V m n p → V.mem f A →
    wordOperation V κ W m f →
    ∃ g, V.mem g A ∧ wordOperation V κ W n g ∧
      ∀ t q, risingTuple V n κ t → risingTuple V m κ q → shortRealizes V m p t q →
        V.app g t = V.app f q

structure wordBook (V : ZFCModel.{0}) (κ J W U N Z F A : V.obj) : Prop
    extends wordSystem V κ J W U N Z F where
  ord : V.Ordinal κ
  sub : V.sub J κ
  index : wordIndexed V κ W A
  entry : ∀ x, V.mem x U → V.mem (V.app F x) A ∧ wordOperation V κ W (V.app N x) (V.app F x)
  code : ∀ n z f, V.mem n V.omega → risingTuple V n κ z → V.mem f A → wordOperation V κ W n f →
    ∃ x, V.mem x U ∧ V.app N x = n ∧ V.app Z x = z ∧ V.app F x = f

end IU13B2.Dyadic.InternalTree.Loom
