import B2OwnHeightTwin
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


def heightKey (V : ZFCModel.{0}) (U N Z F π e i a b : V.obj) :=
  ∃ x n z f k p y, V.mem x U ∧ V.atPair π x a ∧ V.atPair N x n ∧ V.atPair Z x z ∧
    V.atPair F x f ∧ V.atPair e f k ∧ frontPiece V z i p ∧ y = V.ordered n p ∧ b = V.ordered k y

theorem heightKey.relation (V : ZFCModel.{0}) (U N Z F π e i X Y : V.obj) :
    ∃ R, V.Rel X Y R (heightKey V U N Z F π e i) :=
  V.relate X Y (push U (push N (push Z (push F (push π (push e (V.env i)))))))
    (fun s => heightKey V (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 0) (s 1))
    (by unfold heightKey frontPiece; sets16410)

theorem heightKey.unpack (r : wordStretch V κ J W U N Z F A T π)
    (m : V.Map e A β) (u : heightKey V U N Z F π e i a b) :
    ∃ x p, V.mem x U ∧ V.app π x = a ∧ frontPiece V (V.app Z x) i p ∧
      b = V.ordered (V.app e (V.app F x)) (V.ordered (V.app N x) p) := by
  obtain ⟨x,n,z,f,k,p,y,l,t,j,s,w,q,c,rfl,rfl⟩ := u
  obtain ⟨_,h⟩ := r.supports
  obtain ⟨_,g⟩ := r.symbols
  refine ⟨x,p,l,map_at r.map t,?_,?_⟩
  · rwa [map_at h s]
  rw [map_at g w,map_at m q,map_at r.widths j]

end IU13B2.Dyadic.InternalTree.Loom
