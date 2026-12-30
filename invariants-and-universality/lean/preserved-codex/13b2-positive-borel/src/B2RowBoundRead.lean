import B2RowBoundPoint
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


variable {D₀ : returnData V}
theorem returnData.edge.readLabel
    (a : D₀.edge X (V.app H η) μ w B i L q)
    (l : V.mem J X) (p₀ : V.atPair J (V.ordered f (V.ordered μ Y)) α) :
    V.atPair (V.app i J) (V.ordered (V.app i f) (V.ordered (V.app i μ) (V.app i Y)))
      (V.app i α) := by
  have e := a.1.arrow
  have t := a.1.trans
  have b := a.1.target
  have v := t _ l _ p₀
  have m := (sharp_ambient_ordered_mem_fields t v).1
  have n := (sharp_ambient_ordered_mem_fields t m).2
  have y := (e.atPair_iff t b l v).mpr p₀
  rwa [e.ordered t b m,e.ordered t b n] at y

theorem returnData.edge.readHigh
    (a : D₀.edge U (V.app a₀.H η) μ w B i K q)
    (r : highRow G a₀ d X f τ W A j i' L β μ Y)
    (l : V.mem L U) :
    ∀ x, x = β ∨ x = j →
    V.atPair (V.app i L) (V.ordered (V.app i f) (V.ordered (V.app i μ) (V.app i Y)))
      (V.app i x) := by
  intro x eq
  apply a.readLabel l
  rcases eq with rfl|rfl
  · exact r.early
  exact r.late

end IU13B2.Dyadic.InternalTree.Loom
