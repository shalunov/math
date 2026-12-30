import B2PatternSection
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


def completePairs (V : ZFCModel.{0}) (Z R : V.obj) :=
  ∀ x, V.mem x Z → ∀ y, V.mem y Z → V.sub x y →
    ∃ p, V.mem p R ∧ V.mem x p ∧ V.mem y p ∧ ∀ z, V.mem z p → z = x ∨ z = y

theorem nodeEdges.shiftPair (r : nodeEdges V Z R)
    (t₁ : V.isTrans X) (t₂ : V.isTrans Y) (e : IU13B1.Large.Elementary V X Y j)
    (z₁ : V.mem Z X) (r₁ : V.mem R X)
    (a : V.mem x (V.app j Z)) (b : V.mem y (V.app j Z)) (s' : V.sub x y) :
    V.mem (V.pair x y) (V.app j R) := by
  have u : relativeTicket V (fun _ s => completePairs V (s 0) (s 1)) := by
    unfold completePairs
    repeat' first | apply relativeTicket.inside |
      apply relativeTicket.imp | apply relativeTicket.hit |
      apply relativeTicket.both | apply relativeTicket.either | apply relativeTicket.mem | apply relativeTicket.eq
  have v : completePairs V Z R := by
    intro i z k w d
    exact ⟨_,(r _).mpr ⟨i,k,z,w,rfl,d⟩,(V.laws.pair_spec _ _ _).mpr (.inl rfl),
      (V.laws.pair_spec _ _ _).mpr (.inr rfl),fun _ => (V.laws.pair_spec _ _ _).mp⟩
  have l := ((innerEmbedding.ofFull e t₁ t₂).read u (push Z (V.env R))
    (by rintro (_|n); exact z₁; exact r₁)).mp v
  obtain ⟨p,w,d,h,q⟩ := l _ a _ b s'
  have u₀ : p = V.pair x y := by
    apply V.laws.ext
    intro z
    rw [V.laws.pair_spec]
    exact ⟨q z,by rintro (rfl|rfl); exact d; exact h⟩
  exact u₀ ▸ w

end IU13B2.Dyadic.InternalTree.Loom
