import B2SectionDropTransfer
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


variable {s₁ : returnData V} {C g₁ : V.obj}
variable (sr : sameLower s₁ X B b Y N e C μ ℓ η A' T' p i' g₁)
include sr in
theorem sameLower.lowerTarget :
    V.mem s₁.B T' ∧ V.app g₁ s₁.B = V.app e s₁.B := by
  have m := sr.data.cut
  rw [← sr.image]
  exact ⟨(sr.span.forward.map.2 _ m).1,(sr.span.arrows _ m).trans (sr.data.image.trans (congrArg (V.app e) sr.image.symm))⟩

include sr in
theorem sameLower.pullRank (y : V.isTrans Y)
    (s₀' : V.mem Z₀ Y) (z : V.mem Z T') (zi : V.sub Z₀ s₁.B)
    (h : V.app g₁ Z = V.app e Z₀) : Z = Z₀ := by
  have a := sr.data.selected.image
  have h₁ := innerEmbedding.ofFull a y sr.data.selected.target
  have b := sr.data.target
  have s : V.sub (V.app e Z₀) (V.app e s₁.B) :=
    (h₁.read (relativeTicket.sub V 0 1) (push Z₀ (V.env s₁.B))
      (by rintro (_|n); exact s₀'; exact b)).mp zi
  have h₂ := sr.span.returnMap
  obtain ⟨v,u⟩ := sr.lowerTarget
  apply V.laws.ext
  intro x
  constructor
  · intro m
    have t := h₂.tx _ z _ m
    have n := (h₂.member t z).mpr m
    rw [h] at n
    have i := (h₂.member t v).mp (by rw [u]; exact s _ n)
    rw [(sr.after _ i).2] at n
    exact (a.mem_iff (y _ b _ i) s₀').mp n
  intro m
  obtain ⟨r,q⟩ := sr.after _ (zi _ m)
  apply (h₂.member r z).mp
  rw [h,q]
  exact (a.mem_iff (y _ s₀' _ m) s₀').mpr m

end IU13B2.Dyadic.InternalTree.Loom
