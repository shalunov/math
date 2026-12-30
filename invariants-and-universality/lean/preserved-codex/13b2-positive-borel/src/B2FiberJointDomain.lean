import B2FiberProjection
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


variable {g₀ g₁ g₂ h₀ h₁ h₂ C C' D₁ D₂ a' b' c' : V.obj}
variable (c₀ : fiberModel V η H σ H' A B X T f I K Z P E F W p ℓ)

include c₀ in
theorem fiberModel.preimages (t : V.mem x I)
    (i : fiberIndex V I K f a D) (j₀ : fiberIndex V I K f b C)
    (r₀ : fiberChange V f x a K K r) (s₁ : fiberChange V f x b K K u) :
    ∃ L, fiberIndex V I K f x L ∧
      (∀ y, V.mem y L → V.mem (V.app r y) D) ∧ ∀ y, V.mem y L → V.mem (V.app u y) C := by
  obtain ⟨L,l⟩ := V.cut K (push r (push D (push u (V.env C)))) (fun s =>
    (∃ a, V.atPair (s 1) (s 0) a ∧ V.mem a (s 2)) ∧
    (∃ b, V.atPair (s 3) (s 0) b ∧ V.mem b (s 4))) (by int16410)
  change ∀ y, V.mem y L ↔ V.mem y K ∧ (∃ a, V.atPair r y a ∧ V.mem a D) ∧
    (∃ b, V.atPair u y b ∧ V.mem b C) at l
  have sub : V.sub L K := fun _ h => ((l _).mp h).1
  have rule : relativeTicket V (fun _ s => ∀ y, V.mem y (s 0) →
      ((∃ a, V.atPair (s 1) y a ∧ V.mem a (s 2)) ∧
       (∃ b, V.atPair (s 3) y b ∧ V.mem b (s 4))) → V.mem y (s 5)) := by
    repeat' first | apply relativeTicket.inside | apply relativeTicket.imp |
      apply relativeTicket.both | apply relativeTicket.output | apply relativeTicket.mem
  have k := c₀.allRows t
  have o := c₀.base
  have e := (innerEmbedding.ofFull o.arrow o.source o.target).read rule
    (push K (push r (push D (push u (push C (V.env L)))))) (by
      rintro (_|_|_|_|_|l')
      · exact o.small
      · exact c₀.lowMap k k r₀.1
      · exact c₀.lowSubset i.sub
      · exact c₀.lowMap k k s₁.1
      · exact c₀.lowSubset j₀.sub
      exact c₀.lowSubset sub)
  refine ⟨L,⟨t,sub,e.mp (fun y h z => (l _).mpr ⟨h,z⟩) _ k.hit
    ⟨⟨_,r₀.2,i.hit⟩,⟨_,s₁.2,j₀.hit⟩⟩⟩,?_,?_⟩
  · intro y b
    obtain ⟨_,v,w⟩ := ((l _).mp b).2.1
    rwa [map_at r₀.1 v]
  intro y b
  obtain ⟨_,v,w⟩ := ((l _).mp b).2.2
  rwa [map_at s₁.1 v]


end IU13B2.Dyadic.InternalTree.Loom
