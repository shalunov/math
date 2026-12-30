import B2CofinalDiagonal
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
theorem fiberModel.literal (i : fiberIndex V I K f a D)
    (m : V.Map g₀ D X) (s' : V.mem g₀ A) :
    ∃ x, V.atPair (V.app f g₀) a x := by
  have r : relativeTicket V (fun _ s => ∀ x, V.mem x (s 0) →
      ∃ y, V.atPair (s 1) x y) := by
    apply relativeTicket.inside
    apply relativeTicket.outExists
  have z := c₀.base
  exact ((innerEmbedding.ofFull z.arrow z.source z.target).read r
    (push D (V.env g₀)) (by rintro (_|_); exact c₀.lowSubset i.sub; exact s')).mp
      (fun _ v => ⟨_,(m.2 _ v).2⟩) _ i.hit

include c₀ in
theorem fiberModel.literalMem (i : fiberIndex V I K f a D)
    (m : V.Map g₀ D X) (s' : V.mem g₀ A) (e : V.atPair (V.app f g₀) a x)
    (k : fiberIndex V I K f b C) (n : V.Map g₁ C X) (t : V.mem g₁ A)
    (e' : V.atPair (V.app f g₁) b y) :
    V.mem (fiberValue V p g₀ a) (fiberValue V p g₁ b) ↔ V.mem x y := by
  obtain ⟨R,l,v,u⟩ := c₀.event i k m n
  have r : relativeTicket V (fun _ s => ∀ i x, V.atPair (s 0) i x →
      ∀ j y, V.atPair (s 1) j y → V.mem i (s 2) → V.mem j (s 3) →
      (V.atPair (s 4) i j ↔ V.mem x y)) := by
    repeat' first | apply relativeTicket.eachEdge | apply relativeTicket.imp |
      apply relativeTicket.iff | apply relativeTicket.atPair | apply relativeTicket.mem
  have z := c₀.base
  have rule := (innerEmbedding.ofFull z.arrow z.source z.target).read r
    (push g₀ (push g₁ (push D (push C (V.env R))))) (by
      rintro (_|_|_|_|_)
      · exact s'
      · exact t
      · exact c₀.lowSubset i.sub
      · exact c₀.lowSubset k.sub
      exact l)
  refine v.trans (rule.mp ?_ _ _ e _ _ e' i.hit k.hit)
  intro i' x' d₁ j' y' d₂ h b'
  exact (u _ _ h b').trans (by rw [map_at m d₁,map_at n d₂])


end IU13B2.Dyadic.InternalTree.Loom
