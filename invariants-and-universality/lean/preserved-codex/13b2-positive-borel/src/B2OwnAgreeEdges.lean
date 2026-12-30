import B2OwnAgreeLow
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


variable {S₀ : returnData V} {U' g₀ g₁ g₂ h₀ h₁ h₂ C C' D₁ D₂ a' b' c' : V.obj}
variable (q₀ : ownedQuotient V Z X j δ H A η k w T L p S₀)


include q₀ in
theorem ownedQuotient.testMem (e : V.atPair S₀.L g₀ a)
    (e' : V.atPair (V.app S₀.f g₀) a x) (d : V.atPair S₀.L g₁ b)
    (e'' : V.atPair (V.app S₀.f g₁) b y) :
    V.mem (fiberValue V p g₀ a) (fiberValue V p g₁ b) ↔ V.mem x y := by
  obtain ⟨s',D,i,m⟩ := q₀.testInput e
  obtain ⟨t,C,k,n⟩ := q₀.testInput d
  obtain ⟨R,l,v,u⟩ := q₀.event i k (q₀.sub _ s') (q₀.sub _ t)
    (fixedMapUp q₀.sub m) (fixedMapUp q₀.sub n)
  have r : relativeTicket V (fun _ s => ∀ i x, V.atPair (s 0) i x →
      ∀ j y, V.atPair (s 1) j y → V.mem i (s 2) → V.mem j (s 3) →
      (V.atPair (s 4) i j ↔ V.mem x y)) := by
    repeat' first | apply relativeTicket.eachEdge | apply relativeTicket.imp |
      apply relativeTicket.iff | apply relativeTicket.atPair | apply relativeTicket.mem
  have rule := q₀.inner.read r
    (push g₀ (push g₁ (push D (push C (V.env R))))) (by
      rintro (_|_|_|_|_)
      · exact s'
      · exact t
      · exact i.dom
      · exact k.dom
      exact l)
  refine v.trans (rule.mp ?_ _ _ e' _ _ e'' i.hit k.hit)
  intro i' x' d₁ j' y' d₂ h b'
  exact (u _ _ h b').trans (by rw [map_at m d₁,map_at n d₂])

end IU13B2.Dyadic.InternalTree.Loom
