import B2FixedTreeGenChild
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

theorem relativeTicket.double (V : ZFCModel.{0}) (i j k : Nat) :
    relativeTicket V (fun _ s => s i = V.pair (s j) (s k)) := by
  have p : relativeTicket V (fun _ s => V.mem (s j) (s i) ∧ V.mem (s k) (s i) ∧
      ∀ y, V.mem y (s i) → y = s j ∨ y = s k) := by
    repeat' first | apply relativeTicket.mem | apply relativeTicket.both |
      apply relativeTicket.inside | apply relativeTicket.either | apply relativeTicket.eq
  apply p.congr
  intro _ s
  constructor
  · rintro ⟨a,b,c⟩
    apply V.laws.ext
    intro z
    rw [V.laws.pair_spec]
    exact ⟨c _,by rintro (rfl|rfl); exact a; exact b⟩
  intro e
  rw [e]
  exact ⟨(V.laws.pair_spec _ _ _).mpr (.inl rfl),(V.laws.pair_spec _ _ _).mpr (.inr rfl),
    fun _ => (V.laws.pair_spec _ _ _).mp⟩

def fixedBundle (V : ZFCModel.{0}) (K f g r s t y : V.obj) :=
  ∃ i, V.mem i K ∧ fixedProjection V r t i ∧ ∃ u, V.atPair f i u ∧
    ∃ k, V.mem k K ∧ fixedProjection V s t k ∧ ∃ v, V.atPair g k v ∧ y = V.pair u v

def fixedPack (V : ZFCModel.{0}) (X K f g r s p : V.obj) :=
  ∀ t y, V.atPair p t y → ∀ z, V.mem z X →
    fixedBundle V K f g r s t z → fixedBundle V K f g r s t y

def fixedPairs (V : ZFCModel.{0}) (X : V.obj) :=
  ∀ K, V.mem K X → ∀ f, V.mem f X → ∀ g, V.mem g X →
  ∀ r, V.mem r X → ∀ s, V.mem s X →
  ∃ B, V.mem B X ∧ ∃ p, V.mem p X ∧ V.Map p K B ∧ fixedPack V X K f g r s p

end IU13B2.Dyadic.InternalTree.Loom
