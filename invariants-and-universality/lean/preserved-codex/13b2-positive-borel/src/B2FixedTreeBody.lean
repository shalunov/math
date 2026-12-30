import B2FixedTreeRows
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


theorem relativeTicket.outExists (V : ZFCModel.{0}) (i j : Nat) :
    relativeTicket V (fun _ s => ∃ y, V.atPair (s i) (s j) y) := by
  have p : relativeTicket V (fun _ s => ∃ y, V.atPair (s i) (s j) y ∧ y = y) := by
    apply relativeTicket.output
    apply relativeTicket.eq
  exact p.congr (by intro X s; simp)

theorem relativeTicket.isPair (V : ZFCModel.{0}) (i : Nat) :
    relativeTicket V (fun _ s => ∃ x y, s i = V.ordered x y) := by
  have p : relativeTicket V (fun _ s => ∃ x y, s i = V.ordered x y ∧ y = y) := by
    apply relativeTicket.unpair
    apply relativeTicket.eq
  exact p.congr (by intro X s; simp)

def fixedAttemptBody (V : ZFCModel.{0}) (w z O E J π Q n p g : V.obj) :=
  V.mem n w ∧ V.mem z n ∧ V.Map p n w ∧ V.atPair p z z ∧
  (∀ k i, V.atPair p k i → ∀ l j, V.atPair p l j → V.mem k l → V.atPair O i j) ∧
  (∀ k i, V.atPair p k i → ∃ σ, V.atPair g i σ) ∧
  (∀ i σ, V.atPair g i σ → ∃ k, V.mem k n ∧ V.atPair p k i) ∧
  (∀ i σ, V.atPair g i σ → ∀ j τ, V.atPair g j τ → i = j → σ = τ) ∧
  (∀ v, V.mem v g → ∃ i σ, v = V.ordered i σ) ∧
  (∀ i σ, V.atPair g i σ → ∃ e, V.atPair E i e ∧ fixedAttemptRow V n e σ Q) ∧
  (∀ i σ, V.atPair g i σ → i = z → V.sub σ π) ∧
  ∀ i σ, V.atPair g i σ → ∀ j τ, V.atPair g j τ → V.atPair O i j →
    ∀ k f, V.atPair J k f → k = V.ordered i j → ∀ x y, V.atPair f x y →
      ∀ a u, V.atPair σ a u → a = x → ∀ b v, V.atPair τ b v → b = y → u = v

theorem fixedAttemptBody.ticket (V : ZFCModel.{0}) (w z O E J r Q n p g : Nat) :
    relativeTicket V (fun _ s => fixedAttemptBody V (s w) (s z) (s O) (s E) (s J)
      (s r) (s Q) (s n) (s p) (s g)) := by
  unfold fixedAttemptBody
  repeat first | apply fixedAttemptRow.ticket | apply relativeTicket.eachEdge | apply relativeTicket.outExists |
    apply relativeTicket.isPair | apply relativeTicket.map | apply relativeTicket.sub |
    apply relativeTicket.both | apply relativeTicket.inside | apply relativeTicket.hit |
    apply relativeTicket.output | apply relativeTicket.eq |
    apply relativeTicket.mem | apply relativeTicket.atPair | apply relativeTicket.pair |
    apply relativeTicket.imp


end IU13B2.Dyadic.InternalTree.Loom
