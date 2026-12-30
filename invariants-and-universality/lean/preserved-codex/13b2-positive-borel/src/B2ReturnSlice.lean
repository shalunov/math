import B2ReturnQuotient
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


variable {a₂ : localMove V δ W H κ ℓ θ R Y j Q}

theorem fixedSlice.returnContract (p : fixedSlice a₁ a₂) (k : V.mem κ Q) :
    earlierContract V Q κ ℓ a₁.T a₁.f a₂.T a₂.f := by
  have z := a₂.jumps k
  have t := a₂.step.1
  refine ⟨by rw [p.target]; exact (a₁.step.1.2 _ p.inside).2,a₂.after,t,?_,?_,
    _,(t.2 _ k).2,a₁.after _ (p.target.symm ▸ (a₁.step.1.2 _ p.inside).1) _
      (t.2 _ k).1,z.2.1⟩
  · intro x y v
    have r := (pair_domain t v).1
    rw [← map_at t v,p.acts _ r]
    exact (a₁.step.1.2 _ (a₁.before _ p.inside _ r)).2
  intro x v
  have b := (t.2 _ (a₂.before _ k _ v)).2
  rwa [z.1 _ v] at b

/-- The second arrow uses the very same unary and binary tables,
    and the collapse on every predecessor representative is the
    restriction of the collapse computed by the issuing model. -/
def returnSlice (V : ZFCModel.{0}) (X Q k ℓ T i I K E F W q : V.obj) :=
  ∀ A, V.mem A Q → V.isTrans A → V.mem k A → V.mem K A → returnClosed V X A K →
    ∃ B, V.mem B X ∧ ∃ f, V.mem f X ∧ ∃ L, V.mem L X ∧ ∃ g, V.mem g X ∧
      earlierContract V A k ℓ T i B f ∧
      subtreeQuotient V A B f I K E F L g ∧ subtreeRead V A B f I ∧
      V.sub L W ∧ ∀ z y, V.atPair g z y → V.atPair q z y

theorem returnSlice.ticket (V : ZFCModel.{0}) (a k l t i b c e f w q : Nat) :
    relativeTicket V (fun X s =>
      returnSlice V X (s a) (s k) (s l) (s t) (s i) (s b) (s c) (s e) (s f) (s w) (s q)) := by
  unfold returnSlice Sets.isTrans
  repeat' first | apply earlierContract.ticket | apply subtreeQuotient.formula |
    apply subtreeRead.formula | apply returnClosed.ticket | apply relativeTicket.inside |
    apply relativeTicket.both | apply relativeTicket.imp | apply relativeTicket.mem |
    apply relativeTicket.eachEdge | apply relativeTicket.atPair |
    apply relativeTicket.some

end IU13B2.Dyadic.InternalTree.Loom
