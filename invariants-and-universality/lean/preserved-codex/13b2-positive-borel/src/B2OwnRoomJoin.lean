import B2OwnRoomOffer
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


variable {D₀ D₁ S₁ S₂ : V.obj}
variable {M₁ M₂ J₁ J₂ T₁ T₂ k₁ k₂ x₁ y₁ z₁ z₂ X₁ X₂ o₀ o₁ o₂ : V.obj}

def pointJoin (V : ZFCModel.{0}) (δ o₀ o₁ o₂ S₁ S₂ d Q a n x y M₁ J b k x₁ y₁ M₂ J₂ : V.obj) :=
  (a = o₀ ∧ b = o₁ ∧ k = n ∧ x₁ = x ∧ y₁ = y ∧ J₂ = J ∧
    ∃ m, V.atPair M₂ n m ∧ M₂ = recordAdd V M₁ n m ∧ canIssue V δ o₀ S₁ S₂ d n x y M₁ J m) ∨
  (a = o₁ ∧ b = o₂ ∧ k = n ∧ y₁ = y ∧ M₂ = M₁ ∧ inkStep V n x x₁ ∧
    ∃ m, V.atPair M₁ n m ∧ ∃ r, V.atPair Q m r ∧ J₂ = recordAdd V J n r) ∨
  (a = o₂ ∧ b = o₀ ∧ k = V.succ n ∧ x₁ = x ∧ M₂ = M₁ ∧ J₂ = J ∧ inkStep V n y y₁)

theorem relativeTicket.join (V : ZFCModel.{0}) (δ o₀ o₁ o₂ S₁ S₂ d Q a n x y M₁ J b k x₁ y₁ M₂ J₂ : Nat) :
    relativeTicket V (fun _ s => pointJoin V (s δ) (s o₀) (s o₁) (s o₂) (s S₁) (s S₂) (s d) (s Q)
      (s a) (s n) (s x) (s y) (s M₁) (s J) (s b) (s k) (s x₁) (s y₁) (s M₂) (s J₂)) := by
  unfold pointJoin
  repeat' first | apply relativeTicket.eq | apply relativeTicket.succ | apply relativeTicket.ink |
    apply relativeTicket.offer | apply relativeTicket.addRecord | apply relativeTicket.both |
    apply relativeTicket.either | apply relativeTicket.output

theorem boardAction.join :
    boardAction V δ o₀ o₁ o₂ S₁ S₂ d Q u v ↔
    ∃ a n x y M₁ J, u = boardPoint V a n x y M₁ J ∧
      ∃ b k x₁ y₁ M₂ J₂, v = boardPoint V b k x₁ y₁ M₂ J₂ ∧
      pointJoin V δ o₀ o₁ o₂ S₁ S₂ d Q a n x y M₁ J b k x₁ y₁ M₂ J₂ := by
  constructor
  · rintro (⟨_,_,_,_,_,_,rfl,rfl,c⟩|⟨_,_,_,_,_,_,_,_,rfl,rfl,p,q,i⟩|⟨_,_,_,_,_,_,rfl,rfl,i⟩)
    · exact ⟨_,_,_,_,_,_,rfl,_,_,_,_,_,_,rfl,.inl ⟨rfl,rfl,rfl,rfl,rfl,rfl,_,
        (V.adjoin_iff _ _ _).mpr (.inr rfl),rfl,c⟩⟩
    · exact ⟨_,_,_,_,_,_,rfl,_,_,_,_,_,_,rfl,.inr (.inl ⟨rfl,rfl,rfl,rfl,rfl,i,_,p,_,q,rfl⟩)⟩
    exact ⟨_,_,_,_,_,_,rfl,_,_,_,_,_,_,rfl,.inr (.inr ⟨rfl,rfl,rfl,rfl,rfl,rfl,i⟩)⟩
  rintro ⟨_,_,_,_,_,_,rfl,_,_,_,_,_,_,rfl,h⟩
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,_,_,rfl,c⟩|
    ⟨rfl,rfl,rfl,rfl,rfl,i,_,p,_,q,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl,i⟩
  · exact .inl ⟨_,_,_,_,_,_,rfl,rfl,c⟩
  · exact .inr (.inl ⟨_,_,_,_,_,_,_,_,rfl,rfl,p,q,i⟩)
  exact .inr (.inr ⟨_,_,_,_,_,_,rfl,rfl,i⟩)

end IU13B2.Dyadic.InternalTree.Loom
