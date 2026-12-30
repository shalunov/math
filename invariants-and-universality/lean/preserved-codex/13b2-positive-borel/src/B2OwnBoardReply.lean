import B2OwnBoardTurns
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


variable (h : letterBoard V δ P S₁ S₂ d Q T E)
include h

theorem letterBoard.decodeReply
    (u : V.atPair E (boardPoint V (V.succ V.empty) n x y M₁ J) b)
    (m₁ : V.Map M₁ (V.succ n) P) :
    ∃ r x₁, b = boardPoint V (V.succ (V.succ V.empty)) n x₁ y M₁ (recordAdd V J n r) ∧
      V.atPair Q (V.app M₁ n) r ∧ inkStep V n x x₁ := by
  rcases h.read u with ⟨_,_,_,_,_,_,e,_,_⟩|⟨_,_,_,_,_,_,r,w,e,p,s,t,i⟩|⟨_,_,_,_,_,_,e,_⟩
  · have y₁ := at_top V V.empty
    rw [(boardPoint.inj e).1] at y₁
    exact (V.laws.empty_spec _ y₁).elim
  · obtain ⟨_,rfl,rfl,rfl,rfl,rfl⟩ := boardPoint.inj e
    exact ⟨_,_,p,(map_at m₁ s).symm ▸ t,i⟩
  have y₁ := at_top V (V.succ V.empty)
  rw [←(boardPoint.inj e).1] at y₁
  exact (IU16410.not_self V _ y₁).elim

theorem letterBoard.decodeIssue
    (u : V.atPair E (boardPoint V V.empty n x y M₁ J) b) :
    ∃ m, b = boardPoint V (V.succ V.empty) n x y (recordAdd V M₁ n m) J ∧
      canIssue V δ V.empty S₁ S₂ d n x y M₁ J m := by
  rcases h.read u with ⟨_,_,_,_,_,m,e,p,i⟩|⟨_,_,_,_,_,_,_,_,e,_⟩|⟨_,_,_,_,_,_,e,_⟩
  · obtain ⟨_,rfl,rfl,rfl,rfl,rfl⟩ := boardPoint.inj e
    exact ⟨m,p,i⟩
  · have y₁ := at_top V V.empty
    rw [←(boardPoint.inj e).1] at y₁
    exact (V.laws.empty_spec _ y₁).elim
  have y₁ := at_top V (V.succ V.empty)
  rw [←(boardPoint.inj e).1] at y₁
  exact (V.laws.empty_spec _ y₁).elim

end IU13B2.Dyadic.InternalTree.Loom
