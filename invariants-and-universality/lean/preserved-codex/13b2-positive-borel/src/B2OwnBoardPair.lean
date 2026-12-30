import B2OwnBoardFinish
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

theorem letterBoard.closedStep (l : closedPlan V P T E (boardStart V) G₁ A f)
    (s : boardCore V P G₁ n x y M₁ J)
    (u : V.mem m P) (c : canIssue V δ V.empty S₁ S₂ d n x y M₁ J m) :
    ∃ r x₁, V.mem r P ∧ V.atPair Q m r ∧ inkStep V n x x₁ ∧
      V.app f (boardPoint V (V.succ V.empty) n x y (recordAdd V M₁ n m) J) =
        boardPoint V (V.succ (V.succ V.empty)) n x₁ y (recordAdd V M₁ n m) (recordAdd V J n r) ∧
      ∀ y₁, inkStep V n y y₁ →
        boardCore V P G₁ (V.succ n) x₁ y₁ (recordAdd V M₁ n m) (recordAdd V J n r) := by
  have e := h.closedIssue l s u c
  obtain ⟨r,x₁,b,t,i⟩ := h.decodeReply (l.move _ e) (recordAdd.map s.issues u)
  rw [recordAdd.last s.issues u] at t
  have p := (l.policy.2 _ e).1
  rw [b] at p
  have v := l.inside _ p
  have w := recordAdd.valueIn h.tr (boardPoint.parts h.tr v).2.2.2.2.2
  refine ⟨_,_,w,t,i,b,?_⟩
  intro y₁ d₀
  obtain ⟨a,k⟩ := h.finish v s.time s.second d₀
  exact s.good (l.opponent _ _ p (h.ready v) a k) u w i d₀

end IU13B2.Dyadic.InternalTree.Loom
