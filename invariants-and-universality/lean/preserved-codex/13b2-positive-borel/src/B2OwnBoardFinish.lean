import B2OwnBoardCore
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

theorem letterBoard.finish
    (t : V.mem (boardPoint V (V.succ (V.succ V.empty)) n x y M₁ J) P)
    (w : V.mem n V.omega) (s : V.sub y n) (u : inkStep V n y y₁) :
    V.mem (boardPoint V V.empty (V.succ n) x y₁ M₁ J) P ∧
    V.atPair E (boardPoint V (V.succ (V.succ V.empty)) n x y M₁ J)
      (boardPoint V V.empty (V.succ n) x y₁ M₁ J) := by
  obtain ⟨_,a,b,c,e,f⟩ := boardPoint.parts h.tr t
  have v := boardPoint.member (h.base.insert.pairs h.tr h.base.omega)
    (h.natural V.laws.infinity.1.1) (h.natural (V.laws.infinity.1.2 _ w)) b
    (u.member s h.tr h.base c a) e f
  exact ⟨v,(h.edges.2 _ _ t v).mpr (.inr (.inr ⟨_,_,_,_,_,_,rfl,rfl,u⟩))⟩

theorem letterBoard.closedIssue (l : closedPlan V P T E (boardStart V) G₁ A f)
    (s : boardCore V P G₁ n x y M₁ J)
    (u : V.mem m P) (c : canIssue V δ V.empty S₁ S₂ d n x y M₁ J m) :
    V.mem (boardPoint V (V.succ V.empty) n x y (recordAdd V M₁ n m) J) A := by
  have p := l.inside _ s.valid
  have b := h.pending p u
  exact (l.turns _).mpr ⟨l.opponent _ _ s.valid (h.here p) b
    ((h.edges.2 _ _ p b).mpr (.inl ⟨_,_,_,_,_,_,rfl,rfl,c⟩)),h.waits⟩

end IU13B2.Dyadic.InternalTree.Loom
