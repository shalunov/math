import B2OwnRoomImage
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

def policyIssue (V : ZFCModel.{0}) (f n x y M₁ J m : V.obj) :=
  V.app f (boardPoint V V.empty n x y M₁ J) =
    boardPoint V (V.succ V.empty) n x y (recordAdd V M₁ n m) J

theorem letterBoard.propose (h : letterBoard V δ P S₁ S₂ d Q T E)
    (l : openPlan V P T E z G₁ K F A f) (s : boardCore V P G₁ n x y M₁ J) :
    ∃ m, V.mem m P ∧ policyIssue V f n x y M₁ J m ∧
      canIssue V δ V.empty S₁ S₂ d n x y M₁ J m := by
  have v := (l.turns _).mpr ⟨s.valid,h.here (l.inside _ s.valid)⟩
  obtain ⟨m,e,c⟩ := h.decodeIssue (l.lower _ v).1
  have g := l.inside _ (l.policy.2 _ v).1
  rw [e] at g
  obtain ⟨_,_,_,_,a,_⟩ := boardPoint.parts h.tr g
  have u : V.atPair (recordAdd V M₁ n m) n m := (V.adjoin_iff _ _ _).mpr (.inr rfl)
  exact ⟨m,(sharp_ambient_ordered_mem_fields h.tr (h.tr _ a _ u)).2,e,c⟩

theorem letterBoard.advance (h : letterBoard V δ P S₁ S₂ d Q T E)
    (l : openPlan V P T E z G₁ K F A f) (s : boardCore V P G₁ n x y M₁ J)
    (a : policyIssue V f n x y M₁ J m) (p : V.mem m P) (v : V.mem r P)
    (q : V.atPair Q m r) (u : inkStep V n x x₁) :
    ∃ y₁, inkStep V n y y₁ ∧
      boardCore V P G₁ (V.succ n) x₁ y₁ (recordAdd V M₁ n m) (recordAdd V J n r) ∧
      policyRound V P T E f (boardPoint V V.empty n x y M₁ J)
        (boardPoint V V.empty (V.succ n) x₁ y₁ (recordAdd V M₁ n m) (recordAdd V J n r)) ∧
      V.mem (V.app F (boardPoint V V.empty (V.succ n) x₁ y₁ (recordAdd V M₁ n m) (recordAdd V J n r)))
        (V.app F (boardPoint V V.empty n x y M₁ J)) := by
  have w := l.inside _ s.valid
  have pd := h.pending w p
  obtain ⟨_,t,b,c,e,j⟩ := boardPoint.parts h.tr pd
  have two := h.natural (V.laws.infinity.1.2 _ (V.laws.infinity.1.2 _ V.laws.infinity.1.1))
  have b₁ := boardPoint.member (h.base.insert.pairs h.tr h.base.omega) two t
    (u.member s.first h.tr h.base b t) c e (recordAdd.member h.tr h.base.insert h.base.omega j t v)
  have answer := (h.edges.2 _ _ pd b₁).mpr (.inr (.inl ⟨_,_,_,_,_,m,_,_,rfl,rfl,
    (V.adjoin_iff _ _ _).mpr (.inr rfl),q,u⟩))
  unfold policyIssue at a
  have wait := h.waits (n:=n) (x:=x) (y:=y) (M₁:=recordAdd V M₁ n m) (J:=J)
  rw [←a] at answer wait
  obtain ⟨r₁,g,i⟩ := l.round s.valid (h.here w) wait b₁ (h.ready b₁) answer
  have st := (l.opponent _ _ (l.policy.2 _ ((l.turns _).mpr ⟨s.valid,h.here w⟩)).1 wait b₁ answer).1
  obtain ⟨y₁,d₁,d₂⟩ := h.decodeReturn (l.lower _ ((l.turns _).mpr ⟨st,h.ready b₁⟩)).1
  rw [d₁] at r₁ g i
  exact ⟨_,d₂,⟨g,V.laws.infinity.1.2 _ s.time,u.2,d₂.2,recordAdd.map s.issues p,
    recordAdd.map s.answers v⟩,r₁,i⟩

end IU13B2.Dyadic.InternalTree.Loom
