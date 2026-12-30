import B2OwnBoardReply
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

theorem letterBoard.decodeReturn
    (u : V.atPair E (boardPoint V (V.succ (V.succ V.empty)) n x y M₁ J) b) :
    ∃ y₁, b = boardPoint V V.empty (V.succ n) x y₁ M₁ J ∧ inkStep V n y y₁ := by
  rcases h.read u with ⟨_,_,_,_,_,_,e,_⟩|⟨_,_,_,_,_,_,_,_,e,_⟩|⟨_,_,_,_,_,y₁,e,p,i⟩
  · have v := at_top V (V.succ V.empty)
    rw [(boardPoint.inj e).1] at v
    exact (V.laws.empty_spec _ v).elim
  · have v := at_top V (V.succ V.empty)
    rw [(boardPoint.inj e).1] at v
    exact (IU16410.not_self V _ v).elim
  obtain ⟨_,rfl,rfl,rfl,rfl,rfl⟩ := boardPoint.inj e
  exact ⟨y₁,p,i⟩

theorem letterBoard.natural (w : V.mem n V.omega) : V.mem n P :=
  h.tr _ h.base.omega _ w

theorem letterBoard.pending (u : V.mem (boardPoint V V.empty n x y M₁ J) P) (v : V.mem m P) :
    V.mem (boardPoint V (V.succ V.empty) n x y (recordAdd V M₁ n m) J) P := by
  obtain ⟨_,a,b,c,e,f⟩ := boardPoint.parts h.tr u
  exact boardPoint.member (h.base.insert.pairs h.tr h.base.omega)
    (h.natural (V.laws.infinity.1.2 _ V.laws.infinity.1.1)) a b c
    (recordAdd.member h.tr h.base.insert h.base.omega e a v) f


end IU13B2.Dyadic.InternalTree.Loom
