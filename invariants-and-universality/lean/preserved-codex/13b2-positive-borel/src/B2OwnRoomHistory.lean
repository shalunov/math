import B2OwnRoomSplit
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

def priorLetter (V : ZFCModel.{0}) (k p l v x y M J S₂ m : V.obj) :=
   V.mem p k ∧ ∃ n, V.mem n k ∧ l = V.succ n ∧ takeBits V y l v ∧
     ∃ r, V.atPair J p r ∧ ∃ b, V.atPair M p b ∧
     (∃ μ' p' n' v' N', moveTag V b μ' p' n' v' N' ∧ n' = n ∧ takeBits V v n v') ∧
     ∃ u, takeBits V x l u ∧ V.atPair S₂ (V.ordered r u) m

theorem relativeTicket.inputBit (V : ZFCModel.{0}) (x l S r m : Nat) :
    relativeTicket V (fun _ s => ∃ u, takeBits V (s x) (s l) u ∧
      V.atPair (s S) (V.ordered (s r) u) (s m)) := by
  have t : relativeTicket V (fun _ s => ∃ a b, V.atPair (s S) a b ∧ b = s m ∧
      ∃ c u, a = V.ordered c u ∧ c = s r ∧ takeBits V (s x) (s l) u) := by
    repeat' first | apply relativeTicket.anyEdge | apply relativeTicket.unpair |
      apply relativeTicket.both | apply relativeTicket.eq | apply relativeTicket.bits
  apply t.congr
  intro U s
  exact ⟨by rintro ⟨_,_,h,rfl,_,_,rfl,rfl,p⟩; exact ⟨_,p,h⟩,
    by rintro ⟨_,p,h⟩; exact ⟨_,_,h,rfl,_,_,rfl,rfl,p⟩⟩

theorem relativeTicket.prior (V : ZFCModel.{0}) (k p l v x y M J S m : Nat) :
    relativeTicket V (fun _ s => priorLetter V (s k) (s p) (s l) (s v) (s x) (s y) (s M) (s J) (s S) (s m)) := by
  unfold priorLetter
  repeat' first | apply relativeTicket.mem | apply relativeTicket.both | apply relativeTicket.hit |
    apply relativeTicket.succ | apply relativeTicket.bits | apply relativeTicket.output |
    apply relativeTicket.tagRead | apply relativeTicket.eq | apply relativeTicket.inputBit

theorem legalLetter.history :
    legalLetter V δ o₀ S₁ S₂ x y M₁ J k m ↔
    ∃ μ p l v N, moveTag V m μ p l v N ∧ V.mem μ δ ∧
      (V.mem m S₁ ∧ l = o₀ ∨ priorLetter V k p l v x y M₁ J S₂ m) := by
  refine exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ =>
      and_congr_right fun _ => or_congr_right ?_
  constructor
  · rintro ⟨n,u,r,b,h,w,i,s,t,l,a,⟨_,_,_,_,g,z⟩,p⟩
    exact ⟨h,n,w,i,t,r,l,b,a,⟨_,_,_,_,_,g,rfl,z⟩,u,s,p⟩
  rintro ⟨h,n,w,i,t,r,l,b,a,⟨_,_,_,_,_,g,rfl,z⟩,u,s,p⟩
  exact ⟨_,u,r,b,h,w,i,s,t,l,a,⟨_,_,_,_,g,z⟩,p⟩

end IU13B2.Dyadic.InternalTree.Loom
