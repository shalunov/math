import B2CarriedSwap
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


/-- Keep the original tag and the literal entry test when the cell
    changes ambient carrier. No policy or strategy is in this predicate. -/
def proposedWord (V : ZFCModel.{0}) (D : V.obj) (t : Nat → V.obj)
    (c m ν p k n u v N : V.obj) :=
  (∃ a, V.mem a D ∧ ∃ b, V.mem b D ∧ ∃ h, V.mem h D ∧
    m = V.ordered ν a ∧ a = V.ordered b N ∧ b = V.ordered p h ∧ h = V.ordered k v) ∧
  V.mem n (t 0) ∧ k = V.succ n ∧ V.sub u k ∧ V.sub v k ∧
  (∃ A, V.mem A D ∧ stageLevel V D ν A ∧
    ∀ c₁ x, V.atPair N c₁ x → V.mem c₁ (t 2) ∧ V.Map x (t 0) A) ∧
  ∃ x, V.mem x D ∧ V.atPair N c x ∧
    V.atPair x (t 10) k ∧ V.atPair x (t 11) u ∧ V.atPair x (t 12) v

theorem proposedWord.ticket (V : ZFCModel.{0}) (e : Nat → Nat) (c m ν p k n u v b : Nat) :
    relativeTicket V (fun X s =>
      proposedWord V X (s ∘ e) (s c) (s m) (s ν) (s p) (s k) (s n) (s u) (s v) (s b)) := by
  unfold proposedWord Function.comp
  repeat' first | apply stageLevel.ticket | apply relativeTicket.map | apply relativeTicket.sub |
    apply relativeTicket.both | apply relativeTicket.atPair | apply relativeTicket.eachEdge |
    apply relativeTicket.some | apply relativeTicket.succ | apply relativeTicket.pair | apply relativeTicket.mem

theorem proposedWord.tag {D : V.obj} (h : proposedWord V D t c m ν p k n u v N) :
    moveTag V m ν p k v N := by
  obtain ⟨_,_,_,_,_,_,a,b,k₀,d⟩ := h.1
  unfold moveTag
  rw [a,b,k₀,d]

end IU13B2.Dyadic.InternalTree.Loom
