import B2RegularMeasure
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



/-- No map in the given stage from a smaller ordinal is cofinal. -/
def stageRegular (V : ZFCModel.{0}) (X β : V.obj) :=
  ∀ a, V.mem a β → ∀ f, V.mem f X → V.Map f a β →
    ¬∀ b, V.mem b β → ∃ i, V.mem i a ∧ ∃ y, V.atPair f i y ∧ (b = y ∨ V.mem b y)

theorem stageRegular.ticket (V : ZFCModel.{0}) (n : Nat) :
    relativeTicket V (fun X s => stageRegular V X (s n)) := by
  unfold stageRegular
  repeat' first | apply relativeTicket.inside | apply relativeTicket.each |
    apply relativeTicket.neg | apply relativeTicket.imp | apply relativeTicket.map |
    apply relativeTicket.hit | apply relativeTicket.output | apply relativeTicket.either |
    apply relativeTicket.eq | apply relativeTicket.mem

theorem stageRegular.ofRegular (s' : V.Cofinality β β) (X : V.obj) : stageRegular V X β := by
  intro a u f _ m t
  apply s'.2.2 _ u
  refine ⟨_,m,?_⟩
  intro b w
  obtain ⟨i,v,y,z,e⟩ := t _ w
  exact ⟨_,v,by rw [map_at m z]; exact e⟩

theorem stageRegular.shift (e : Elementary V X Y j) (a : V.isTrans X) (b : V.isTrans Y)
    (x : V.mem β X) : stageRegular V X β ↔ stageRegular V Y (V.app j β) :=
  (innerEmbedding.ofFull e a b).read (stageRegular.ticket V 0) (V.env β) (fun _ => x)

theorem stageRegular.bounded (h : stageRegular V X β) (o : V.Ordinal β)
    (m : V.mem a β) (t : V.mem f X) (w : V.Map f a β) :
    ∃ b, V.mem b β ∧ ∀ i, V.mem i a → V.mem (V.app f i) b := by
  by_contra no
  apply h _ m _ t w
  intro b v
  by_contra none
  apply no
  refine ⟨b,v,fun i l => ?_⟩
  exact ((o.2.2 _ _ v (w.2 _ l).1).resolve_left (fun e =>
    none ⟨_,l,_,(w.2 _ l).2,.inl e⟩)).resolve_left fun e =>
      none ⟨_,l,_,(w.2 _ l).2,.inr e⟩


end IU13B2.Dyadic.InternalTree.Loom
