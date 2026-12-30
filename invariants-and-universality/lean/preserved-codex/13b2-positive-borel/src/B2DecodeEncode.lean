import B2DecodeCross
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



def stageEncoder (V : ZFCModel.{0}) (X : V.obj) :=
  ∀ a, V.mem a X → ∀ Y, V.mem Y X → ∀ p, V.mem p X →
    V.Map p a Y → V.Onto p a Y → ∃ E, V.mem E X ∧ ordinalCode V a E Y p

theorem stageEncoder.body (V : ZFCModel.{0}) (a y p e : Nat) :
    relativeTicket V (fun _ s => onSquare V (s a) (s e) ∧
      ∀ i, V.mem i (s a) → ∀ j, V.mem j (s a) →
        (V.atPair (s e) i j ↔ ∃ v, V.atPair (s p) j v ∧ ∃ w, V.atPair (s p) i w ∧
          V.mem v w ∧ V.mem w (s y))) := by
  unfold onSquare
  repeat' first | apply relativeTicket.both | apply relativeTicket.atPair | apply relativeTicket.mem |
    apply relativeTicket.iff | apply relativeTicket.inside | apply relativeTicket.hit |
    apply relativeTicket.pair | apply relativeTicket.output

theorem stageEncoder.characterization :
    stageEncoder V X ↔
    ∀ a, V.mem a X → ∀ Y, V.mem Y X → ∀ p, V.mem p X →
      V.Map p a Y → (∀ y, V.mem y Y → ∃ i, V.mem i a ∧ V.atPair p i y) →
      ∃ E, V.mem E X ∧ onSquare V a E ∧ ∀ i, V.mem i a → ∀ j, V.mem j a →
        (V.atPair E i j ↔ ∃ v, V.atPair p j v ∧ ∃ w, V.atPair p i w ∧ V.mem v w ∧ V.mem w Y) := by
  constructor
  · intro t a z Y u p w m h
    obtain ⟨E,e,d⟩ := t _ z _ u _ w m (fun y v => by
      obtain ⟨i,n,q⟩ := h _ v
      exact ⟨_,n,map_at m q⟩)
    refine ⟨_,e,d.square,?_⟩
    intro i r j s'
    rw [d.2.2.2 _ _ r s']
    exact ⟨fun l => ⟨_,(m.2 _ s').2,_,(m.2 _ r).2,l,(m.2 _ r).1⟩,
      fun ⟨_,v,_,b,l,_⟩ => by change V.mem (V.app p j) (V.app p i); rwa [map_at m v,map_at m b]⟩
  intro t a z Y u p w m h
  obtain ⟨E,e,d,l⟩ := t _ z _ u _ w m (fun _ v => by
    obtain ⟨i,n,rfl⟩ := h _ v
    exact ⟨_,n,(m.2 _ n).2⟩)
  refine ⟨_,e,m,h,?_,?_⟩
  · intro x v
    obtain ⟨i,b,j,k,q⟩ := d _ v
    exact ⟨_,_,b,k,q⟩
  intro i j r s'
  rw [l _ r _ s']
  exact ⟨fun ⟨_,v,_,b,n,_⟩ => by change V.mem (V.app p j) (V.app p i); rwa [map_at m v,map_at m b],
    fun n => ⟨_,(m.2 _ s').2,_,(m.2 _ r).2,n,(m.2 _ r).1⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
