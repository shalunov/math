import B2DecodeEncode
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



def stageWrites (V : ZFCModel.{0}) (X : V.obj) : Prop :=
    ∀ a, V.mem a X → ∀ Y, V.mem Y X → ∀ p, V.mem p X →
      V.Map p a Y → (∀ y, V.mem y Y → ∃ i, V.mem i a ∧ V.atPair p i y) →
      ∃ E, V.mem E X ∧ onSquare V a E ∧ ∀ i, V.mem i a → ∀ j, V.mem j a →
        (V.atPair E i j ↔ ∃ v, V.atPair p j v ∧ ∃ w, V.atPair p i w ∧ V.mem v w ∧ V.mem w Y)

theorem stageEncoder.ticket (V : ZFCModel.{0}) :
    relativeTicket V (fun X _ => stageEncoder V X) := by
  have h : relativeTicket V (fun X _ => stageWrites V X) := by
    unfold stageWrites
    repeat' first | apply stageEncoder.body | apply relativeTicket.each | apply relativeTicket.some |
      apply relativeTicket.map | apply relativeTicket.imp | apply relativeTicket.inside |
      apply relativeTicket.hit | apply relativeTicket.atPair
  exact h.congr (fun _ _ => stageEncoder.characterization.symm)

theorem stageEncoder.bounded (V : ZFCModel.{0}) (n : Nat) :
    relativeTicket V (fun _ s => stageEncoder V (s n)) := by
  have h : relativeTicket V (fun _ s => stageWrites V (s n)) := by
    unfold stageWrites
    repeat' first | apply stageEncoder.body | apply relativeTicket.map | apply relativeTicket.imp |
      apply relativeTicket.inside | apply relativeTicket.hit | apply relativeTicket.atPair
  exact h.congr (fun _ _ => stageEncoder.characterization.symm)

theorem stageEncoder.regular (v : levels V θ H) (h : V.Cofinality θ θ)
    (w : V.mem V.omega θ) : stageEncoder V (V.app H θ) := by
  intro a t Y _ p _ m s'
  obtain ⟨D,d⟩ := V.cartesian a a
  obtain ⟨E,r⟩ := V.relate a a (V.env p)
    (fun s => ∃ x y, V.atPair (s 2) (s 0) x ∧ V.atPair (s 2) (s 1) y ∧ V.mem y x)
    (by sets16410)
  change V.Rel a a E (fun i j => ∃ x y, V.atPair p i x ∧ V.atPair p j y ∧ V.mem y x) at r
  have q := (rowLimit.card h.1 v w).product t t d
  refine ⟨_,rank_subset_mem v q (fun _ u => (d _).mpr (r.1 _ u)),m,s',r.1,?_⟩
  intro i j u z
  rw [r.2 _ _ u z]
  constructor
  · rintro ⟨x,y,x₁,y₁,e⟩
    rwa [map_at m x₁,map_at m y₁]
  exact fun l => ⟨_,_,(m.2 _ u).2,(m.2 _ z).2,l⟩

end IU13B2.Dyadic.InternalTree.Loom
