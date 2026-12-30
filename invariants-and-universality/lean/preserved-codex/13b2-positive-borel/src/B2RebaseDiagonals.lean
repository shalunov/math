import B2RebaseIntersection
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



def diagonalRead (V : ZFCModel.{0}) (A I K q x y : V.obj) :=
  ∃ s, V.mem s I ∧ ∃ g, V.mem g A ∧ V.Map g K A ∧
    (∀ j, V.mem j K → V.atPair g j x) ∧ ∃ z, V.atPair q z y ∧ z = V.ordered g s

theorem diagonalRead.ticket (V : ZFCModel.{0}) (a i k q x y : Nat) :
    relativeTicket V (fun _ s => diagonalRead V (s a) (s i) (s k) (s q) (s x) (s y)) := by
  unfold diagonalRead
  have rev : ∀ i k l n, relativeTicket V (fun _ s =>
      ∃ w, V.atPair (s i) w (s k) ∧ w = V.ordered (s l) (s n)) := by
    intro i k l n
    refine (relativeTicket.anyEdge i (C:=fun _ s w y => y = s k ∧
      w = V.ordered (s l) (s n)) ((relativeTicket.eq _ _ _).both (relativeTicket.pair _ _ _ _))).congr ?_
    intro M s
    exact ⟨fun ⟨w,y,r,t,b⟩ => ⟨_,t ▸ r,b⟩,fun ⟨w,r,b⟩ => ⟨_,_,r,rfl,b⟩⟩
  repeat' first | apply rev | apply relativeTicket.map | apply relativeTicket.atPair |
    apply relativeTicket.both | apply relativeTicket.hit | apply relativeTicket.inside

def diagonalGraph (V : ZFCModel.{0}) (A B I K q f : V.obj) :=
  (∀ z, V.mem z f → ∃ x y, z = V.ordered x y ∧ V.mem x A ∧ V.mem y B) ∧
  ∀ x, V.mem x A → ∀ y, V.mem y B → (V.atPair f x y ↔ diagonalRead V A I K q x y)

theorem diagonalGraph.ticket (V : ZFCModel.{0}) (a b i k q f : Nat) :
    relativeTicket V (fun _ s => diagonalGraph V (s a) (s b) (s i) (s k) (s q) (s f)) := by
  unfold diagonalGraph
  repeat' first | apply diagonalRead.ticket | apply relativeTicket.atPair |
    apply relativeTicket.both | apply relativeTicket.inside | apply relativeTicket.unpair |
    apply relativeTicket.iff | apply relativeTicket.mem

theorem diagonalGraph.unique (m : diagonalGraph V A B I K q f) (n : diagonalGraph V A B I K q i) :
    f = i := by
  apply V.laws.ext
  intro z
  constructor
  · intro t
    obtain ⟨x,y,rfl,g,h⟩ := m.1 _ t
    exact (n.2 _ g _ h).mpr ((m.2 _ g _ h).mp t)
  intro t
  obtain ⟨x,y,rfl,g,h⟩ := n.1 _ t
  exact (m.2 _ g _ h).mpr ((n.2 _ g _ h).mp t)

end IU13B2.Dyadic.InternalTree.Loom
