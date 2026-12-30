import B2OwnSliceProbe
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


def roomClosed (V : ZFCModel.{0}) (X w o : V.obj) :=
  (∀ x, V.mem x X → ∀ y, V.mem y X → ∃ z, V.mem z X ∧ z = V.pair x y) ∧
    ∀ b, V.mem b w → ∃ L, V.mem L X ∧
      (∀ z, V.mem z L → ∃ i, V.mem i w ∧ ¬ V.mem i b ∧ z = V.ordered i o) ∧
      ∀ i, V.mem i w → ¬ V.mem i b → V.atPair L i o

theorem roomClosed.form : emCrossCommon (fun V U s => roomClosed V U (s 1) (s 2)) := by
  unfold roomClosed
  apply emCrossCommon.both
  · apply emCrossCommon.every
    apply emCrossCommon.every
    apply emCrossCommon.some
    apply emCrossCommon.pairEq
  apply emCrossCommon.allMem
  apply emCrossCommon.some
  apply emCrossCommon.both
  · apply emCrossCommon.allMem
    apply emCrossCommon.someMem
    apply emCrossCommon.both
    · apply emCrossCommon.neg; apply emCrossCommon.atom
    apply emCrossCommon.orderedEq
  apply emCrossCommon.allMem
  apply emCrossCommon.imp
  · apply emCrossCommon.neg; apply emCrossCommon.atom
  apply emCrossCommon.atPair

theorem markedRoom.closed (d : markedRoom V B X s K) :
    roomClosed V X (s 1) (s 2) := by
  rw [d.grammar.zero,d.grammar.omega]
  refine ⟨fun x a y b => ⟨_,d.domain.cl.pair _ _ a b,rfl⟩,?_⟩
  intro b u
  obtain ⟨L,k,t⟩ := d.domain.cl.tail b u
  exact ⟨L,k,fun _ => (t _).mp,fun i m n => (t _).mpr ⟨i,m,n,rfl⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
