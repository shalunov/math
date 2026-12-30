import B2FixedTreeWidth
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

def fixedMoves (V : ZFCModel.{0}) (L I J Q : V.obj) :=
  ∀ n k j, V.mem n V.omega → chartPred V I k n → StageArrow V J k (V.succ n) j →
    fixedMove V Q (V.app L k) (V.app L n) (V.app L (V.succ n)) j

theorem fixedFrame.prescribed (d : fixedFrame V L I J U F)
    (qx : V.mem Q (V.app L V.empty)) (tq : V.isTrans Q)
    (c : fixedClosed V (V.app L V.empty) Q) (w : V.mem V.omega Q)
    (u : fixedMoves V L I J Q) :
    ∃ L' J', V.app L' V.empty = Q ∧
      chartTree V L' I J' (V.sUnion U) (V.power (V.sUnion F)) ∧ fixedOver V L' I J' L J U F := by
  obtain ⟨L',p⟩ := d.cut qx tq
  obtain ⟨J',g,b,_⟩ := p.diagram
  refine ⟨L',J',p.start,⟨p.domain,g,d.forward,d.trans,d.pred,?_⟩,b⟩
  intro n k f nw s v
  have kw := (s.early d.forward nw).1
  obtain ⟨j,a⟩ := d.diagram.arrow _ _ kw (V.laws.infinity.1.2 _ nw) (.inr s.1)
  exact p.step c w g b nw s a v (u n k j nw s a)

theorem fixedFrame.rankCut (d : fixedFrame V L I J U F)
    (h : Inaccessible V κ) (v : IU13B1.Large.levels V κ H) (x : V.app L V.empty = V.app H κ)
    (a : Inaccessible V η) (m : V.mem η κ) (u : fixedMoves V L I J (V.app H η)) :
    ∃ L' J', V.app L' V.empty = V.app H η ∧ chartBase V (V.app L' V.empty) ∧
      chartTree V L' I J' (V.sUnion U) (V.power (V.sUnion F)) ∧ fixedOver V L' I J' L J U F := by
  obtain ⟨R,r⟩ := v.restrict h.1.1 m
  have eq := v.agree r h.1.1 (below_top m) (at_top _ _)
  have qx : V.mem (V.app H η) (V.app L V.empty) := by
    rw [x]
    exact (v.2 _ (at_top _ _) _).mpr ⟨_,m,fun _ y => y⟩
  have b : chartBase V (V.app H η) := eq.symm ▸ chartBase.rank a r
  have c : fixedClosed V (V.app L V.empty) (V.app H η) := eq.symm ▸ fixedClosed.rank a r _
  obtain ⟨L',J',s,g,p⟩ := d.prescribed qx (v.trans h.1.1 (below_top m)) c b.omega u
  exact ⟨L',J',s,s.symm ▸ b,g,p⟩

end IU13B2.Dyadic.InternalTree.Loom
