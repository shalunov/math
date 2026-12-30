import B2OwnInspectVertical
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


def indexWord (V : ZFCModel.{0}) (κ i j n z : V.obj) :=
  markedTuple V κ i n z ∧ ∀ k, V.mem k n → V.mem (V.app z k) j

theorem indexWord.tuple (g : indexWord V κ i j n z) : risingTuple V n κ z :=
  ⟨g.1.1,g.1.2.2⟩

theorem sampleView.word (p : sampleView V κ H γ β B X Y K J U N Z F T π L A s t D R)
    (ik : V.mem i κ) (u : V.mem i D) (v : V.mem j D)
    (g : indexWord V κ i j n z) (f : ∀ k, V.mem k n → V.mem (V.app z k) D) :
    ∃ q, markedTuple V J (V.app R i) n q ∧
      (∀ k, V.mem k n → V.mem (V.app q k) (V.app R j)) ∧
      ∀ k, V.mem k n → atSample V U Z F D R π (V.app q k) (shiftPoint V π L (V.app z k)) := by
  have t : risingTuple V n D z :=
    ⟨⟨g.1.1.1,fun _ b => ⟨f _ b,(g.1.1.2 _ b).2⟩⟩,g.1.2.2⟩
  obtain ⟨q,r,_,a⟩ := p.place.pull t
  refine ⟨q,⟨r.1,?_,r.2⟩,?_,?_⟩
  · intro k w
    rw [a _ w]
    exact fun y => g.1.2.1 _ w ((p.place.reflect p.run.ord p.run.sub
      (g.1.1.2 _ w).1 ik (f _ w) u).mp y)
  · intro k w
    rw [a _ w]
    exact p.place.order _ _ (f _ w) v (g.2 _ w)
  intro k w
  rw [a _ w]
  exact p.index (g.1.1.2 _ w).1 (f _ w)

end IU13B2.Dyadic.InternalTree.Loom
