import B2OwnInspectTests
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


theorem sampleView.ofLow (p : sampleView V κ H γ β B X Y K J U N Z F T π L A s t D R)
    (h : V.mem x (V.app H β)) : atSample V U Z F D R π x x := by
  obtain ⟨b,k,e⟩ := p.run.fixed _ h
  exact ⟨b,p.run.towordStretch.base_sample k _ _,e⟩

theorem sampleView.index (p : sampleView V κ H γ β B X Y K J U N Z F T π L A s t D R)
    (h : V.mem i κ) (d : V.mem i D) :
    atSample V U Z F D R π (V.app R i) (shiftPoint V π L i) := by
  have l := p.run.letters
  obtain ⟨x,y⟩ := p.run.towordSystem.sample p.place (l.map.2 _ h).1 ((l.cover _ h _).mpr d)
  exact ⟨_,(map_at p.place.map (l.read _ h _ _ _ p.place y)).symm ▸ y,rfl⟩

theorem sampleView.digit (p : sampleView V κ H γ β B X Y K J U N Z F T π L A s t D R)
    (h : V.mem m V.omega) : atSample V U Z F D R π m m := by
  have r := p.run
  have o := r.ord
  exact p.ofLow (r.agreement.ranks.ordinals o (below_top r.cap) _
    ((ord_mem o r.cap).1 _ r.lettersLow _ h))

theorem sampleView.inside (p : sampleView V κ H γ β B X Y K J U N Z F T π L A s t D R)
    (z : atSample V U Z F D R π x y) : V.mem y Y ↔ V.mem x X := by
  obtain ⟨a,g,rfl⟩ := z
  exact p.run.slice.2 _ _ _ _ p.place g

theorem sampleView.edge (p : sampleView V κ H γ β B X Y K J U N Z F T π L A s t D R)
    (z : atSample V U Z F D R π x y) (l : atSample V U Z F D R π a b) :
    V.mem y b ↔ V.mem x a := by
  obtain ⟨_,u,rfl⟩ := z
  obtain ⟨_,v,rfl⟩ := l
  exact p.run.edge _ _ _ _ _ _ p.place u v

end IU13B2.Dyadic.InternalTree.Loom
