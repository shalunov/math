import B2SpanBoundLabels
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


theorem upperPath.follow {r : V.obj → Prop}
    (p : upperPath V D X i δ W) (a : upperPath V D Q j δ W)
    (c : chartLists V D) (l : V.mem ℓ δ) (step : cutStep V X Q T f ℓ r) :
    ∃ k, upperPath V D T k δ W ∧ ∀ x, V.mem x D → V.app k x = V.app f (V.app i x) := by
  have m : V.mem δ X := p.fixed ▸ (p.arrow.1.2 _ p.height).1
  have h := step.closedTarget a.target (a.closed.small (c.moved a.target a.arrow))
    (c.moved p.target p.arrow) p.closed
  have fix := step.keepsBySpan p.root.large p.root.base l m
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,e,_⟩ := step
  obtain ⟨k,b,s⟩ := actual_elementary_composition p.arrow e.arrow
  exact ⟨k,⟨p.root,p.source,e.target,b,p.height,
    (s _ p.height).trans (by rw [p.fixed,fix.1]),p.levelsIn,p.segments,h⟩,s⟩

theorem storedCut.follow {r : V.obj → Prop}
    (p : storedCut V D X i δ W κ η) (a : upperPath V D Q j δ W)
    (c : chartLists V D) (l : V.mem ℓ δ) (step : cutStep V X Q T f ℓ r)
    (later : ∀ x, V.mem x (V.succ η) → V.app f x = x) :
    ∃ k, (∀ x, V.mem x D → V.app k x = V.app f (V.app i x)) ∧
      storedCut V D T k δ W κ η ∧ (∀ x, V.mem x (V.app W η) → V.app f x = x) := by
  have q := p.path
  have m : V.mem δ X := q.fixed ▸ (q.arrow.1.2 _ q.height).1
  have h := step.closedTarget a.target (a.closed.small (c.moved a.target a.arrow))
    (c.moved q.target q.arrow) q.closed
  have fix := step.keepsBySpan q.root.large q.root.base l m
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,e,_⟩ := step
  exact p.advance e.arrow e.target h (fun _ k => later _ (below_top k)) (later _ (at_top _ _)) fix.1

end IU13B2.Dyadic.InternalTree.Loom
