import B2TransferRowClosure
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


variable {r₀' : rowRequest V} {h g : V.obj}

theorem upperPath.provision (p : upperPath V D X j δ W) (c : chartLists V D)
    (z : requestFormula V r₀') : rowProvision V X δ r₀' := by
  have r : rowProvision V X (V.app j δ) r₀' :=
    ((innerEmbedding.ofFull p.arrow p.source p.target).read z.provision (V.env δ)
      (fun _ => p.height)).mp (p.root.provision c z)
  rwa [p.fixed] at r

theorem upperPath.obtainRow
    (p : upperPath V D X j δ W) (c : chartLists V D)
    (e : V.mem η δ) (u : V.mem A X) (t : stageLevel V X η A) (m : V.mem P A)
    (z : requestFormula V r₀') (a₀ : V.mem f X) (a₁ : V.mem g X) (a₂ : V.mem h X) (a₃ : V.mem i X)
    (v : ∀ x, V.mem x P → ∃ y, V.mem y X ∧ r₀' X f g h i x y) :
    ∃ b, V.mem b X ∧ V.Map b P X ∧ ∀ x, V.mem x P → r₀' X f g h i x (V.app b x) := by
  obtain ⟨b,w,k,r⟩ := p.provision c z _ e _ u t _ m _ a₀ _ a₁ _ a₂ _ a₃ v
  have l := (nativeMap.iff (c.moved p.target p.arrow) w).mp k
  refine ⟨_,w,l,?_⟩
  intro x d
  obtain ⟨_,_,a,r'⟩ := r _ d
  rwa [map_at l a]

theorem upperPath.ownsRow
    (p : upperPath V D X j δ W) (c : chartLists V D)
    (e : V.mem η δ) (u : V.mem A X) (t : stageLevel V X η A) (m : V.mem P A)
    (z : requestFormula V r₀') (a₀ : V.mem f X) (a₁ : V.mem g X) (a₂ : V.mem h X) (a₃ : V.mem i X)
    (y : V.Map b P X)
    (v : ∀ x, V.mem x P → ∀ z, V.mem z X → (r₀' X f g h i x z ↔ z = V.app b x)) :
    V.mem b X := by
  obtain ⟨k,q,l,s⟩ := p.obtainRow c e u t m z a₀ a₁ a₂ a₃
    (fun _ d => ⟨_,(y.2 _ d).1,(v _ d _ (y.2 _ d).1).mpr rfl⟩)
  exact V.map_ext l y (fun _ d => (v _ d _ (l.2 _ d).1).mp (s _ d)) ▸ q

end IU13B2.Dyadic.InternalTree.Loom
