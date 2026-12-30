import B2OwnUnpadRange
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


theorem inspection.preimage (r : inspection V κ H γ β B X Y K J U N Z F T π L A s t) (f : pointRange V κ π L I)
    (a : V.mem i κ) (b : V.mem j κ)
    (d : sharpEMFrameLater V W (fun x => V.mem x I ∧ V.mem x (shiftPoint V π L j))
      (shiftPoint V π L i) n z) :
    ∃ g, indexWord V κ i j n g ∧ ∀ k, V.mem k n → V.app z k = shiftPoint V π L (V.app g k) := by
  obtain ⟨_,p⟩ := V.relate n κ (push L (push π (V.env z)))
    (fun s => ∃ x y, V.atPair (s 2) (s 1) x ∧ V.atPair (s 3) x y ∧ V.atPair (s 4) (s 0) y)
    (by sets16410)
  change V.Rel n κ _ (fun k l => ∃ x y, V.atPair L l x ∧ V.atPair π x y ∧ V.atPair z k y) at p
  obtain ⟨g,m,t⟩ := select p (by
    intro k e
    obtain ⟨l,u,w⟩ := f.hit _ (d.2.1 _ e).1.1
    exact ⟨l,u,_,_,(r.letters.map.2 _ u).2,(r.map.2 _ (r.letters.map.2 _ u).1).2,
      by change V.atPair z k (shiftPoint V π L l); rw [w]; exact (d.1.2 _ e).2⟩)
  have h k (e : V.mem k n) : V.app z k = shiftPoint V π L (V.app g k) := by
    obtain ⟨x,y,u,v,o⟩ := t _ e
    unfold shiftPoint
    rw [map_at d.1 o,map_at r.letters.map u,map_at r.map v]
  refine ⟨_,⟨⟨m,?_,?_⟩,?_⟩,h⟩
  · intro k e w
    apply (d.2.1 _ e).2
    rw [h k e]
    exact (r.increasing (m.2 _ e).1 a).mpr w
  · intro k l e w z₀
    rw [← r.increasing (m.2 _ e).1 (m.2 _ w).1,←h _ e,←h _ w]
    exact d.2.2 _ _ e w z₀
  intro k e
  rw [←r.increasing (m.2 _ e).1 b,←h _ e]
  exact (d.2.1 _ e).1.2

end IU13B2.Dyadic.InternalTree.Loom
