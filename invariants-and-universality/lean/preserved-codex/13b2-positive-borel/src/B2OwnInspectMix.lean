import B2OwnInspectWord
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


def indexMix (V : ZFCModel.{0}) (π L i n z t₀ a b : V.obj) :=
  ∀ k, V.mem k V.omega →
    (V.app a k = V.app b k ∧ V.mem (V.app a k) (shiftPoint V π L i)) ∨
    ∃ u, V.mem u n ∧ V.app a k = shiftPoint V π L (V.app z u) ∧
      V.app b k = shiftPoint V π L (V.app t₀ u)

theorem sampleView.mix (p : sampleView V κ H γ β B X Y K J U N Z F T π L A s t D R)
    (ik : V.mem i κ) (u : V.mem i D)
    (f : V.Map z n κ) (g : V.Map t₀ n κ)
    (l : ∀ k, V.mem k n → atSample V U Z F D R π (V.app P k) (shiftPoint V π L (V.app z k)))
    (l' : ∀ k, V.mem k n → atSample V U Z F D R π (V.app Q k) (shiftPoint V π L (V.app t₀ k)))
    (x₀ : atSample V U Z F D R π x a) (y₀ : atSample V U Z F D R π y b)
    (a₀ : V.mem a Y) (b₀ : V.mem b Y)
    (am : V.Map a V.omega W) (bm : V.Map b V.omega W)
    (xm : V.Map x V.omega W') (ym : V.Map y V.omega W')
    (h : indexMix V π L i n z t₀ a b) (k : V.obj) (w : V.mem k V.omega) :
    (V.app x k = V.app y k ∧ V.mem (V.app x k) (V.app R i)) ∨
    ∃ r, V.mem r n ∧ V.app x k = V.app P r ∧ V.app y k = V.app Q r := by
  have d := p.digit w
  have t := p.natural w
  rcases h k w with ⟨e,j⟩|⟨r,rn,ar,br⟩
  · obtain ⟨v,bv,hx,hy⟩ := (p.share x₀ y₀ d (p.index ik u) a₀ b₀ t (p.run.point ik).1).mp
      ⟨_,j,(am.2 _ w).2,e.symm ▸ (bm.2 _ w).2⟩
    exact .inl ⟨(map_at xm hx).trans (map_at ym hy).symm,(map_at xm hx).symm ▸ bv⟩
  exact .inr ⟨r,rn,map_at xm ((p.graph x₀ d (l r rn) a₀ t
    (p.run.point (f.2 _ rn).1).1).mp (ar ▸ (am.2 _ w).2)),
    map_at ym ((p.graph y₀ d (l' r rn) b₀ t (p.run.point (g.2 _ rn).1).1).mp (br ▸ (bm.2 _ w).2))⟩

end IU13B2.Dyadic.InternalTree.Loom
