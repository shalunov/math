import B2OwnAlgebraSupports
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


theorem wordStretch.four (r : wordStretch V κ J W U N Z F A T π)
    (u : V.mem x U)
    (h : ∀ X H a, blockPlacement V X J H → wordSample V U Z F X H x a → V.Ordinal a)
    (a : V.mem y (V.app π x)) (b : V.mem z y) (c : V.mem w z) :
    V.mem w y := by
  obtain ⟨_,l⟩ := r.block
  have y' := r.tr _ (r.map.2 _ u).1 _ a
  have z' := r.tr _ y' _ b
  have w' := r.tr _ z' _ c
  obtain ⟨i,m,rfl⟩ := r.onto _ y'
  obtain ⟨j,n,rfl⟩ := r.onto _ z'
  obtain ⟨k,o,rfl⟩ := r.onto _ w'
  obtain ⟨_,q₁,f₁,_⟩ := r.towordSystem.support u
  obtain ⟨_,q₂,f₂,_⟩ := r.towordSystem.support m
  obtain ⟨_,q₃,f₃,_⟩ := r.towordSystem.support n
  obtain ⟨_,q₄,f₄,_⟩ := r.towordSystem.support o
  obtain ⟨_,S,s₁,s₂,_⟩ := q₁.merge q₂
  obtain ⟨_,P,s₃,s₄,_⟩ := q₃.merge q₄
  obtain ⟨_,B,p₁,p₂,_⟩ := S.merge P
  obtain ⟨H,p⟩ := l.place r.ord B.1 B.count
  obtain ⟨_,d⟩ := r.towordSystem.sample p u ((f₁.larger s₁).larger p₁)
  obtain ⟨_,e⟩ := r.towordSystem.sample p m ((f₂.larger s₂).larger p₁)
  obtain ⟨_,f⟩ := r.towordSystem.sample p n ((f₃.larger s₃).larger p₂)
  obtain ⟨_,g⟩ := r.towordSystem.sample p o ((f₄.larger s₄).larger p₂)
  exact (r.edge _ _ _ _ _ _ p g e).mpr
    ((h _ _ _ p d).2.1 _ ((r.edge _ _ _ _ _ _ p e d).mp a)
      _ ((r.edge _ _ _ _ _ _ p f e).mp b) _ ((r.edge _ _ _ _ _ _ p g f).mp c))

end IU13B2.Dyadic.InternalTree.Loom
