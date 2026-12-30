import B2WideEmbedded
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



structure foldedChart (V : ZFCModel.{0}) (D X j Q k Y i π : V.obj) : Prop where
  chart : stageChart V D Y i
  small : V.AtMost Y k
  embedding : Elementary V Y X π
  cover : V.sub Q Y
  fixed : ∀ x, V.mem x Q → V.app π x = x
  commutes : ∀ x, V.mem x D → V.app π (V.app i x) = V.app j x
  agrees : ∀ x, V.mem x D → V.mem (V.app j x) Q → V.app i x = V.app j x

theorem stageChart.fold (h : stageChart V D X j)
    (q : V.InfiniteCard k) (c : V.AtMost Q k) (s' : V.sub Q X) (u : V.isTrans Q) :
    ∃ Y i π, foldedChart V D X j Q k Y i π := by
  obtain ⟨jx,r,rx,r₁,r₂⟩ := h.inside
  obtain ⟨dx,b,bx,b₁,b₂⟩ := h.small
  obtain ⟨P,A,T,f,t,l,z⟩ := wideChart.realize q c [X,j,D,r,b]
  have a := z X (by simp)
  have d := z D (by simp)
  have w := z j (by simp)
  have inc : V.sub D A := t.c.hull.elements _ d ⟨b,b₁,b₂⟩
  obtain ⟨π,p⟩ := t.make a
  obtain ⟨e,o⟩ := t.embedded a w h.source d inc p h.arrow
  have m := t.imageCount a d dx (z _ (by simp)) bx b₁ b₂
  rw [t.transitiveFixed h.source d inc] at m
  have y := t.c.transitive _ (t.c.maps.1.2 _ a).1
  refine ⟨_,_,_,⟨h.source,t.trans a h.target,e,
    t.imageCount a w jx (z _ (by simp)) rx r₁ r₂,m⟩,
    ZFCModel.trans (sub_bound y) t.c.size,p.wideElementary t a,t.c.contained a u l s',
    ?_,fun _ v => (o _ v).2,?_⟩
  · intro x v
    have g := p.wideRead t (l _ v) (s' _ v) a
    rwa [t.c.fixed u l _ v] at g
  intro x v g
  exact (o _ v).1.trans (t.c.fixed u l _ g)


end IU13B2.Dyadic.InternalTree.Loom
