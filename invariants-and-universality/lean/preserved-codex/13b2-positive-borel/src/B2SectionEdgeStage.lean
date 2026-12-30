import B2SectionLocalActual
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


theorem stageLevel.widthRows (h : stageLevel V X α A)
    (o : V.Ordinal α) (a : V.isTrans X) (u : V.mem α X)
    (l : ∀ k, V.mem k α → ∃ b, V.mem b α ∧ V.mem k b)
    (m : V.mem ℓ α) :
    (∀ P, V.mem P X → (∀ z, V.mem z P → V.sub z ℓ) → V.mem P A) ∧
    ∀ p, V.mem p X → (∀ z, V.mem z p → ∃ x y, z = V.ordered x y ∧ V.sub x ℓ ∧ V.sub y ℓ) →
      V.mem p A := by
  obtain ⟨_,_,Y,_,H,_,rfl,v,r⟩ := h
  have inc := v.containsOrdinal o a u m
  obtain ⟨b,ba,mb⟩ := l _ m
  obtain ⟨c,ca,bc⟩ := l _ ba
  obtain ⟨d,da,cd⟩ := l _ ca
  have r₁ := v.1.2 _ (below_top m)
  have r₂ := v.1.2 _ (below_top ba)
  have r₃ := v.1.2 _ (below_top ca)
  have r₄ := v.1.2 _ (below_top da)
  have step (z) (p : V.mem z X) (s' : V.sub z ℓ) : V.mem z (V.app H b) :=
    (v.2 _ (below_top ba) _ r₂.1 r₂.2 _ p).mpr ⟨_,mb,_,r₁.1,r₁.2,fun _ y => inc _ (s' _ y)⟩
  have last := v.2 _ (at_top _ _) _ (pair_domain v.1 r).2 r
  constructor
  · intro P t g
    exact (last _ t).mpr ⟨_,ba,_,r₂.1,r₂.2,fun _ y => step _ (a _ t _ y) (g _ y)⟩
  have pair (x y) (sx : V.sub x ℓ) (sy : V.sub y ℓ) (p : V.mem (V.pair x y) X) :
      V.mem (V.pair x y) (V.app H c) := by
    refine (v.2 _ (below_top ca) _ r₃.1 r₃.2 _ p).mpr ⟨_,bc,_,r₂.1,r₂.2,?_⟩
    intro z q
    have m₀ := a _ p _ q
    rcases (V.laws.pair_spec _ _ _).mp q with rfl|rfl
    · exact step _ m₀ sx
    exact step _ m₀ sy
  intro p t g
  refine (last _ t).mpr ⟨_,da,_,r₄.1,r₄.2,?_⟩
  intro z y
  obtain ⟨x,w,rfl,k₁,k₂⟩ := g _ y
  have zm := a _ t _ y
  refine (v.2 _ (below_top da) _ r₄.1 r₄.2 _ zm).mpr ⟨_,cd,_,r₃.1,r₃.2,?_⟩
  intro b q
  have bm := a _ zm _ q
  rcases (V.laws.pair_spec _ _ _).mp q with rfl|rfl
  · exact pair _ _ k₁ k₁ bm
  exact pair _ _ k₁ k₂ bm

end IU13B2.Dyadic.InternalTree.Loom
