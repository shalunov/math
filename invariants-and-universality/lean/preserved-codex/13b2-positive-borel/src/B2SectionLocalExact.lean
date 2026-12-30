import B2SectionLocalHit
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


variable {C C' B' N' J' K' η' μ' ω' Z₃ W₀ : V.obj}
variable (lr : lowerRecord V X Y c e j C B N μ ℓ J' K η)
variable (sel : selectedSupport V X Z b K Y D e J' ℓ)
variable (sq : ∀ z, V.mem z X → V.app b z = V.app j (V.app c z))
variable (d₀ : comparedSpan V X Z b K J' e A' T' p i' F')

structure localSpan (V : ZFCModel.{0})
    (X Y D Z c e j C B N μ ℓ J' K η b A' T' p i' F' : V.obj) : Prop where
  record : lowerRecord V X Y c e j C B N μ ℓ J' K η
  selected : selectedSupport V X Z b K Y D e J' ℓ
  equation : ∀ z, V.mem z X → V.app b z = V.app j (V.app c z)
  span : comparedSpan V X Z b K J' e A' T' p i' F'
  image : V.app i' C = B
  before : ∀ x, V.mem x C → V.app i' x = V.app N x
  after : ∀ x, V.mem x B → V.mem x T' ∧ V.app F' x = V.app e x

include lr sel sq d₀ in
theorem lowerRecord.correct (l : clipLaw V X V.omega) :
    localSpan V X Y D Z c e j C B N μ ℓ J' K η b A' T' p i' F' := by
  have g := d₀.returnMap
  have a := innerEmbedding.ofFull sel.image sel.issuer.trans sel.target
  have m := (d₀.forward.map.2 _ lr.cut).1
  have u := (d₀.arrows _ lr.cut).trans ((sq _ lr.cut).trans lr.image)
  have t := d₀.forward.transitive lr.cut lr.core.source
  have v : sameImage V B (V.app i' C) e F' := by
    intro x
    constructor
    · rintro ⟨z,zm,h⟩
      obtain rfl := map_at a.map h
      obtain ⟨y,ym,eq⟩ := d₀.onto _ (lr.hit sel sq d₀ zm)
      have p := (g.member ym m).mp (by
        rw [eq,u]
        exact (a.member (a.tx _ lr.output _ zm) lr.output).mpr zm)
      exact ⟨_,p,by rw [← eq]; exact (g.map.2 _ ym).2⟩
    rintro ⟨z,zm,h⟩
    obtain rfl := map_at g.map h
    have q := g.tx _ m _ zm
    apply lr.inverseHit sel sq d₀ l (d₀.low.2 _ q).1
    rw [← u]
    exact (g.member q m).mpr zm
  obtain ⟨k₀,q₀⟩ := v.rigid a g lr.output m lr.core.target t
  rw [← k₀] at m
  have y := g.tx _ m
  refine ⟨lr,sel,sq,d₀,k₀.symm,?_,fun _ z => ⟨y _ z,(q₀ _ z).symm⟩⟩
  intro z t₀'
  have m₁ := sel.source.trans _ lr.cut _ t₀'
  have q := (lr.core.graph.2 _ t₀').1
  exact g.inj _ _ (d₀.forward.map.2 _ m₁).1 (y _ q)
    ((d₀.arrows _ m₁).trans ((sq _ m₁).trans ((lr.agrees _ t₀').trans (q₀ _ q))))

end IU13B2.Dyadic.InternalTree.Loom
