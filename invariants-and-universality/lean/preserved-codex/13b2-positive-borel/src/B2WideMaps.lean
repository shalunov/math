import B2WideCollapse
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



theorem wideCollapse.maps (h : wideCollapse V P A T f k) : V.Map f A T ∧ V.Onto f A T :=
  h.graph.maps

theorem wideCollapse.injective (h : wideCollapse V P A T f k) : V.InjOn f A :=
  h.graph.injective h.hull.ext

theorem wideCollapse.size (h : wideCollapse V P A T f k) : V.AtMost T k :=
  ZFCModel.trans (sym_bound ⟨f,h.maps.1,h.injective,h.maps.2⟩) h.hull.size

theorem wideCollapse.transitive (h : wideCollapse V P A T f k) : V.isTrans T := by
  intro x hx y hy
  obtain ⟨i,m,rfl⟩ := h.maps.2 x hx
  obtain ⟨j,u,_,rfl⟩ := (h.graph.image m).mp hy
  exact (h.maps.1.2 j u).1

theorem wideCollapse.reflects (h : wideCollapse V P A T f k) (a : V.mem x A) (b : V.mem y A) :
    V.mem (V.app f x) (V.app f y) ↔ V.mem x y := by
  rw [h.graph.image b]
  constructor
  · rintro ⟨i,m,n,e⟩
    exact h.injective _ _ m a e ▸ n
  exact fun n => ⟨x,a,n,rfl⟩

structure wideChart (V : ZFCModel.{0}) (P A T f k : V.obj) : Prop where
  c : wideCollapse V P A T f k
  nats : V.sub V.omega A
  rules : chartRules V A

theorem wideChart.realize {S₁ : V.obj} (h : V.InfiniteCard k) (m : V.AtMost S₁ k) (params : List V.obj) :
    ∃ P A T f, wideChart V P A T f k ∧ V.sub S₁ A ∧ ∀ x ∈ params, V.mem x A := by
  obtain ⟨l,u⟩ := chartRules.available V
  obtain ⟨P,A,T,f,c,r,b,t⟩ := wideRealize l h m params
  exact ⟨_,_,_,_,⟨c,c.hull.elements _ c.hull.nat (V.refl_bound _),u _ r⟩,b,t⟩


end IU13B2.Dyadic.InternalTree.Loom
