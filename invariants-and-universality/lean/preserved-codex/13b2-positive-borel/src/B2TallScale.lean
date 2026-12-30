import B2TallOrdinal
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


def hasRegularScale (V : ZFCModel.{0}) (β χ g : V.obj) :=
  V.Map g β χ ∧ scaleOrder V g ∧ ∀ i z, V.atPair g i z → V.mem β z ∧ V.Cofinality z z

def scaleClosure (V : ZFCModel.{0}) (κ : V.obj) :=
  ∀ β γ, V.mem β κ → V.mem γ κ →
    ∃ a b g, V.mem β a ∧ V.mem γ a ∧ V.mem b κ ∧ hasRegularScale V a b g

theorem scaleClosure.segment (sc : scaleClosure V κ) (h : uncountableHeight V κ)
    (v : levels V κ H) (x : X = V.app H κ) (a : V.mem β κ) (b : V.mem γ κ) :
    ∃ χ g, scaleSegment V X β γ χ g := by
  subst X
  obtain ⟨τ,χ,g,i,j,k,m,e,d⟩ := sc _ _ a b
  have p := ord_mem h.1.1 k
  have l := ((d _ _ (m.2 _ j).2).2.1.1)
  obtain ⟨f,r,u⟩ := chartRestrict m ((ord_mem l (d _ _ (m.2 _ j).2).1).1 _ j) (fun _ t => t)
  have t := v.ordinals h.1.1 (at_top _ _)
  refine ⟨_,_,t _ b,t _ k,p,(h.row v).function (t _ b) (t _ k) r,r,?_,?_⟩
  · intro n y eq
    have w := (pair_domain r eq).1
    rw [← map_at r eq,u _ w]
    have s := d _ _ (m.2 _ ((ord_mem l (d _ _ (m.2 _ j).2).1).1 _ j _ w)).2
    exact ⟨s.2.1.1.1 _ s.1 _ i,stageRegular.ofRegular s.2 _⟩
  intro n y eq k z eq' b₁
  have s := (ord_mem l (d _ _ (m.2 _ j).2).1).1 _ j
  have w := (pair_domain r eq).1
  have w' := (pair_domain r eq').1
  rw [← map_at r eq,← map_at r eq',u _ w,u _ w']
  exact e _ _ (m.2 _ (s _ w)).2 _ _ (m.2 _ (s _ w')).2 b₁

end IU13B2.Dyadic.InternalTree.Loom
