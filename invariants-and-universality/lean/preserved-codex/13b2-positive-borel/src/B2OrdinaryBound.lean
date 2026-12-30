import B2OrdinaryHeight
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


theorem scaleLadder.bounded (h : scaleLadder V p ρ κ f) : boundedOmega V κ := by
  intro g m
  obtain ⟨D,d⟩ := V.relate V.omega ρ (push g (V.env f))
    (fun s => ∃ y z, V.atPair (s 2) (s 0) y ∧ V.atPair (s 3) (s 1) z ∧ V.mem y z)
    (by sets16410)
  change V.Rel V.omega ρ D (fun n i => ∃ y z, V.atPair g n y ∧ V.atPair f i z ∧ V.mem y z) at d
  obtain ⟨l,b,a⟩ := select d (by
    intro n t
    obtain ⟨i,e,r⟩ := h.cofinal _ (m.2 _ t).1
    exact ⟨_,e,_,_,(m.2 _ t).2,(h.graph.2 _ e).2,r⟩)
  obtain ⟨β,u,w⟩ := boundedOmega.regular h.length h.infinite _ b
  refine ⟨_,(h.graph.2 _ u).1,?_⟩
  intro i t
  obtain ⟨y,z,j,q,p₁⟩ := a _ t
  rw [← map_at h.graph q,← map_at m j] at p₁
  exact h.height.2.1 _ (h.graph.2 _ u).1 _ (h.increasing _ _ (w _ t) u) _ p₁

theorem scaleClosure.above (o : V.Ordinal p) (w : V.mem V.omega p) :
    ∃ κ, uncountableHeight V κ ∧ V.mem p κ ∧ boundedOmega V κ ∧ scaleClosure V κ := by
  obtain ⟨_,ρ,k,_,_,r,q⟩ := fixedRegularBoundary o w
  have d := Fragment.regular k r
  obtain ⟨κ,f,h⟩ := scaleLadder.build o w d (d.1.1.1 _ q _ w)
  exact ⟨_,⟨h.card,h.height.1 _ h.high _ w⟩,h.high,h.bounded,h.closed⟩

end IU13B2.Dyadic.InternalTree.Loom
