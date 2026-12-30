import B2FiberEquality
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


variable {g₀ g₁ g₂ h₀ h₁ h₂ C C' D₁ D₂ a' b' c' : V.obj}
variable (c₀ : fiberModel V η H σ H' A B X T f I K Z P E F W p ℓ)

include c₀ in
theorem fiberModel.projections (i : V.mem a I) (j₀ : V.mem b I) :
    ∃ t r s, V.mem t I ∧ V.mem r A ∧ V.mem s A ∧
      fixedProjection V (V.app f r) t a ∧ fixedProjection V (V.app f s) t b := by
  have s' := (c₀.labels _).mp i
  have r := (c₀.labels _).mp j₀
  obtain ⟨t,l,u,w⟩ := actual_distinct_seed_merge s' r.1
  obtain ⟨k,kw,b₀⟩ := l.1
  have m := b₀.map
  have ω : V.mem V.omega A := c₀.first.symm ▸ rank_omega_mem c₀.low c₀.col
  have one {x} (h : DistinctFiniteSeed V ℓ x) (o : ∀ y, RangeSeen V x y → RangeSeen V t y) :
      ∃ d, V.mem d A ∧ fixedProjection V (V.app f d) t x := by
    obtain ⟨n,nw,g⟩ := h.1
    obtain ⟨d,q,_,z⟩ := actual_distinct_seed_positions g.map m h.2 l.2 o
    have p' := fixedMapUp (V.omega_ord.1 _ kw) q
    have before := c₀.base.source _ ω _ nw
    have ld : V.mem d A := by
      rw [c₀.first] at before ω ⊢
      exact rank_map_mem c₀.low c₀.col before ω p'
    refine ⟨d,ld,?_⟩
    rw [chartPathPush c₀.base.arrow c₀.base.source c₀.base.target ω ld nw p']
    exact fixedProjection.ofPosition z q g.map m
  obtain ⟨d,e,v⟩ := one s' u
  obtain ⟨d',e',v'⟩ := one r w
  exact ⟨_,_,_,(c₀.labels _).mpr l,e,e',v,v'⟩

include c₀ in
theorem fiberModel.pure : fixedPure V K := by
  intro g m t w
  obtain ⟨_,_,_,r⟩ := c₀.tuples _ m
  obtain ⟨i,_,rfl⟩ := r.1 _ w
  exact ⟨_,_,rfl⟩


end IU13B2.Dyadic.InternalTree.Loom
