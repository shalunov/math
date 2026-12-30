import B2InsideSpan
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


variable {g₀ : V.obj} {a₂ : localMove V δ W H κ ℓ θ R Y j Q}

theorem innerChild.atSupport (h : innerChild a₁ D B q T f g₀)
    (w : V.mem ℓ A) (v : V.mem μ ℓ) :
    V.sub a₁.I A ∧ NominalSpan V A T g₀ A ∧
      (V.mem μ (V.app g₀ κ) ↔ V.mem μ (V.app a₁.f κ)) := by
  have s : V.sub a₁.I A := by
    intro x b
    obtain ⟨n,l,p⟩ := h.line.2.2.2 _ b
    exact h.ground.lists.tuple l (fixedMapUp (a₁.before _ w) p)
  refine ⟨s,?_,?_⟩
  · intro y m
    rcases h.span _ m with d|⟨g,t,u,z,a,r,b⟩
    · exact .inl d
    exact .inr ⟨g,t,u,s _ z,a,r,b⟩
  have b := h.mem _ _ (h.support _ v) ((h.classes.holds h.ground.lists).1.2 _ h.critical).1
  rwa [h.low _ v,← h.reads _ h.critical] at b

theorem innerSurround.child (p : innerSurround V A Q) (m : V.mem A (V.app W δ))
    (s : localMove V δ W H κ ℓ θ R Y j Q) (k : V.mem κ Q) :
    ∃ D B q T f g, innerChild s D B q T f g := by
  obtain ⟨a,w⟩ := s.enlarge p.mem m p.outer.lists.trans
  obtain ⟨_,_,_,_,_,_,c⟩ := a.inner p.outer (a.before _ p.mem _ k)
  obtain ⟨D,B,q,f,g,h,_⟩ := c.child w p k
  exact ⟨D,B,q,_,f,g,h⟩

end IU13B2.Dyadic.InternalTree.Loom
