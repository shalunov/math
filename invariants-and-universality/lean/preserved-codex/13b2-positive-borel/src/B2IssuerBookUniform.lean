import B2IssuerBookSupports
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


variable {C J₁ O₁ U₁ F₁ ω₁ ζ : V.obj}

variable (h₁ : nodeIssuers V L I J D) (p₀ : fixedFrame V L I J U F)
variable (tw : ∀ n, V.mem n V.omega → stageTower V (V.app L n))

include h₁ p₀ tw in
theorem nodeIssuers.uniform :
    ∃ W G₁, stageSegments V L U D W ∧ risingStock V W ∧ Count V G₁ ∧ issuedEdges V L I J W G₁ := by
  obtain ⟨W,g,t⟩ := h₁.supports p₀ tw
  suffices localIssuers V L I J W by
    obtain ⟨A,u,v⟩ := p₀.uniformIssuers this
    exact ⟨W,A,g,t,u,v⟩
  intro k m j kw mw b q
  obtain ⟨C,B,N,μ,J₁,K,η,E,w,v⟩ := h₁.2.2 _ _ _ kw mw b q
  have bound {x n} (i : V.mem n V.omega) (a : V.mem x (V.app L n)) :=
    (V.laws.union_spec _ _).mpr ⟨_,(p₀.levels.2 _ i).1,a⟩
  obtain ⟨x,y⟩ := w.early
  obtain ⟨d,e,r,s⟩ := w.late
  obtain ⟨o,u,l,c⟩ := w.cap
  refine ⟨V.sUnion U,C,B,N,μ,V.app D m,J₁,K,η,E,
    ⟨w.core,⟨bound kw x,bound mw d,bound mw e,bound kw (p₀.diagram.ranks _ kw _ x _ w.core.critical),
      bound mw r,bound mw s,bound kw (p₀.diagram.ranks _ kw _ x _ w.core.domain),bound kw y⟩,
      w.early,w.late,o,u,l,c,?_,w.image,w.graph,w.span⟩,w.large.1,w.large.2,w.old,w.new,?_⟩
  · intro Z p z
    obtain ⟨oa,ma,_⟩ := h₁.level p₀ kw
    obtain ⟨A,_,_,ta,a,pr⟩ := tw _ kw _ ma oa
    have i := g.2 _ kw
    rw [← map_at g.1 z,a _ i.1 i.2.1]
    exact ⟨pr _ (v p) _ x l,ta⟩
  obtain ⟨A,_,_,_,a,_⟩ := tw _ mw _ r w.large.1
  have i := g.2 _ mw
  have y₀ := (g.1.2 _ mw).2
  rwa [a _ i.1 i.2.1,← a _ w.old.1 w.old.2] at y₀

end IU13B2.Dyadic.InternalTree.Loom
