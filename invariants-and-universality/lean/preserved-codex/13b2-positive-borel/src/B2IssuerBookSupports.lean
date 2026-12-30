import B2IssuerBookWidths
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
theorem nodeIssuers.supports :
    ∃ W, stageSegments V L U D W ∧ risingStock V W := by
  obtain ⟨_,d⟩ := h₁.1
  obtain ⟨Y,r⟩ := V.relate V.omega (V.sUnion U) (push L (V.env D))
    (fun s => ∃ X a, V.atPair (s 2) (s 0) X ∧ V.atPair (s 3) (s 0) a ∧
      V.mem (s 1) X ∧ stageLevel V X a (s 1) ∧ V.isTrans (s 1))
    (by unfold stageLevel rowLevels IU16410.Sets.isTrans; sets16410)
  change V.Rel V.omega (V.sUnion U) Y (fun i y => ∃ X a, V.atPair L i X ∧ V.atPair D i a ∧
    V.mem y X ∧ stageLevel V X a y ∧ V.isTrans y) at r
  obtain ⟨W,w,e⟩ := select r (by
    intro n nw
    obtain ⟨o,m,_⟩ := h₁.level p₀ nw
    obtain ⟨a,b,c,x,_⟩ := tw _ nw _ m o
    exact ⟨_,(V.laws.union_spec _ _).mpr ⟨_,(p₀.levels.2 _ nw).1,b⟩,
      _,_,(p₀.levels.2 _ nw).2,(d.2 _ nw).2,b,c,x⟩)
  have seg : stageSegments V L U D W := by
    refine ⟨w,fun i iw => ?_⟩
    obtain ⟨_,_,u,v,h⟩ := e _ iw
    rwa [map_at p₀.levels u,map_at d v]
  refine ⟨W,seg,risingStock.fromSteps w ?_⟩
  intro i iw
  have sw := V.laws.infinity.1.2 _ iw
  obtain ⟨o,m,E,a,b,c,g⟩ := h₁.level p₀ iw
  obtain ⟨o',m',_⟩ := h₁.level p₀ sw
  obtain ⟨A,_,_,_,uniq,_⟩ := tw _ iw _ m o
  obtain ⟨B,_,_,t,un,lt⟩ := tw _ sw _ m' o'
  have r₁ := seg.2 _ iw
  have r₂ := seg.2 _ sw
  rw [uniq _ r₁.1 r₁.2.1,← uniq _ a b,un _ r₂.1 r₂.2.1]
  exact t _ (lt _ (h₁.2.1 _ iw) _ c g)

end IU13B2.Dyadic.InternalTree.Loom
