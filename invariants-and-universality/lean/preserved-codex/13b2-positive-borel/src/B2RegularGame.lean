import B2RegularSecond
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



def regularFailure (V : ZFCModel.{0}) (L I J U F D W β : V.obj) (params : List V.obj) :=
  ∃ Z θ r α, fixedMeasure V (V.app L V.empty) D Z θ r ∧
    (∀ k b, V.mem k V.omega → StageArrow V J V.empty k b →
      V.mem (V.app W k) (V.app b D) ∧ V.app α k = V.app (V.app b r) (V.app W k)) ∧
    ∃ P A T f π R, stageCollapse V L I J U F α β P A T f π R ∧ ∀ x ∈ params, V.mem x A

theorem fixedFrame.regularGame (d : fixedFrame V L I J U F)
    (h : Inaccessible V κ) (v : IU13B1.Large.levels V κ H) (x : V.app L V.empty = V.app H κ)
    (a : Inaccessible V η) (m : V.mem η κ) (b : V.mem β κ)
    (params : List V.obj) :
    ∃ req W, frameRequest V L I J U F (V.app H η) params req W ∧
      req.target = V.app H η ∧
      (((∃ σ, copyGameBranch V req.attempts req.edges σ) ∧
          OriginalGoodAttemptLimit V req.stages req.order req.root req.target) ∨
        regularFailure V L I J U F req.attempts W β params) := by
  obtain ⟨req,W,c,t,z⟩ := d.frameGame h v x a m params
  refine ⟨req,W,c,t,?_⟩
  rcases z with win|⟨Z,θ,r,α,p,_,_⟩
  · exact .inl win
  obtain ⟨L',J',P,A,T,f,π,R,E,y,_,o,_,q,e,w,i⟩ := c.source
  obtain ⟨i,_,j,_,_,g,_,tree,_⟩ := i
  rw [i,j,g] at tree
  obtain ⟨H',l⟩ := v.restrict h.1.1 m
  have base : chartBase V (V.app L' V.empty) :=
    (y.trans (v.agree l h.1.1 (below_top m) (at_top _ _))).symm ▸ chartBase.rank a l
  obtain ⟨χ,μ,γ,u,r',val⟩ := o.raiseDrop w q e base p tree h v x b
  have l' : V.mem β (V.app L V.empty) := by rw [x]; exact v.ordinals h.1.1 (at_top _ _) _ b
  exact .inr ⟨_,_,_,_,u,val,r'.collapse d l' params⟩


end IU13B2.Dyadic.InternalTree.Loom
