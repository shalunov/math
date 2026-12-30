import B2ShiftPlanLabels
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


theorem finite_parameters_above (V : ZFCModel.{0}) (params : List V.obj)
    {β : V.obj} (o : V.Ordinal β) :
    ∃ θ R, V.Ordinal θ ∧ V.mem β θ ∧ levels V θ R ∧ ∀ x ∈ params, V.mem x (V.app R θ) := by
  induction params with
  | nil =>
    obtain ⟨θ,R,a,b,c,_⟩ := contains_issued_parameter o V.empty
    exact ⟨θ,R,a,b,c,by simp⟩
  | cons x xs ih =>
    obtain ⟨θ,R,a,b,c,l⟩ := ih
    obtain ⟨α,Y,i,j,k,u⟩ := contains_issued_parameter a x
    refine ⟨_,_,i,i.1 _ j _ b,k,?_⟩
    intro y m
    rcases List.mem_cons.mp m with rfl|m
    · exact u
    apply k.mono i (at_top _ _) j
    rw [k.agree c i (below_top j) (at_top _ _)]
    exact l _ m

theorem axisPacket.contains (p₀ : axisPacket (levyPresentation V δ) R π κ γ ξ T U P Q)
    (a : actualAlphabet V δ) (w : Woodin V δ) (params : List V.obj) :
    ∃ χ H K Y η, axisHeights V δ ξ χ H K Y η ∧
      ∀ b ∈ params, V.mem b (V.app H χ) ∧ (V.Ordinal b → V.mem b η) := by
  have t := p₀.heightAbove a w.1.1.1
  obtain ⟨θ,R,o,v,m,l⟩ := finite_parameters_above V params p₀.outer.height
  obtain ⟨K,Y,η,h,i⟩ := regularRoom.above o (o.1 _ v _ (p₀.outer.height.1 _ t _ w.1.2.1))
  obtain ⟨χ,c,b,u,g⟩ := scaleClosure.above h.rank.ord h.rank.infinite
  obtain ⟨H,k⟩ := levels.exists_of_ordinal c.1.1
  have e := ord_mem h.rank.ord h.lower
  refine ⟨_,_,_,_,_,⟨w,t,e.1 _ i _ v,h,b,c,k,u,g⟩,?_⟩
  intro y j
  have d := c.1.1.1 _ (c.1.1.1 _ b _ h.lower) _ i
  refine ⟨k.mono c.1.1 (at_top _ _) d _ ?_,fun y₁ =>
    e.1 _ i _ (ordinal_in_actual_rank o m (at_top _ _) y₁ (l _ j))⟩
  rw [k.agree m c.1.1 (below_top d) (at_top _ _)]
  exact l _ j

end IU13B2.Dyadic.InternalTree.Loom
