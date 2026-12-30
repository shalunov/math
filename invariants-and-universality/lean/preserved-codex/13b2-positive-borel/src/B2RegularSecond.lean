import B2RegularCountable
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



structure stageCollapse (V : ZFCModel.{0}) (L I J U F α β P A T f π R : V.obj) : Prop where
  original : stageDrop V L I J U α β
  copy : frameCopy V L I J U F P A T f π R
  height : V.mem β A
  descent : V.mem α A
  domain : V.mem (V.app f β) (V.app (V.app f L) V.empty)
  start : V.app π (V.app f β) = β
  diagram : fixedFrame V (V.app f L) (V.app f I) (V.app f J) (V.app f U) (V.app f F)
  drop : stageDrop V (V.app f L) (V.app f I) (V.app f J) (V.app f U) (V.app f α) (V.app f β)
  values : ∀ n, V.mem n V.omega → V.app (V.app R n) (V.app (V.app f α) n) = V.app α n

theorem stageDrop.collapse (d : stageDrop V L I J U α β) (s' : fixedFrame V L I J U F)
    (b : V.mem β (V.app L V.empty)) (params : List V.obj) :
    ∃ P A T f π R, stageCollapse V L I J U F α β P A T f π R ∧ ∀ x ∈ params, V.mem x A := by
  obtain ⟨P,A,T,f,π,R,c,w⟩ := s'.chartCopy (β :: α :: V.sUnion U :: params)
  have a := w α (by simp)
  have x := w β (by simp)
  obtain ⟨p,v,t⟩ := c.regularDrop a (w _ (by simp)) x b d
  refine ⟨_,_,_,_,_,_,⟨d,c,x,a,?_,v,c.placed.collapsed,p,t⟩,fun i y => w _ (by simp [y])⟩
  rw [c.placed.read V.laws.infinity.1.1]
  exact (c.placed.hull.c.reflects x (c.placed.nodes V.laws.infinity.1.1)).mpr b


end IU13B2.Dyadic.InternalTree.Loom
