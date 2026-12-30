import B2DiagramDown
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



/-- The second hull, after there has been a putative failure in the first
    one.  All stages, the ordinal graph and the arrow diagram are collapsed
    simultaneously.  In particular the stage charts send the new ordinals
    back to precisely the given entries. -/
theorem fixedDrop.countable (d : fixedFrame V L I J U F)
    (r : fixedDrop V L I J U α) (params : List V.obj) :
    ∃ P A T f π R, frameCopy V L I J U F P A T f π R ∧
      (∀ x ∈ params, V.mem x A) ∧ V.mem α A ∧
      fixedFrame V (V.app f L) (V.app f I) (V.app f J) (V.app f U) (V.app f F) ∧
      fixedDrop V (V.app f L) (V.app f I) (V.app f J) (V.app f U) (V.app f α) ∧
      ∀ n, V.mem n V.omega → Count V (V.app (V.app f L) n) ∧
        Elementary V (V.app (V.app f L) n) (V.app L n) (V.app R n) ∧
        V.app (V.app R n) (V.app (V.app f α) n) = V.app α n := by
  obtain ⟨P,A,T,f,π,R,c,w⟩ := d.chartCopy (α :: V.sUnion U :: params)
  have a := w α (by simp)
  obtain ⟨p,v⟩ := c.collapseDrop a (w _ (by simp)) r
  exact ⟨_,_,_,_,_,_,c,fun x u => w _ (by simp [u]),a,c.placed.collapsed,p,
    fun n u => ⟨(c.elementary u).1,(c.elementary u).2,v n u⟩⟩


end IU13B2.Dyadic.InternalTree.Loom
