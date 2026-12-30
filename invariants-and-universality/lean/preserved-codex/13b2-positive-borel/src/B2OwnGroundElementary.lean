import B2OwnGroundPoint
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


theorem markedIndiscernibles.elementary
    (e : Cross.Elementary N₀ V) (x : N₀.obj)
    (h : markedIndiscernibles V (e.j x)) : markedIndiscernibles N₀ x := by
  obtain ⟨J,h,q⟩ := h
  have u : sharpEMUniform (fun M s => ∃ w, sharpEMTailTest M (s 0) (J M (s 0) w)) :=
    sharpEMUniform.some (sharp_actual_em_uniform_tail_test h 1 0)
  obtain ⟨p,k⟩ := u
  exact ⟨J,h,(k N₀ (N₀.env x)).mp ((e.elementary p _).mpr ((k V _).mpr q))⟩

theorem everySetIndiscernibles.elementary (e : Cross.Elementary N₀ V)
    (h : everySetIndiscernibles V) : everySetIndiscernibles N₀ := by
  apply bounded.mpr
  intro B γ o b
  obtain ⟨p,q⟩ := sharpEMUniform.sub 0 1
  let s := push B (N₀.env γ)
  have t : V.sub (e.j B) (e.j γ) :=
    (q V _).mp ((e.elementary p s).mp ((q N₀ s).mpr b))
  exact markedIndiscernibles.elementary e B (bounded.mp h _ _ ((e.ord _).mp o) t)

theorem internalColumns.actual [Countable V.obj] (h : internalColumns V)
    (w : Woodin V δ) : spanRun V δ := by
  obtain ⟨G,z,k,l,P,L,T,D,φ,ψ,sys,u,G',g,p,j,m,t,b,_⟩ := prepared_run w h.tails
  let M := Cross.graph sys.iter.orderOn
  have : Countable (Ext z).obj := extension_countable (pres V) z
  exact actualRun.spans ⟨G,z,k,l,P,L,T,D,φ,ψ,sys,u,G',g,p,j,woodinCapacity p j,m,t,b,
    actualAlphabet.make p,actual_outcome sys k M g l b _⟩ h.spans

end IU13B2.Dyadic.InternalTree.Loom
