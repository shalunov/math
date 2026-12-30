import B2UpperRowsEnvelopes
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


theorem carrierRows.align (h : carrierRows V X K)
    (u : subtreeRoster V A I K E W) (a : subtreeRoster V X I K E L)
    (d : V.Map p A X) (x₀ : V.mem x W) :
    ∃ y, V.mem y L ∧ alignedCode V (functionLink V A p) x y := by
  obtain ⟨f,s',D,C,rfl,_,j',e,z,b,m⟩ := u.entry x₀
  obtain ⟨g,t,q⟩ := transportGraph.total d m
  refine ⟨_,(a.2 _ (h.rows b t) _ j').mpr ⟨_,_,e,z,b,t⟩,_,_,_,rfl,rfl,?_,?_⟩
  · intro i r w
    have l := (pair_domain m w).2
    exact ⟨_,(q _ _).mpr ⟨_,w,(d.2 _ l).2⟩,l,rfl⟩
  intro i y w
  obtain ⟨r,c,v⟩ := (q _ _).mp w
  exact ⟨_,c,(pair_domain m c).2,map_at d v⟩

end IU13B2.Dyadic.InternalTree.Loom
