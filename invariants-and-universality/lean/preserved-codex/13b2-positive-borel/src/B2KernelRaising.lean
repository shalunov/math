import B2KernelLink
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



def functionLink (V : ZFCModel.{0}) (A p x y : V.obj) :=
  V.mem x A ∧ V.app p x = y

theorem subtreeRoster.bound (u : subtreeRoster V A I K E W) (i : V.mem x W) :
    transportBound V A x := by
  obtain ⟨_,_,_,_,rfl,_,_,_,_,_,t⟩ := u.entry i
  intro f s' e k z h
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) e
  exact (pair_domain t h).2

theorem subtreeRoster.align (u : subtreeRoster V A I K E W)
    (u' : subtreeRoster V (V.app H η) I K E L) (h : Inaccessible V η)
    (v : levels V η H) (k₀ : V.mem K (V.app H η)) (d : V.Map p A (V.app H η))
    (x₀ : V.mem x W) (l : transportBound V B x) :
    ∃ y, V.mem y L ∧ alignedCode V (functionLink V B p) x y := by
  obtain ⟨f,s',D,C,rfl,_,j',e,z,a,m⟩ := u.entry x₀
  obtain ⟨g,t,q⟩ := transportGraph.total d m
  have low := returnClosed.rank h v k₀ (V.pair D g) D
    ((V.laws.pair_spec _ _ _).mpr (.inl rfl)) a _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl)) t
  refine ⟨_,(u'.2 _ low _ j').mpr ⟨_,_,e,z,a,t⟩,_,_,_,rfl,rfl,?_,?_⟩
  · intro i r w
    have b := (d.2 _ (pair_domain m w).2).2
    exact ⟨_,(q _ _).mpr ⟨_,w,b⟩,l _ _ rfl _ _ w,rfl⟩
  intro i y w
  obtain ⟨r,c,b⟩ := (q _ _).mp w
  exact ⟨_,c,l _ _ rfl _ _ c,map_at d b⟩


end IU13B2.Dyadic.InternalTree.Loom
