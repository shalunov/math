import B2OwnMenuRaw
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



def childEntry (V : ZFCModel.{0}) (δ ρ H C c q Z₀ K L r u m : V.obj) :=
  ∃ μ Y ν N p n v f w α,
    r = V.ordered μ Y ∧ V.mem μ ν ∧ V.mem p V.omega ∧ V.mem n V.omega ∧
    writtenLetter V H C c q Z₀ δ ρ m ν N p (V.succ n) u v ∧
    V.sub f w ∧ V.atPair L (V.ordered f r) α ∧ V.atPair K (V.ordered w m) α

theorem nextEntry.test (a : actualAlphabet V δ) (G : SharpEMDecoder V) :
    nextEntry V V.omega δ ρ a.H G.C c q Z₀ (sharpTag V 0) (sharpTag V 1) (sharpTag V 2) K L (V.ordered r u) m ↔
    childEntry V δ ρ a.H G.C c q Z₀ K L r u m := by
  have map := a.levelsOk.1.choose_spec
  constructor
  · rintro ⟨r',u',μ,Y,ν,N,p,k,n,v,b,g,t,f,w,α,l,e,A,z,r₀,y,b₁,b₂,b₃,
      m₀,b₀,g₀,t₀,pw,nw,rfl,uk,vk,h,am,sub,read,kz,uz,vz,s,rfl,rfl,i,j⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj r₀
    rw [←map_at map am] at sub
    refine ⟨μ,Y,ν,N,p,n,v,f,w,α,y,b₁,pw,nw,⟨?_,b₂,b₃,h,uk,vk,sub,z,read,kz,uz,vz⟩,s,i,j⟩
    unfold moveTag
    rw [m₀,b₀,g₀,t₀]
  rintro ⟨μ,Y,ν,N,p,n,v,f,w,α,y,b₁,pw,nw,⟨m₀,b₂,b₃,h,uk,vk,sub,z,read,kz,uz,vz⟩,s,i,j⟩
  exact ⟨r,u,μ,Y,ν,N,p,_,n,v,_,_,_,f,w,α,_,_,_,z,rfl,y,b₁,b₂,b₃,m₀,rfl,rfl,rfl,pw,nw,
    rfl,uk,vk,h,(map.2 _ (below_top b₃)).2,sub,read,kz,uz,vz,s,rfl,rfl,i,j⟩

end IU13B2.Dyadic.InternalTree.Loom
