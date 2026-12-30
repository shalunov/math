import B2OwnMenuOption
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


variable {D₀ D₁ S₁ S₂ : V.obj}

theorem letterMenu.options (h : letterMenu G a₀ c q Z₀ ρ K L j S₁ S₂)
    (z : ampleCarrier V δ a₀.H D) (a : V.isTrans D) (kd : V.mem K D) (ld : V.mem L D) :
    optionRule V D (readKit G) δ ρ K L c q Z₀ S₂ := by
  rintro _ m t r _ u _ rfl
  obtain ⟨_,_,ma,μ,Y,ν,N,p,n,v,f,w,α,r₀,up,pw,nw,word,sub,old,tag⟩ := (h.later _ _ _).mp t
  have split {x y} := @sharp_ambient_ordered_mem_fields V _ x y a
  have md := z.contains _ ma
  have pr := word.proposal z a nw rfl md
  obtain ⟨b₁,_,b₂,_,b₃,v₃,e₁,e₂,e₃,e₄⟩ := pr.1
  have nd := (split (e₂ ▸ (split (e₁ ▸ md : V.mem (V.ordered ν b₁) D)).2 :
    V.mem (V.ordered b₂ N) D)).2
  have vd := (split (e₄ ▸ v₃ :
    V.mem (V.ordered (V.succ n) v) D)).2
  have x := split (a _ ld _ old)
  have y := split (a _ kd _ tag)
  have yd := (split (r₀ ▸ (split x.1).2 : V.mem (V.ordered μ Y) D)).2
  exact ⟨ν,word.2.2.1,word.2.1,μ,up,Y,yd,r₀,p,pw,_,V.laws.infinity.1.2 _ nw,n,nw,
    v,vd,N,nd,pr,word.2.2.2.1,f,(split x.1).1,w,(split y.1).1,α,x.2,
    _,x.1,_,y.1,sub,rfl,rfl,old,tag⟩

end IU13B2.Dyadic.InternalTree.Loom
