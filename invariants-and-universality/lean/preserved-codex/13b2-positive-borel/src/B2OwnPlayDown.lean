import B2OwnPlayUp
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
variable {M₁ M₂ J₁ J₂ T₁ T₂ k₁ k₂ x₁ y₁ z₁ z₂ X₁ X₂ o₀ o₁ o₂ : V.obj}


theorem legalLetter.downward (ι : Inclusion V N₀)
    (s : legalLetter N₀ (ι.j δ) N₀.empty (ι.j S₁) (ι.j S₂) (ι.j x) (ι.j y) (ι.j M₁)
      (ι.j J) (ι.j k) (ι.j m)) :
    legalLetter V δ V.empty S₁ S₂ x y M₁ J k m := by
  obtain ⟨_,_,_,_,_,t,w,c⟩ := s
  obtain ⟨μ,p,l,v,N,rfl,rfl,rfl,rfl,rfl⟩ := boardInclusion.tag ι t
  refine ⟨_,_,_,_,_,(moveTag.lift ι).mp t,(ι.mem _ _).mp w,?_⟩
  rcases c with ⟨q,u⟩|⟨n,u,r,b,z,g,h,a,e,i,j,⟨_,_,_,_,y',o⟩,s⟩
  · exact .inl ⟨(ι.mem _ _).mp q,ι.inj _ _ (u.trans ι.zero.symm)⟩
  obtain ⟨k',v',rfl⟩ := (ι.members _ _).mp g
  obtain ⟨d,_,f,_⟩ := boardInclusion.graph ι s
  obtain ⟨r,u,rfl,rfl⟩ := boardInclusion.pair ι f
  obtain ⟨_,b,_,rfl⟩ := boardInclusion.graph ι j
  obtain ⟨_,_,_,_,_,rfl,rfl,_,rfl,rfl⟩ := boardInclusion.tag ι y'
  refine .inr ⟨_,_,_,_,(ι.mem _ _).mp z,v',ι.inj _ _ (h.trans (ι.succ k').symm),
    (boardInclusion.bits ι).mp a,(boardInclusion.bits ι).mp e,(ι.graph _ _ _).mp i,
    (ι.graph _ _ _).mp j,⟨_,_,_,_,(moveTag.lift ι).mp y',(boardInclusion.bits ι).mp o⟩,?_⟩
  rwa [←ι.ordered,ι.graph] at s

end IU13B2.Dyadic.InternalTree.Loom
