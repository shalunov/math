import B2OwnPathVisible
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


variable {J₁ U₁ E₁ C₁ R₁ F₁ A₁ L₀ L₁ D₀ D₁ E₀ W₀ R₀ : V.obj}
variable {a₂ : issuedArena G a₀ ξ}

variable {M₁ M₂ J₂ x₁ y₁ X₁ X₂ O₁ O₂ R₂ : V.obj}
variable {s₁ : arenaSetup a₂ D i J K F A f}

variable {p₂ k₂ u₂ v₂ N₂ m₂ B₂ R₄ H₂ g₁ g₂ j₂ C₂ E₂ W₂ W₃ : V.obj}

theorem pathNow.chooseStep (h : pathNow a₂ D J X j θ n x y M₁ J₁ R)
    (s₁ : arenaSetup a₂ D i J K F A f) :
    ∃ m ν p ℓ v N, V.mem m (V.app j (V.app a₀.H δ)) ∧
      policyIssue V (V.app j f) n x y M₁ J₁ m ∧ moveTag V m ν p ℓ v N ∧ V.sub ℓ n ∧
      V.mem ℓ V.omega ∧ ∃ B k g w w' e E X₂ j₂ μ Y,
        chosenStep a₂ D X j θ n x y R m ν p ℓ B k g w w' e E X₂ j₂ μ Y := by
  obtain ⟨m,ν,p,ℓ,v,N,b,q,t,gt,l⟩ := h.pick s₁
  refine ⟨m,ν,p,ℓ,v,N,b,q,t,h.visible s₁ b q t,?_⟩
  rcases l with l|⟨B₀,k₀,g₀,w₀,t₀,μ₀,Y₀,u,v₀,pn,r,tw,s₀,tx,ty,z,h₀,α,N',t'⟩
  · obtain ⟨_,rfl,_,w,μ,Y,X₂,E,j₂,a,c,s,v₂,r,i₀,h₀,g⟩ :=
      s₁.data.startFromList h.cut a₂.menu s₁.menuFirst l t gt
    exact ⟨V.laws.infinity.1.1,X,j,V.empty,w,w,E,E,X₂,j₂,μ,Y,
      a,c,.inl ⟨rfl,rfl,rfl,rfl,rfl⟩,s.mapGuard (fun _ _ u => (u rfl).elim),v₂,r,i₀,h₀,g⟩
  obtain ⟨_,_,_,e₀,_⟩ := t.inj t'
  rw [←e₀] at ty
  obtain ⟨_,_,_,w,B,e,k,g,w',μ,Y,X₂,E,j₂,a,_,c,up,step,back,cut,branch,path,sub,word,ans,held,save⟩ :=
    s₁.data.continueFromList h.cut a₂.menu s₁.menuNext h₀ z t gt
  have lw := s₀.symm ▸ V.laws.infinity.1.2 _ tw
  have tl : V.mem t₀ ℓ := s₀.symm ▸ at_top V t₀
  exact ⟨lw,B,k,g,w,w',e,E,X₂,j₂,μ,Y,a,up,
    .inr ⟨c,_,_,_,_,_,_,_,pn,r,tl,step,branch,sub,tx,ty,word⟩,back.mapGuard (fun _ l _ => l),
    cut,path,ans,held,save⟩

end IU13B2.Dyadic.InternalTree.Loom
