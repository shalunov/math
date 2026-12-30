import B2OwnMenuOpening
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
variable {X₁ j₁ i₁ B' f₁ p₂ k₂ n₂ u₂ v₂ N₂ m₂ : V.obj}

variable {X₂ W₂ T₂ E₂ f₂ j₂ k₃ f₃ μ₃ Y₃ w₃ : V.obj}
variable {Y₄ μ₄ k₄ B₄ f₄ ℓ₄ : V.obj}

theorem roundData.continueFromList (a : roundData G a₀ D κ c Z₂ q Z₀ G₁ W₁ Z₁ d X₁ ξ γ H A' j₁ i₁ τ W A₀ B₀ β B' K L Q)
    (p : storedCut V D T i δ a₀.H κ ρ)
    (h : letterMenu G a₀ c q Z₀ ρ K L j₁ S₁ S₂)
    (b : V.mem S₂ D)
    (prior : heldReply V D T δ a₀.H κ ρ L j₁ W₁ Z₁ θ X j f₁ μ Y ℓ)
    (hit : V.atPair (V.app i S₂) (V.ordered (V.ordered μ Y) u₂) m₂)
    (tag : moveTag V m₂ ν p₂ k₂ v₂ N₂) (gt : V.mem θ ν) :
    ∃ n, V.mem n V.omega ∧ k₂ = V.succ n ∧
    ∃ w B f k f₂ w₃ μ₃ Y₃ X₂ E₂ k₃,
      V.mem θ w ∧ V.mem ν w ∧ V.mem w w₃ ∧ V.mem (V.app E₂ ν) δ ∧
      widthStep V X T B f w (fun η => V.mem η ℓ) ∧
      widthStep V T B X₂ E₂ w₃ (fun η => V.mem η w) ∧
      storedCut V D X₂ k₃ δ a₀.H κ ρ ∧
      (∀ x, V.mem x D → V.app k x = V.app f (V.app j x)) ∧
      (∀ x, V.mem x D → V.app k₃ x = V.app E₂ (V.app i x)) ∧
      V.sub (V.app f f₁) f₂ ∧
      oddWord V B (V.app k X₁) (V.app k ξ) (V.app k K) (V.app k j₁) m₂ k₂ u₂ v₂ f₂ ∧
      V.atPair (V.app k₃ Q) (V.app E₂ m₂) (V.ordered μ₃ Y₃) ∧
      heldReply V D X₂ δ a₀.H κ ρ L j₁ W₁ Z₁ (V.app E₂ ν) B k f₂ μ₃ Y₃ w₃ ∧
      savesReplies V D T X₂ δ a₀.H κ ρ L j₁ W₁ Z₁ θ E₂ ν := by
  have t := p.path.target
  have split {x y} := @sharp_ambient_ordered_mem_fields V _ x y t
  have pair := (split (t _ (p.path.arrow.1.2 _ b).1 _ hit)).1
  obtain ⟨ν',nd,_,μ',up,Y',_,eq,p',_,_,_,n,w,_,_,_,_,pr,test,
    _,_,_,_,_,_,_,_,_,_,sub,rfl,rfl,old,mark⟩ :=
    a.options p h b _ _ hit _ prior.saved _ (split pair).2 rfl
  obtain ⟨rfl,rfl⟩ := ordered_inj eq
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := tag.inj pr.tag
  exact ⟨n,w,pr.2.2.1,a.child p prior gt nd pr old sub mark up test⟩

end IU13B2.Dyadic.InternalTree.Loom
