import B2OwnPlayDual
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


theorem boardAdvance.lift (ι : Inclusion V N₀) (v : boardAdvance V a o₀ o₁ o₂ f u m b) :
    boardAdvance N₀ (ι.j a) (ι.j o₀) (ι.j o₁) (ι.j o₂) (ι.j f) (ι.j u) (ι.j m) (ι.j b) := by
  obtain ⟨n,x,y,M₁,J,_,J₂,x₁,y₁,_,_,_,rfl,rfl,rfl,t,rfl,rfl,r,rfl⟩ := v
  have e := (boardPairLift ι).mpr t
  simp only [boardPoint.lift,recordAdd.lift] at e
  simp only [boardPoint.lift,recordAdd.lift,ι.succ]
  refine ⟨_,_,_,_,_,_,_,_,_,_,_,_,rfl,rfl,rfl,e,rfl,rfl,?_,rfl⟩
  rcases r with ⟨rfl,rfl⟩|⟨s,w⟩
  · exact .inl ⟨rfl,rfl⟩
  have h := V.laws.ext y₁ (V.adjoin y n) fun b => (w b).trans (V.adjoin_iff _ _ _).symm
  right
  rw [h,boardAdjoin]
  exact ⟨fun eq => s (ι.inj _ _ eq),fun _ => N₀.adjoin_iff _ _ _⟩

theorem boardZero.lift (ι : Inclusion V N₀) (v : boardZero V f u m b) :
    boardZero N₀ (ι.j f) (ι.j u) (ι.j m) (ι.j b) := by
  unfold boardZero at *
  simpa only [ι.succ,ι.zero] using v.lift ι

theorem boardOne.lift (ι : Inclusion V N₀) (v : boardOne V f u m b) :
    boardOne N₀ (ι.j f) (ι.j u) (ι.j m) (ι.j b) := by
  unfold boardOne at *
  simpa only [ι.succ,ι.zero] using v.lift ι

end IU13B2.Dyadic.InternalTree.Loom
