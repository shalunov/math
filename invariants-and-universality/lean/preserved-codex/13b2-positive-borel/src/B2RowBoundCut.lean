import B2RowBoundKept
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


theorem cutStep.keepsHigh {r : V.obj → Prop}
    (c : cutStep V X Q T i ℓ r) (u : ampleCarrier V δ L X) (s : stageTower V X)
    (d : V.mem ℓ δ) (z : V.mem δ X) (r₁ : ∀ x, r x → V.mem x δ) :
    V.app i δ = δ ∧ ∀ x, V.mem x δ → V.mem (V.app i x) δ := by
  obtain ⟨_,η,_,_,_,_,_,_,_,_,A,_,_,_,_,_,t,_,b,ax,y,x,o,g,_,e,_⟩ := c
  have ed := r₁ _ e
  have h := u.large
  have v := u.base
  have a := widthGuard.up h v o (v.ordinals h.1.1 (at_top _ _) _ ed) (g.narrow u.contains)
  obtain ⟨_,_,_,_,k,_⟩ := s _ y o
  have eq : A = V.app L η :=
    (k _ ax x).trans (k _ (u.contains _ (column_level v ed))
      (stageLevel.inLarger h v ed u.contains)).symm
  obtain ⟨H₁,v₁⟩ := v.restrict h.1.1 ed
  exact t.keepsHigh b a v₁ (eq.trans (v.agree v₁ h.1.1 (below_top ed) (at_top _ _))) u d z

end IU13B2.Dyadic.InternalTree.Loom
