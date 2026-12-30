import B2PaddedFirst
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


theorem nestedPair.returned (g : nestedPair V X Q W ℓ β η μ w δ)
    (h : Inaccessible V σ) (v : levels V σ H) (e : X = V.app H σ)
    (s : levels V δ W) (a : V.Ordinal δ) (y : V.mem σ δ)
    (o : Inaccessible V η) (u : V.mem η σ) (l : V.mem η ℓ) (k : V.mem μ η)
    (z : Inaccessible V w) :
    ∃ Y j, V.mem Y (V.app W δ) ∧ V.mem j (V.app W δ) ∧
      cutStep V X Q Y j w (fun t => V.mem t ℓ) := by
  subst X
  obtain ⟨d,T,i,W',q,form,D,R',α,r₀,U,p,i',_,_,_,_,_,cu,ci,cj,_,
    e₁,e₂,_,_,_,C,cy,cu',cr,cs,_⟩ := g
  have t := form.2.2.2.2.1
  have b : lowCopy V (V.app W η) d.B d.f μ w d.I d.K d.Z d.P d.E d.F d.L d.q := form.2.2.2.1
  have n := stageLevel.rank h v u
  rw [← s.agree v a (below_top y) (below_top u)] at n
  have i₁ : ∀ x ∈ lowData (V := V) d.B d.f w d.I d.P d.E d.F d.L d.q, V.mem x Q := t
  exact ⟨U,i',cu,cj,μ,η,_,_,_,_,_,_,_,_,_,_,_,_,_,C,e₁,e₂,b.bridge,
    form.2.2.2.2.2,v.ordinals h.1.1 (at_top _ _) _ u,n,o.1.1,widthGuard.down o _,k,l,
    i₁ _ (by simp [lowData]),i₁ _ (by simp [lowData]),i₁ _ (by simp [lowData]),
    i₁ _ (by simp [lowData]),z.1.1,widthGuard.down z _,cy,cr,cu',cs⟩

end IU13B2.Dyadic.InternalTree.Loom
