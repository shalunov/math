import B2OwnShiftLift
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



theorem delayedTree.image (u : delayedTree V ξ X Y) (ι : Inclusion V N₀) :
    delayedTree N₀ (ι.j ξ) (ι.j X) (ι.j Y) := by
  intro n a b f
  constructor
  · intro q
    obtain ⟨z,_,p⟩ := (ι.members _ _).mp q
    obtain ⟨n,r,rfl,e⟩ := boardInclusion.pair ι p
    obtain ⟨a,s,rfl,e₁⟩ := boardInclusion.pair ι e
    obtain ⟨b,f,rfl,rfl⟩ := boardInclusion.pair ι e₁
    obtain ⟨t,v,w,m,l⟩ := (u _ _ _ _).mp ((boardNode.lift ι).mp q)
    exact ⟨ι.natural ▸ (ι.mem _ _).mpr t,(rank_subset ι).mpr v,(rank_subset ι).mpr w,
      lift_map ι m,(oneLater.lift ι t).mpr l⟩
  rintro ⟨h,v,w,m,l⟩
  rw [←ι.natural] at h
  obtain ⟨n,t,rfl⟩ := (ι.members _ _).mp h
  obtain ⟨a,v₁,rfl⟩ := old_word ι t v
  obtain ⟨b,w₁,rfl⟩ := old_word ι t w
  obtain ⟨f,r,rfl⟩ := rank_old_map ι t m
  exact (boardNode.lift ι).mpr ((u _ _ _ _).mpr ⟨t,v₁,w₁,r,(oneLater.lift ι t).mp l⟩)

end IU13B2.Dyadic.InternalTree.Loom
