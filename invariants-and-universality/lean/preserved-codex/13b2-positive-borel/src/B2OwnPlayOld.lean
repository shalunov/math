import B2OwnPlayVisible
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

variable {p' q' v' N' m' μ' : N₀.obj}

theorem boardInclusion.pair (ι : Inclusion V N₀) (e : ι.j z = N₀.ordered x' y') :
    ∃ x y, ι.j x = x' ∧ ι.j y = y' := by
  have m : N₀.mem (N₀.pair x' y') (ι.j z) := by
    rw [e]
    exact (N₀.laws.pair_spec _ _ _).mpr (.inr rfl)
  obtain ⟨r,_,t⟩ := (ι.members _ _).mp m
  have l : N₀.mem x' (ι.j r) := t.symm ▸ (N₀.laws.pair_spec x' y' x').mpr (.inl rfl)
  have k : N₀.mem y' (ι.j r) := t.symm ▸ (N₀.laws.pair_spec x' y' y').mpr (.inr rfl)
  obtain ⟨x,_,h⟩ := (ι.members _ _).mp l
  obtain ⟨y,_,w⟩ := (ι.members _ _).mp k
  exact ⟨x,y,h,w⟩

theorem boardInclusion.graph (ι : Inclusion V N₀) (s : N₀.atPair (ι.j R) x' y') :
    ∃ x y, ι.j x = x' ∧ ι.j y = y' := by
  obtain ⟨r,_,h⟩ := (ι.members R (N₀.ordered x' y')).mp s
  exact boardInclusion.pair ι h

theorem boardInclusion.tag (ι : Inclusion V N₀)
    (t : moveTag N₀ (ι.j m) μ' p' n' v' N') :
    ∃ μ p n v N, ι.j μ = μ' ∧ ι.j p = p' ∧ ι.j n = n' ∧ ι.j v = v' ∧ ι.j N = N' := by
  obtain ⟨a,b,z,t₀,h,k,l⟩ := moveTag.components.mp t
  obtain ⟨μ,_,rfl,rfl⟩ := boardInclusion.pair ι t₀
  obtain ⟨_,N,rfl,rfl⟩ := boardInclusion.pair ι h
  obtain ⟨p,_,rfl,rfl⟩ := boardInclusion.pair ι k
  obtain ⟨n,v,rfl,rfl⟩ := boardInclusion.pair ι l
  exact ⟨_,_,_,_,_,rfl,rfl,rfl,rfl,rfl⟩

end IU13B2.Dyadic.InternalTree.Loom
