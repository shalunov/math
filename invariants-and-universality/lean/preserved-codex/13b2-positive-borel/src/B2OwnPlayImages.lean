import B2OwnBoardTotal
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


theorem boardPoint.lift (ι : Inclusion V N₀) (a n x y M₁ J : V.obj) :
    ι.j (boardPoint V a n x y M₁ J) =
      boardPoint N₀ (ι.j a) (ι.j n) (ι.j x) (ι.j y) (ι.j M₁) (ι.j J) := by
  simp only [boardPoint,ι.ordered]

theorem boardPairLift (ι : Inclusion V N₀) :
    N₀.atPair (ι.j Q) (ι.j m) (ι.j r) ↔ V.atPair Q m r := by
  change N₀.mem (N₀.ordered (ι.j m) (ι.j r)) (ι.j Q) ↔ _
  rw [←ι.ordered,ι.mem]
  exact Iff.rfl

theorem boardAdjoin (ι : Inclusion V N₀) (x n : V.obj) :
    ι.j (V.adjoin x n) = N₀.adjoin (ι.j x) (ι.j n) := by
  apply N₀.laws.ext
  intro t
  rw [N₀.adjoin_iff,ι.members,ι.members]
  constructor
  · rintro ⟨b,l,rfl⟩
    rcases (V.adjoin_iff _ _ _).mp l with e|rfl
    · exact .inl ⟨_,e,rfl⟩
    exact .inr rfl
  rintro (⟨_,l,rfl⟩|rfl)
  · exact ⟨_,(V.adjoin_iff _ _ _).mpr (.inl l),rfl⟩
  exact ⟨_,(V.adjoin_iff _ _ _).mpr (.inr rfl),rfl⟩

theorem recordAdd.lift (ι : Inclusion V N₀) (M₁ n x : V.obj) :
    ι.j (recordAdd V M₁ n x) = recordAdd N₀ (ι.j M₁) (ι.j n) (ι.j x) := by
  rw [recordAdd,boardAdjoin,ι.ordered]
  rfl

end IU13B2.Dyadic.InternalTree.Loom
