import B2OwnPlayDrivers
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


theorem boardSub (ι : Inclusion V N₀) (s : V.sub x n) : N₀.sub (ι.j x) (ι.j n) := by
  intro i w
  obtain ⟨u,v,rfl⟩ := (ι.members _ _).mp w
  exact (ι.mem _ _).mpr (s _ v)

theorem inkStep.lift (ι : Inclusion V N₀) (i : inkStep V n x x₁) :
    inkStep N₀ (ι.j n) (ι.j x) (ι.j x₁) := by
  refine ⟨?_,ι.succ n ▸ boardSub ι i.2⟩
  intro u w
  obtain ⟨v,g,rfl⟩ := (ι.members _ _).mp w
  rw [ι.mem,ι.mem,i.1 v g]

theorem boardCore.lift (ι : Inclusion V N₀) (s : boardCore V P G₁ n x y M₁ J) :
    boardCore N₀ (ι.j P) (ι.j G₁) (ι.j n) (ι.j x) (ι.j y) (ι.j M₁) (ι.j J) := by
  have v := (ι.mem _ _).mpr s.valid
  rw [boardPoint.lift,ι.zero] at v
  exact ⟨v,ι.natural ▸ (ι.mem _ _).mpr s.time,boardSub ι s.first,boardSub ι s.second,
    lift_map ι s.issues,lift_map ι s.answers⟩

theorem boardNext.lift (ι : Inclusion V N₀) (n x y M₁ J m r : V.obj) :
    ι.j (boardNext V n x y M₁ J m r) =
      boardNext N₀ (ι.j n) (ι.j x) (ι.j y) (ι.j M₁) (ι.j J) (ι.j m) (ι.j r) := by
  simp only [boardNext,boardPoint.lift,ι.succ,ι.zero,recordAdd.lift]

end IU13B2.Dyadic.InternalTree.Loom
