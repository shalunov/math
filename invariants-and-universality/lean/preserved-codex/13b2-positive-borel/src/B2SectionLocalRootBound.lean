import B2SectionLocalNoRank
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


def rootBound (V : ZFCModel.{0}) (L J β n z : V.obj) : Prop :=
  ∃ g Z, StageArrow V J V.empty n g ∧ V.mem Z (V.app L n) ∧
    stageLevel V (V.app L n) (V.app g β) Z ∧ V.mem z Z

theorem stagePreparation.rootBounded
    (s₃ : stagePreparation V L I J U F α β P A T f π R D Q i)
    (h : Inaccessible V κ) (v : levels V κ H) (x : V.app L V.empty = V.app H κ)
    (nw : V.mem n V.omega) (b : rootBound V L J β n z) : V.mem z (V.app D n) := by
  obtain ⟨g,Z,a,w,l,u⟩ := b
  have d := s₃.collapsed.copy.placed.tree
  have r := s₃.collapsed.original.1.2.1 _ nw
  obtain ⟨C,_,_,_,b₀,q⟩ := d.towers h v x nw _ r.1 r.2
  have r₁ := s₃.full.2 _ nw
  have e₁ := b₀ _ r₁.1 r₁.2.1
  have e₂ := q _ ((s₃.collapsed.original.2 _ nw).2 _ a) _ w l
  rw [← e₁] at e₂
  exact r₁.2.2 _ e₂ _ u

theorem widthGuard.smaller (r : widthGuard V Y V.omega ℓ)
    (d : V.sub X Y) : widthGuard V X V.omega ℓ :=
  ⟨r.1,fun _ a => ⟨fun _ u => (r.2 _ a).1 _ (d _ u),
    fun _ y p _ u => (r.2 _ a).2 _ (d _ y) p _ (d _ u)⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
