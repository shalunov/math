import B2SubtreeWider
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


/-- Retain the incoming first move and its actual higher child on the
    first target. Extend both issuers to one rank above the two tables,
    then move the higher table by the first move at that rank. -/
def subtreePacket (G : SharpEMDecoder V) (a : actualAlphabet V δ)
    (d c X ξ τ W A j i K L Q θ m κ μ Y Z : V.obj) (x y II JJ : a.ext.obj)
    (e : a.ext.obj) (m' κ' : V.obj) :=
  mountedChild G a d c X ξ τ W A j i K L Q θ m κ μ Y Z x y II JJ e m' κ' ∧
  ∃ u v f N' β' μ' Y' Z' w,
    entryBack a.emb ξ X x y (a.emb.j (V.succ V.empty)) w (V.succ V.empty) u v f ∧
    settledLetter G a d c X τ W A j i K L Q θ f (V.succ V.empty) V.empty u v m' κ' N' β' μ' Y' Z' e ∧
    (∀ b, ¬rivalOccurrence V ξ j K L f m' (V.succ V.empty) κ' b) ∧
    ∃ η F ℓ R M g F' ℓ' R' M' g' σ ρ,
    ∃ r : localMove V δ a.H Z κ ℓ θ R M g (V.app a.H η),
    ∃ s : localMove V δ a.H Z' κ' ℓ' θ R' M' g' r.T,
    ∃ t : localMove V δ a.H Z κ ℓ θ R M g (V.app a.H σ),
    ∃ z : localMove V δ a.H Z' κ' ℓ' θ R' M' g' (V.app a.H σ),
    ∃ p : localMove V δ a.H Z κ ℓ θ R M g (V.app a.H ρ),
      Inaccessible V σ ∧ Inaccessible V ρ ∧ V.mem ℓ κ' ∧ V.mem ℓ' σ ∧
      V.mem σ ρ ∧ V.mem ρ δ ∧ V.mem η σ ∧
      shiftMount a Q m κ μ Y Z θ (V.app a.H η) ℓ R M g F r ∧
      shiftMount a Q m' κ' μ' Y' Z' θ r.T ℓ' R' M' g' F' s ∧
      fixedSlice t r ∧ fixedSlice z s ∧
      shiftMount a Q m κ μ Y Z θ (V.app a.H σ) ℓ R M g F t ∧
      shiftMount a Q m' κ' μ' Y' Z' θ (V.app a.H σ) ℓ' R' M' g' F' z ∧
      subtreeCarried t z (V.app a.H ρ) p ∧
      V.mem (V.app t.f μ') (V.app (V.app p.f z.f) (V.app t.f κ')) ∧
      V.mem ℓ (V.app t.f κ') ∧
      ¬seedClosed V κ' r.T

end IU13B2.Dyadic.InternalTree.Loom
