import B2FactorLiftJoint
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


variable {s₁ : returnData V}
variable {N₁ N₂ M₁ M₂ M₃ p' : V.obj}
variable (s₂ : s₁.edge X A k w T' i' W' p') (o₁ : s₁.base A k w)
    (d₂ : (s₁.lower β u).edge X A k (lowered V β u w) T i W p)
    (o₂ : (s₁.lower β u).base A k (lowered V β u w))
    (rr₁ : rebase V N₁ N₂ e A) (rr₂ : ∀ z ∈ s₁.values w, carried V N₁ e β u z)
    (h : Inaccessible V η) (v₁ : levels V η H) (a₁' : A = V.app H η)
    (h' : Inaccessible V σ) (v' : levels V σ H') (x₀ : X = V.app H' σ)

include s₂ o₁ d₂ o₂ rr₁ rr₂ h v₁ a₁' h' v' x₀ in
theorem returnData.join :
    pairedLift V η H σ H' A (s₁.lower β u).B X T (s₁.lower β u).f (s₁.lower β u).I s₁.K
      s₁.Z (s₁.lower β u).P (s₁.lower β u).E (s₁.lower β u).F W p (lowered V β u w)
      e N₁ N₂ T' W' p' w := by
  have z := (s₁.lifts rr₂).2
  have q := s₂.fiber o₁ h v₁ a₁' h' v' x₀
  rw [← z] at q
  refine ⟨d₂.fiber o₂ h v₁ a₁' h' v' x₀,q,rr₁,?_,?_,?_⟩
  · exact (rr₂ s₁.B (by simp [values,lowData])).1
  · exact (rr₂ s₁.I (by simp [values,lowData])).1
  exact (rr₂ s₁.f (by simp [values,lowData])).1

def factorChart (V : ZFCModel.{0}) (T T' β π u B : V.obj) :=
  ∃ j g, Elementary V T T' j ∧ Elementary V (V.app β T') T g ∧
    (∀ x, V.mem x (V.app β T') → V.app j (V.app g x) = V.app π x) ∧
    ∀ x, V.mem x (V.app β B) → V.mem x (V.app β T') ∧ V.app g x = V.app u x

end IU13B2.Dyadic.InternalTree.Loom
