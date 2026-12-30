import B2StrictCopyComparison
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


theorem innerTruth.below (V : ZFCModel.{0}) (φ : Formula) (a : Nat) (r : Nat → Nat) :
    relativeTicket V (fun _ s => innerTruth V (s a) φ (s ∘ r)) := by
  unfold innerTruth
  induction φ generalizing a r with
  | bot => exact relativeTicket.bounded .bot (fun _ _ => by rw [SharpBoundedFormula.sat,sharpClassSat])
  | eq i j => exact relativeTicket.eq V (r i) (r j)
  | mem i j => exact relativeTicket.mem V (r i) (r j)
  | imp _ _ x y => exact (x a r).imp (y a r)
  | all _ h =>
    simp only [sharpClassSat]
    apply relativeTicket.inside
    apply (h (a+1) (push 0 (fun n => r n + 1))).congr
    intro _ s
    have q : s ∘ push 0 (fun n => r n + 1) = push (s 0) ((fun i => s (i+1)) ∘ r) := by
      funext n
      cases n <;> rfl
    rw [q]

theorem innerSat.below (V : ZFCModel.{0}) (φ : Formula) (a b c : Nat) :
    relativeTicket V (fun _ s => innerSat V (s a) φ (s b) (s c)) := by
  apply (innerTruth.below V φ a (push b (fun _ => c))).congr
  intro _ s
  have q : s ∘ push b (fun _ => c) = push (s b) (V.env (s c)) := by
    funext n
    cases n <;> rfl
  rw [q]; rfl

end IU13B2.Dyadic.InternalTree.Loom
