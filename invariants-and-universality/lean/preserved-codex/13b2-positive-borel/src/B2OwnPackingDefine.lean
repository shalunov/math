import B2OwnPackingTruth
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


theorem stackedTruth.definable (V : ZFCModel.{0}) (p : Formula) (i j : Nat) :
    V.D (fun s => stackedTruth V (s i) p (s j)) := by
  induction p generalizing i j with
  | bot => exact ⟨.bot,fun _ => Iff.rfl⟩
  | eq i' j' =>
    simp only [stackedTruth]
    apply ZFCModel.D.some
    apply ZFCModel.D.both <;> apply fieldAt.definable
  | mem i j =>
    simp only [stackedTruth]
    apply ZFCModel.D.some
    apply ZFCModel.D.some
    apply ZFCModel.D.both
    · apply fieldAt.definable
    apply ZFCModel.D.both
    · apply fieldAt.definable
    sets16410
  | imp p q ih jh =>
    simp only [stackedTruth]
    exact ZFCModel.D.imp (ih _ _) (jh _ _)
  | all p ih =>
    simp only [stackedTruth]
    apply ZFCModel.D.every
    apply ZFCModel.D.imp
    · sets16410
    apply ZFCModel.D.every
    apply ZFCModel.D.imp
    · sets16410
    apply ih

end IU13B2.Dyadic.InternalTree.Loom
