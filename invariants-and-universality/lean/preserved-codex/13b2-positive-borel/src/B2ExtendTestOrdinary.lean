import B2ExtendTestAssert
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


variable {C₁ C₂ D₁ D₂ : (Nat → V.obj) → Prop}

theorem slotTest.all (a : slotTest V X Y C₁ C₂) :
    slotTest V X Y (fun s => ∀ x, V.mem x X → C₁ (push x s))
      (fun s => ∀ x, V.mem x Y → C₂ (push x s)) :=
  a.neg.some.neg.congr (by intros; simp) (by intros; simp)

theorem slotTest.and (a : slotTest V X Y C₁ C₂) (b : slotTest V X Y D₁ D₂) :
    slotTest V X Y (fun s => C₁ s ∧ D₁ s) (fun s => C₂ s ∧ D₂ s) :=
  (a.imp b.neg).neg.congr (by intros; tauto) (by intros; tauto)

theorem slotTest.formula (V : ZFCModel.{0}) (X Y : V.obj) (φ : Formula) :
    slotTest V X Y (innerTruth V X φ) (innerTruth V Y φ) := by
  induction φ with
  | bot =>
    refine ⟨0,fun _ _ _ _ c r w _ => (c.neg (c.atomic (w 0) (w 0) true)).congr ?_ ?_⟩ <;>
      intros <;> simp [innerTruth,sharpClassSat,testAt]
  | eq i j => exact ⟨0,fun _ _ _ _ c r w _ => c.atomic (w i) (w j) true⟩
  | mem i j => exact ⟨0,fun _ _ _ _ c r w _ => c.atomic (w i) (w j) false⟩
  | imp _ _ ih jh => exact ih.imp jh
  | all _ ih => exact ih.all

theorem relativeTicket.slots {C : Pred V} (h : relativeTicket V C)
    (a : V.isTrans X) (b : V.isTrans Y) :
    slotTest V X Y (C X) (C Y) := by
  obtain ⟨φ,z⟩ := h
  exact (slotTest.formula V X Y φ).congr (z _ a) (z _ b)

end IU13B2.Dyadic.InternalTree.Loom
