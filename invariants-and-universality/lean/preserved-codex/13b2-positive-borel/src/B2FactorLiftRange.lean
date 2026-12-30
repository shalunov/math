import B2FactorLiftSelector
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


variable {g₀ g₁ g₂ C C' P' p' h₀ h₁ N₁ N₂ E₀ F₀ S₀ : V.obj}
variable (y₀ : pairedLift V η H σ H' A B X T f I K Z P E F W p ℓ e N₁ N₂ T' W' p' ℓ')

theorem elementarySection (a : Elementary V A Y π)
    (d : Elementary V T Y j) (r : ∀ x, V.mem x A → ∃ y, V.mem y T ∧ V.app j y = V.app π x) :
    ∃ i, Elementary V A T i ∧ ∀ x, V.mem x A → V.app j (V.app i x) = V.app π x := by
  obtain ⟨D,h⟩ := V.relate A T (push j (V.env π))
    (fun s => ∃ z, V.atPair (s 2) (s 1) z ∧ V.atPair (s 3) (s 0) z) (by sets16410)
  change V.Rel A T D (fun x y => ∃ z, V.atPair j y z ∧ V.atPair π x z) at h
  obtain ⟨i,m,t⟩ := select h (by
    intro x z
    obtain ⟨y,w,e⟩ := r _ z
    exact ⟨_,w,_,(d.1.2 _ w).2,by rw [e]; exact (a.1.2 _ z).2⟩)
  have e x (w : V.mem x A) : V.app j (V.app i x) = V.app π x := by
    obtain ⟨_,q,p⟩ := t _ w
    exact (map_at d.1 q).trans (map_at a.1 p).symm
  exact ⟨i,wideCancel a d m e,e⟩

variable {M₁ M₂ M₃ : V.obj}
include y₀ in
theorem pairedLift.ascend (h : liftedValues V X T T' I K f p e p' j)
    (d : entryPick V T' (V.app e I) W' p' R)
    (l : chartHull V M₁ M₂ M₃ β) (w : chartOn V β T' π)
    (ta : V.mem T' M₂) (ra : V.mem R M₂)
    (v : ∀ z, V.mem z M₂ → V.mem z (V.app e I) → carried V N₁ e β u z) :
    ∃ i, Elementary V (V.app β T') T i ∧
      ∀ x, V.mem x (V.app β T') → V.app j (V.app i x) = V.app π x := by
  have a := w.elementary l ta
  apply elementarySection a (y₀.elementary h)
  intro x z
  have b := (a.1.2 _ z).1
  have t := v _ (l.entry d.1 ra (w.lands l z).1 b) (d.1.2 _ b).1
  exact y₀.liftValue h d b t.1 t.2

end IU13B2.Dyadic.InternalTree.Loom
