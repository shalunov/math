import B2RosterCopyEntries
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

variable {M₁ M₂ M₃ : V.obj}
variable (h : liftedValues V X T T' I K f p e p' j)
    (d₀ : entryPick V T' (V.app e I) W' p' R)
    (l : chartHull V M₁ M₂ M₃ β) (w₁ : chartOn V β T' π)
    (ta : V.mem T' M₂) (ra : V.mem R M₂)
    (v₁ : ∀ z, V.mem z M₂ → V.mem z (V.app e I) → carried V N₁ e β u z)
    (b₁ : returnCut V A k ℓ i I K E F W p B f L q)
    (ba : V.mem (V.app e B) M₂) (ax : V.mem A X) (ij : fiberConstants V X T K p i)
    (um : V.Map u C N₁) (inc : V.sub (V.app β (V.app e B)) C)
    (gm : Elementary V (V.app β T') T g₁)
    (sq : ∀ x, V.mem x (V.app β T') → V.app j (V.app g₁ x) = V.app π x)

include y₀ h d₀ l w₁ ta ra v₁ b₁ ba ax ij um inc gm sq in
theorem pairedLift.sectionMem (ux : V.mem u N₁)
    (small : omegaRosterClosed V (V.app e B)) (bt : V.mem (V.app e B) T') :
    V.mem g₁ T := by
  have m := y₀.supported h d₀ l w₁ ta ra v₁ b₁ ba ax ij um inc gm sq
  have r := y₀.near
  have ct := l.trans ta y₀.far.target
  have ca := l.trans ba y₀.far.base.target
  have ts : chartSmall V A := r.first.symm ▸ chartSmall.regular r.low.2.1 r.low.2.2.1 r.col
  have nt : V.mem B T := by rw [b₁.image]; exact (ij.1.2 _ ax).1
  exact m.internal y₀.side (y₀.far.smallBase small) (l.count ta) ct
    ⟨_,(l.c.reflects ba ta).mpr bt⟩ ca (l.count ba) r.base.source ts y₀.carrier ux um
    (r.elementary ij) r.later r.high r.second r.target nt gm.1

end IU13B2.Dyadic.InternalTree.Loom
