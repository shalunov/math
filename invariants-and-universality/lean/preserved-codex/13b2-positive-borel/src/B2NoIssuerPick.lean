import B2NoNeighborSchedule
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

/-- Exact negation of the proposed target and factor selection. The
    input is a checked cut of the first issuer. No selection or child
    width is fixed in advance. -/
theorem nextIssuerCut.noPick {a : issuedEdge V A T f} (cut : nextIssuerCut a p E χ)
    (ta : V.isTrans A) (tt : V.isTrans T) (fm : V.Map f A T)
    (cl : seedClosed V a.κ A) (b : issuedEdge V T X q)
    (tx : V.isTrans X) (qm : V.Map q T X) (crit : V.mem b.κ T) (gap : V.mem a.ℓ b.κ) :
    ¬ (V.app b.j T = V.app a.j A ∧ V.sub p b.j) := by
  have inside := tt _ crit
  have wide := b.inaccessible.1.1.1 _ gap
  exact fun hit => a.noSeparated b ta tt fm cl gap inside
    ((cut.test _ _ b tx qm wide crit).1.mpr hit)

theorem nextIssuerCut.noClosedPick {a : issuedEdge V A T f} (cut : nextIssuerCut a p E χ)
    (ta : V.isTrans A) (tt : V.isTrans T) (fm : V.Map f A T)
    (cl : seedClosed V a.κ A) (b : issuedEdge V T X q)
    (tx : V.isTrans X) (qm : V.Map q T X) (crit : V.mem b.κ T) (low : V.sub a.ℓ b.κ)
    (cl' : seedClosed V b.κ T) :
    ¬ (V.app b.j T = V.app a.j A ∧ V.sub p b.j) := by
  exact fun hit => a.noSchedulePair b ta tt fm cl cl' low
    ((cut.test _ _ b tx qm low crit).1.mpr hit)

theorem localMove.cannotPick
    (a : localMove V δ W H κ ℓ θ R Y j A) (cl : seedClosed V κ A) :
    ∃ p E χ, nextIssuerCut a.issue p E χ ∧
      ∀ X q (b : issuedEdge V a.T X q), V.isTrans X → V.Map q a.T X →
      V.mem b.κ a.T → V.mem ℓ b.κ → ¬ (V.app b.j a.T = V.app j A ∧ V.sub p b.j) := by
  obtain ⟨p,E,χ,h⟩ := a.issue.singlePoint a.before a.after a.step.1 cl
  exact ⟨p,E,χ,h,fun _ _ => h.noPick a.before a.after a.step.1 cl⟩


end IU13B2.Dyadic.InternalTree.Loom
