import B2StrictCopyTables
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


structure strictCarrier (V : ZFCModel.{0}) (X : V.obj) : Prop where
  trans : V.isTrans X
  close : regularClosure V X V.omega
  operations : restrictionRules V X

theorem strictCarrier.pull (h : strictCarrier V Y) (e : innerEmbedding V X Y j)
    (m : V.mem x X) : strictCarrier V X := by
  have a := h.close
  have w := (hasInductiveOrdinal.iff e.tx).mp ((e.read
    (hasInductiveOrdinal.ticket V) (V.env x) (fun _ => m)).mpr ((hasInductiveOrdinal.iff e.ty).mpr a.1))
  have r : foldLaw V X V.omega ↔ foldLaw V Y (V.app j V.omega) :=
    e.read (foldLaw.ticket V) (V.env V.omega) (fun _ => w)
  have s' : foldCap V X V.omega ↔ foldCap V Y (V.app j V.omega) :=
    e.read (foldCap.ticket V) (V.env V.omega) (fun _ => w)
  rw [e.sameOmega w a.1] at r s'
  have u : relativeTicket V (fun X _ => chartInsert V X) := by
    unfold chartInsert
    repeat' first | apply relativeTicket.each | apply relativeTicket.some |
      apply relativeTicket.iff | apply relativeTicket.either | apply relativeTicket.mem |
      apply relativeTicket.eq
  have q : relativeTicket V (fun X _ => foldRange V X) := by
    unfold foldRange
    repeat' first | apply relativeTicket.some | apply relativeTicket.each | apply relativeTicket.atPair |
      apply relativeTicket.mem | apply relativeTicket.iff
  exact ⟨e.tx,⟨w,r.mpr a.2.1,s'.mpr a.2.2.1,
    (e.read (stageTower.ticket V) (V.env x) (fun _ => m)).mpr a.2.2.2.1,
    (e.read u (V.env x) (fun _ => m)).mpr a.2.2.2.2.1,
    (e.read q (V.env x) (fun _ => m)).mpr a.2.2.2.2.2⟩,
    (e.read (restrictionRules.ticket V) (V.env x) (fun _ => m)).mpr h.operations⟩

theorem strictCarrier.restrict (h : strictCarrier V Y) (e : innerEmbedding V X Y j)
    (m : V.mem A X) :
    ∃ k, Elementary V A (V.app j A) k ∧ ∀ t, V.mem t A → V.app k t = V.app j t := by
  have d := h.pull e m
  exact e.restrict d.operations.complete d.operations.1 d.close.1
    (d.close.lists e.tx).internalFinite (h.close.lists e.ty).internalFinite (e.sameIndices d.close.1) m

end IU13B2.Dyadic.InternalTree.Loom
