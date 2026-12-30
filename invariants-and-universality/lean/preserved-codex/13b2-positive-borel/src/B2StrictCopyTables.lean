import B2StrictCopyIndices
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


def restrictionRules (V : ZFCModel.{0}) (X : V.obj) :=
  innerTables V X ∧ innerRule V X (innerAtom V true) ∧ innerRule V X (innerAtom V false) ∧
  innerRule V X (innerMinus V) ∧ innerRule V X (innerAnd V) ∧ innerRule V X (innerProj V)

theorem restrictionRules.complete (s₁ : restrictionRules V X) : innerRules V X :=
  ⟨by rintro (_|_); exact s₁.2.2.1; exact s₁.2.1,
    s₁.2.2.2.1,s₁.2.2.2.2.1,s₁.2.2.2.2.2⟩

theorem restrictionRules.limit (r : rowLimit V θ L) : restrictionRules V (V.app L θ) := by
  have a := innerRules.rank r.levelsOk
  refine ⟨?_,a.atomic true,a.atomic false,a.neg,a.conj,a.proj⟩
  intro n u A b
  obtain ⟨U,h⟩ := V.map_space n A
  exact ⟨U,r.space u b h,fun _ _ => h _⟩

theorem restrictionRules.bounded (V : ZFCModel.{0}) (x : Nat) :
    relativeTicket V (fun _ s => restrictionRules V (s x)) := by
  have t {p₀ : innerCriterion V} (p : innerTicket V p₀) :
      relativeTicket V (fun _ s => innerRule V (s x) p₀) := by
    unfold innerRule
    repeat' first | apply innerCut.ticket p | apply relativeTicket.inside | apply relativeTicket.hit
  unfold restrictionRules innerTables
  refine relativeTicket.both ?_ ((t (innerAtom.ticket V true)).both
    ((t (innerAtom.ticket V false)).both ((t (innerMinus.ticket V)).both
    ((t (innerAnd.ticket V)).both (t (innerProj.ticket V))))))
  repeat' first | apply relativeTicket.map | apply relativeTicket.inside | apply relativeTicket.hit |
    apply relativeTicket.iff | apply relativeTicket.mem

theorem restrictionRules.ticket (V : ZFCModel.{0}) :
    relativeTicket V (fun X _ => restrictionRules V X) := by
  have t {p₀ : innerCriterion V} (p : innerTicket V p₀) :
      relativeTicket V (fun X _ => innerRule V X p₀) := by
    unfold innerRule
    repeat' first | apply innerCut.ticket p | apply relativeTicket.each | apply relativeTicket.some
  unfold restrictionRules innerTables
  refine relativeTicket.both ?_ ((t (innerAtom.ticket V true)).both
    ((t (innerAtom.ticket V false)).both ((t (innerMinus.ticket V)).both
    ((t (innerAnd.ticket V)).both (t (innerProj.ticket V))))))
  repeat' first | apply relativeTicket.map | apply relativeTicket.each | apply relativeTicket.some |
    apply relativeTicket.iff | apply relativeTicket.mem

end IU13B2.Dyadic.InternalTree.Loom
