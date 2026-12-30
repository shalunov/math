import IU13BMountNearDuoSheetReaderShiftTest
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B1.RankClock IU13B1.RankClock.Rule5 IU13B1.RankClock.Rule5.Frame
open IU13B1.RankClock.Rule5.Scope
namespace Arena.Policies.NodeCode.Witness
set_option maxHeartbeats 45000000
set_option maxRecDepth 16000
variable {M : ZFCModel.{0}} {δ W θ Tower νL Pool Par Tree Subtype High Cap : M.obj}
variable {a₀ : Materials M δ W θ Tower νL Pool Par} {e : Equipped a₀ Tree Subtype High Cap}
variable {α β η τ d n k q B U V A C T D F Z S L R w p x y a b c f u t s g i m h G K j r : M.obj}

variable {νH X v Γ ρ μ E P P' f' C₀ J z Clock : M.obj}
variable {a₁ : Materials M δ W θ Tower νL (M.app W δ) M.empty}
variable {e₁ : Equipped a₁ Tree Subtype High Cap} {r₁ : IU13B2.Dyadic.InternalTree.Loom.GStarRound M}

variable {p₀ : Policy e₁ Clock νH} {h₀ Worlds : M.obj}
open IU13B2.Dyadic.InternalTree

open IU13B1.NativeGstar
variable {σ old args ξ base y₀ l Nxt raw Lab Space : M.obj}


namespace Near
variable {Small Low Ω Zero One Two Three Four Five Six Seven Var namedδ Raw EncName Vt : M.obj}
namespace Branch

namespace Duo
open Rule5.Frame Rule5.Frame.Uniform
variable {W₀ z₀ z₁ k₀ b₀ : M.obj}
namespace Sheet
variable {Catalog Table : M.obj}
namespace Reader
variable {H I Y J W' O E₀ I₀ flag want : M.obj}
variable {Λ Ψ Δ Ξ Φ Φ' Ω' Υ P₀ Q X₀ Y₀ A₀ B₀ Q₀ W₁ R₀ U₀ V₀ Y' : M.obj}

variable (cf : M.Cofinality μ μ) (wm : M.mem M.omega μ) (lev : levels M μ V)
variable (el : Elementary M (M.app V μ) Y j) (ty : M.isTrans Y)
variable (qx : M.mem Q (M.app V μ)) (nw : M.mem n M.omega) (src : codes M n Q U)


theorem PairedTest.flip (nw : M.mem n M.omega) (a : codes M n X S)
    (b : codes M n Y U) (p : PairedTest M n X Y S U D E) :
    PairedTest M n Y X U S E D := by
  obtain ⟨G,_,_,q,r⟩ := CopyTable.aligned_of_least a b b p
  obtain rfl := PairedTest.same nw b r
  exact q

include cf wm lev el ty qx nw src in
theorem PairedTest.lifted (dst : Cut.LocalStock M Y) (a : codes M n X S)
    (h : PairedTest M n X Q S U D E) :
    PairedTest M n X (M.app j Q) S (M.app j U) D (M.app j E) := by
  have b := (shifted_space cf wm lev el ty qx nw src dst).2
  obtain ⟨G,_,left,_,right⟩ := CopyTable.aligned_of_least a b src h
  have m := PairedTest.flip nw b src right
  have eq := (PairedTest.to_shift cf wm lev el ty qx nw src dst m).2
  rwa [←eq]

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


