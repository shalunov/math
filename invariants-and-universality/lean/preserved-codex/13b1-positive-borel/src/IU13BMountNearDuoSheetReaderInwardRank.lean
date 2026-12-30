import IU13BMountNearDuoSheetReaderDownGrade
import IU13BMountNearDuoSheetReaderHullInverse
import IU13BMountNearDuoSheetReaderRegularAt
import IU13BMountNearDuoSheetReaderWideHistory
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
variable {X₂ A₂ B₂ f₂ : M.obj} (fold : Counted M X₂ A₂ B₂ f₂)

include fold in
theorem Counted.inward_rank (xa : M.mem X A₂) (tx : M.isTrans X)
    (ba : M.mem β A₂) (ca : M.mem C A₂)
    (bx : M.mem β X) (cx : M.mem C X)
    (ina : RankInaccessibleAt M X β) (w : WideRank M X β C) :
    RankInaccessibleAt M (M.app f₂ X) (M.app f₂ β) ∧
    WideRank M (M.app f₂ X) (M.app f₂ β) (M.app f₂ C) := by
  obtain ⟨j,el,up,_⟩ := fold.inverse xa
  have tr := fold.section_trans xa tx
  have b' := (fold.mem ba xa).mpr bx
  have c' := (fold.mem ca xa).mpr cx
  constructor
  · apply (transport_local (native_rank_inaccessible_code 0) el tr tx 0 (fun _ => M.app f₂ β)
      b' (fun _ _ => b')).mpr
    change RankInaccessibleAt M X (M.app j (M.app f₂ β))
    rwa [up _ ba bx]
  apply (transport_local (wide_code 0 1) el tr tx 1 (push (M.app f₂ β) (fun _ => M.app f₂ C))
    c' (fun i _ => push_read b' (fun _ => c') i)).mpr
  change WideRank M X (M.app j (M.app f₂ β)) (M.app j (M.app f₂ C))
  rwa [up _ ba bx,up _ ca cx]

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


