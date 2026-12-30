import IU13BMountNearDuoSheetReaderBooked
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
def Bond (N : ZFCModel.{0}) (Ht Ω Zero One Par Var Stamp t q d PowerP Child Masks EncName namedδ δ : N.obj) :=
  N.isTrans Ht ∧ (N.mem Ω Ht ∧ N.mem Zero Ht ∧ N.mem One Ht ∧ N.mem Par Ht ∧ N.mem Var Ht ∧ N.mem Stamp Ht ∧ N.mem t Ht ∧ N.mem q Ht ∧ N.mem d Ht ∧ N.mem PowerP Ht ∧ N.mem Child Ht ∧ N.mem Masks Ht ∧ N.mem EncName Ht ∧ N.mem namedδ Ht ∧ N.mem δ Ht) ∧
    Scope.BoundMove N Ht Ω Zero One Par Var Stamp t q d PowerP Child Masks EncName namedδ δ

theorem bond_code (Ht Ω Zero One Par Var Stamp t q d PowerP Child Masks EncName namedδ δ : Nat) :
    Scope.codesIn (fun N _ r => Bond N (r Ht) (r Ω) (r Zero) (r One) (r Par) (r Var) (r Stamp) (r t) (r q) (r d) (r PowerP) (r Child) (r Masks) (r EncName) (r namedδ) (r δ)) := by
  have pc := coords_push Ht Ω (coords_push Ht Zero (coords_push Ht One (coords_push Ht Par (coords_push Ht Var (coords_push Ht Stamp (coords_push Ht t (coords_push Ht q (coords_push Ht d (coords_push Ht PowerP (coords_push Ht Child (coords_push Ht Masks (coords_push Ht EncName (coords_push Ht namedδ (coords_one Ht δ))))))))))))))
  refine Scope.changeCode (localize Ht (trans_code Ht) pc (Scope.BoundMove_code 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14)) ?_
  intro N U r
  refine and_congr Iff.rfl (and_congr ?_ Iff.rfl)
  simp only [coord_cons, forall_const]

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
