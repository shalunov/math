import IU13BMountNearDuoSheetReaderLicense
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
theorem lift_licensed {Zero One Ω δ Rank Sats Lang Pay Dom Ar Accept Var Stamp PowerP Child Masks EncName namedδ : M.obj}
    (el : Elementary M X P f) (tx : M.isTrans X) (tp : M.isTrans P)
    (h0 : M.mem Zero X) (h1 : M.mem One X) (h2 : M.mem Ω X) (h3 : M.mem δ X) (h4 : M.mem Rank X) (h5 : M.mem Sats X) (h6 : M.mem Lang X) (h7 : M.mem Pay X) (h8 : M.mem Dom X) (h9 : M.mem Ar X) (h10 : M.mem Accept X) (h11 : M.mem Var X) (h12 : M.mem Stamp X) (h13 : M.mem PowerP X) (h14 : M.mem Child X) (h15 : M.mem Masks X) (h16 : M.mem EncName X) (h17 : M.mem namedδ X)
    (law : Licensed M X Zero One Ω δ Rank Sats Lang Pay Dom Ar Accept Var Stamp PowerP Child Masks EncName namedδ) :
    Licensed M P (M.app f Zero) (M.app f One) (M.app f Ω) (M.app f δ) (M.app f Rank) (M.app f Sats) (M.app f Lang) (M.app f Pay) (M.app f Dom) (M.app f Ar) (M.app f Accept) (M.app f Var) (M.app f Stamp) (M.app f PowerP) (M.app f Child) (M.app f Masks) (M.app f EncName) (M.app f namedδ) := by
  let row : Nat → M.obj := push Zero (push One (push Ω (push δ (push Rank (push Sats (push Lang (push Pay (push Dom (push Ar (push Accept (push Var (push Stamp (push PowerP (push Child (push Masks (push EncName (fun _ => namedδ)))))))))))))))))
  have valid : ∀ i, M.mem (row i) X := push_read h0 (push_read h1 (push_read h2 (push_read h3 (push_read h4 (push_read h5 (push_read h6 (push_read h7 (push_read h8 (push_read h9 (push_read h10 (push_read h11 (push_read h12 (push_read h13 (push_read h14 (push_read h15 (push_read h16 (fun _ => h17)))))))))))))))))
  exact (transport_local (licensed_code 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17) el tx tp 17 row h17 (fun i _ => valid i)).mp law

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
