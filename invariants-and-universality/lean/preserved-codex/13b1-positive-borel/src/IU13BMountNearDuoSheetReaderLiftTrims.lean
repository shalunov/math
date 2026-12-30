import IU13BMountNearDuoSheetReaderTrims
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
theorem lift_trims {Z Ω Types Dom Ar Pay Lang Tower Sat Tree k q p β F δ : M.obj}
    (el : Elementary M X P f) (tx : M.isTrans X) (tp : M.isTrans P)
    (h0 : M.mem Z X) (h1 : M.mem Ω X) (h2 : M.mem Types X) (h3 : M.mem Dom X) (h4 : M.mem Ar X) (h5 : M.mem Pay X) (h6 : M.mem Lang X) (h7 : M.mem Tower X) (h8 : M.mem Sat X) (h9 : M.mem Tree X) (h10 : M.mem k X) (h11 : M.mem q X) (h12 : M.mem p X) (h13 : M.mem β X) (h14 : M.mem F X) (h15 : M.mem δ X)
    (law : Trims M X Z Ω Types Dom Ar Pay Lang Tower Sat Tree k q p β F δ) :
    Trims M P (M.app f Z) (M.app f Ω) (M.app f Types) (M.app f Dom) (M.app f Ar) (M.app f Pay) (M.app f Lang) (M.app f Tower) (M.app f Sat) (M.app f Tree) (M.app f k) (M.app f q) (M.app f p) (M.app f β) (M.app f F) (M.app f δ) := by
  let row : Nat → M.obj := push Z (push Ω (push Types (push Dom (push Ar (push Pay (push Lang (push Tower (push Sat (push Tree (push k (push q (push p (push β (push F (fun _ => δ)))))))))))))))
  have valid : ∀ i, M.mem (row i) X := push_read h0 (push_read h1 (push_read h2 (push_read h3 (push_read h4 (push_read h5 (push_read h6 (push_read h7 (push_read h8 (push_read h9 (push_read h10 (push_read h11 (push_read h12 (push_read h13 (push_read h14 (fun _ => h15)))))))))))))))
  exact (transport_local (trims_code 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15) el tx tp 15 row h15 (fun i _ => valid i)).mp law

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
