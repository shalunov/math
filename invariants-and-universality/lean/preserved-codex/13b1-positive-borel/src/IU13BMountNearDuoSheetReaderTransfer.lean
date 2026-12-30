import IU13BMountNearDuoSheetReaderScript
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
theorem lift_script {Zero One Ω Bit Types Ar Dom Elastic Root Exc Pay Marks Len Prev Lens Words Subs Inputs Hist I E First Score : M.obj}
    (el : Elementary M X P f) (tx : M.isTrans X) (tp : M.isTrans P)
    (h0 : M.mem Zero X) (h1 : M.mem One X) (h2 : M.mem Ω X) (h3 : M.mem Bit X) (h4 : M.mem Types X) (h5 : M.mem Ar X) (h6 : M.mem Dom X) (h7 : M.mem Elastic X) (h8 : M.mem Root X) (h9 : M.mem Exc X) (h10 : M.mem Pay X) (h11 : M.mem Marks X) (h12 : M.mem Len X) (h13 : M.mem Prev X) (h14 : M.mem Lens X) (h15 : M.mem Words X) (h16 : M.mem Subs X) (h17 : M.mem Inputs X) (h18 : M.mem Hist X) (h19 : M.mem I X) (h20 : M.mem E X) (h21 : M.mem First X) (h22 : M.mem Score X)
    (law : Script M X Zero One Ω Bit Types Ar Dom Elastic Root Exc Pay Marks Len Prev Lens Words Subs Inputs Hist I E First Score) :
    Script M P (M.app f Zero) (M.app f One) (M.app f Ω) (M.app f Bit) (M.app f Types) (M.app f Ar) (M.app f Dom) (M.app f Elastic) (M.app f Root) (M.app f Exc) (M.app f Pay) (M.app f Marks) (M.app f Len) (M.app f Prev) (M.app f Lens) (M.app f Words) (M.app f Subs) (M.app f Inputs) (M.app f Hist) (M.app f I) (M.app f E) (M.app f First) (M.app f Score) := by
  let row : Nat → M.obj := push Zero (push One (push Ω (push Bit (push Types (push Ar (push Dom (push Elastic (push Root (push Exc (push Pay (push Marks (push Len (push Prev (push Lens (push Words (push Subs (push Inputs (push Hist (push I (push E (push First (fun _ => Score))))))))))))))))))))))
  have valid : ∀ i, M.mem (row i) X := push_read h0 (push_read h1 (push_read h2 (push_read h3 (push_read h4 (push_read h5 (push_read h6 (push_read h7 (push_read h8 (push_read h9 (push_read h10 (push_read h11 (push_read h12 (push_read h13 (push_read h14 (push_read h15 (push_read h16 (push_read h17 (push_read h18 (push_read h19 (push_read h20 (push_read h21 (fun _ => h22))))))))))))))))))))))
  exact (transport_local (script_code 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22) el tx tp 22 row h22 (fun i _ => valid i)).mp law

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
