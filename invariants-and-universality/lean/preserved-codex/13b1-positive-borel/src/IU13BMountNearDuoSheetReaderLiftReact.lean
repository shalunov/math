import IU13BMountNearDuoSheetReaderRenewSource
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
theorem lift_react {Zero Bit Types Ar Filter High Cap q arity n l k t u s h Tape Inputs Nxt Raw Edges Reach Score First Hist Len flag want I : M.obj}
    (el : Elementary M X P f) (tx : M.isTrans X) (tp : M.isTrans P)
    (h0 : M.mem Zero X) (h1 : M.mem Bit X) (h2 : M.mem Types X) (h3 : M.mem Ar X) (h4 : M.mem Filter X) (h5 : M.mem High X) (h6 : M.mem Cap X) (h7 : M.mem q X) (h8 : M.mem arity X) (h9 : M.mem n X) (h10 : M.mem l X) (h11 : M.mem k X) (h12 : M.mem t X) (h13 : M.mem u X) (h14 : M.mem s X) (h15 : M.mem h X) (h16 : M.mem Tape X) (h17 : M.mem Inputs X) (h18 : M.mem Nxt X) (h19 : M.mem Raw X) (h20 : M.mem Edges X) (h21 : M.mem Reach X) (h22 : M.mem Score X) (h23 : M.mem First X) (h24 : M.mem Hist X) (h25 : M.mem Len X) (h26 : M.mem flag X) (h27 : M.mem want X) (h28 : M.mem I X)
    (law : React M X Zero Bit Types Ar Filter High Cap q arity n l k t u s h Tape Inputs Nxt Raw Edges Reach Score First Hist Len flag want I) :
    React M P (M.app f Zero) (M.app f Bit) (M.app f Types) (M.app f Ar) (M.app f Filter) (M.app f High) (M.app f Cap) (M.app f q) (M.app f arity) (M.app f n) (M.app f l) (M.app f k) (M.app f t) (M.app f u) (M.app f s) (M.app f h) (M.app f Tape) (M.app f Inputs) (M.app f Nxt) (M.app f Raw) (M.app f Edges) (M.app f Reach) (M.app f Score) (M.app f First) (M.app f Hist) (M.app f Len) (M.app f flag) (M.app f want) (M.app f I) := by
  let row : Nat → M.obj := push Zero (push Bit (push Types (push Ar (push Filter (push High (push Cap (push q (push arity (push n (push l (push k (push t (push u (push s (push h (push Tape (push Inputs (push Nxt (push Raw (push Edges (push Reach (push Score (push First (push Hist (push Len (push flag (push want (fun _ => I))))))))))))))))))))))))))))
  have valid : ∀ i, M.mem (row i) X := push_read h0 (push_read h1 (push_read h2 (push_read h3 (push_read h4 (push_read h5 (push_read h6 (push_read h7 (push_read h8 (push_read h9 (push_read h10 (push_read h11 (push_read h12 (push_read h13 (push_read h14 (push_read h15 (push_read h16 (push_read h17 (push_read h18 (push_read h19 (push_read h20 (push_read h21 (push_read h22 (push_read h23 (push_read h24 (push_read h25 (push_read h26 (push_read h27 (fun _ => h28))))))))))))))))))))))))))))
  exact (transport_local (react_code 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24 25 26 27 28) el tx tp 28 row h28 (fun i _ => valid i)).mp law

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
