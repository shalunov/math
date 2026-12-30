import IU13BMountReplyStep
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
theorem step_up {R Filter High Cap q n l k t u Zero s Bit h Tape Inputs Nxt Raw Edges Reach Score First Hist Len flag want : M.obj}
    (el : Elementary M X P f) (tx : M.isTrans X) (tp : M.isTrans P)
    (m0 : M.mem R X) (m1 : M.mem Filter X) (m2 : M.mem High X) (m3 : M.mem Cap X) (m4 : M.mem q X) (m5 : M.mem n X) (m6 : M.mem l X) (m7 : M.mem k X) (m8 : M.mem t X) (m9 : M.mem u X) (m10 : M.mem Zero X) (m11 : M.mem s X) (m12 : M.mem Bit X) (m13 : M.mem h X) (m14 : M.mem Tape X) (m15 : M.mem Inputs X) (m16 : M.mem Nxt X) (m17 : M.mem Raw X) (m18 : M.mem Edges X) (m19 : M.mem Reach X) (m20 : M.mem Score X) (m21 : M.mem First X) (m22 : M.mem Hist X) (m23 : M.mem Len X) (m24 : M.mem flag X) (m25 : M.mem want X)
    (law : StepLaw M X R Filter High Cap q n l k t u Zero s Bit h Tape Inputs Nxt Raw Edges Reach Score First Hist Len flag want) :
    StepLaw M P (M.app f R) (M.app f Filter) (M.app f High) (M.app f Cap) (M.app f q) (M.app f n) (M.app f l) (M.app f k) (M.app f t) (M.app f u) (M.app f Zero) (M.app f s) (M.app f Bit) (M.app f h) (M.app f Tape) (M.app f Inputs) (M.app f Nxt) (M.app f Raw) (M.app f Edges) (M.app f Reach) (M.app f Score) (M.app f First) (M.app f Hist) (M.app f Len) (M.app f flag) (M.app f want) := by
  let row : Nat → M.obj := push R (push Filter (push High (push Cap (push q (push n (push l (push k (push t (push u (push Zero (push s (push Bit (push h (push Tape (push Inputs (push Nxt (push Raw (push Edges (push Reach (push Score (push First (push Hist (push Len (push flag (fun _ => want)))))))))))))))))))))))))
  have valid : ∀ i, M.mem (row i) X :=
    push_read m0 (push_read m1 (push_read m2 (push_read m3 (push_read m4 (push_read m5 (push_read m6 (push_read m7 (push_read m8 (push_read m9 (push_read m10 (push_read m11 (push_read m12 (push_read m13 (push_read m14 (push_read m15 (push_read m16 (push_read m17 (push_read m18 (push_read m19 (push_read m20 (push_read m21 (push_read m22 (push_read m23 (push_read m24 (fun _ => m25)))))))))))))))))))))))))
  exact (transport_local (step_code 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24 25) el tx tp 25 row m25 (fun i _ => valid i)).mp law

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
