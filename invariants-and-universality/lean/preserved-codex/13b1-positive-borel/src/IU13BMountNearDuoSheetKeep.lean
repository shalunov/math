import IU13BMountNearDuoSheetExtended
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

def Keep (N : ZFCModel.{0}) (U R Filter High Cap q n l k t u Zero s Bit h Raw Hist flag First I : N.obj) :=
  ∀ v, N.mem v R → N.atPair Filter v u → N.atPair High v q → N.atPair Cap v q →
    ∀ x, N.mem x Bit → ∀ y, N.mem y Hist → ∀ Z, N.mem Z U → ∀ Y, N.mem Y U →
    Y = N.ordered Zero y → Contact N U Zero Bit h n l k t u v s x Raw y Z →
    (flag = Zero ∨ N.atPair First Z Y) → N.mem Y I

theorem keep_code (R Filter High Cap q n l k t u Zero s Bit h Raw Hist flag First I : Nat) :
    Scope.codesIn (fun N U r => Keep N U (r R) (r Filter) (r High) (r Cap) (r q) (r n) (r l) (r k) (r t) (r u) (r Zero) (r s) (r Bit) (r h) (r Raw) (r Hist) (r flag) (r First) (r I)) := by
  exact Scope.changeCode (Scope.ciBall R (Scope.ciImp (Scope.ciEntry (Filter+1) 0 (u+1))
    (Scope.ciImp (Scope.ciEntry (High+1) 0 (q+1))
    (Scope.ciImp (Scope.ciEntry (Cap+1) 0 (q+1))
    (Scope.ciBall (Bit+1) (Scope.ciBall (Hist+2) (Scope.ciAll (Scope.ciAll (Scope.ciImp (Scope.ciOrdered 0 (Zero+5) 2)
    (Scope.ciImp (Contact_code (Zero+5) (Bit+5) (h+5) (n+5) (l+5) (k+5) (t+5) (u+5) 4 (s+5) 3 (Raw+5) 2 1)
    (Scope.ciImp (Scope.ciOr (Scope.ciEq (flag+5) (Zero+5))
    (Scope.ciEntry (First+5) 1 0))
    (Scope.ciMem 0 (I+5))))))))))))) (fun _ _ _ => Iff.rfl)

theorem lift_keep {R Filter High Cap q n l k t u Zero s Bit h Raw Hist flag First I : M.obj}
    (el : Elementary M X P f) (tx : M.isTrans X) (tp : M.isTrans P)
    (h0 : M.mem R X) (h1 : M.mem Filter X) (h2 : M.mem High X) (h3 : M.mem Cap X) (h4 : M.mem q X) (h5 : M.mem n X) (h6 : M.mem l X) (h7 : M.mem k X) (h8 : M.mem t X) (h9 : M.mem u X) (h10 : M.mem Zero X) (h11 : M.mem s X) (h12 : M.mem Bit X) (h13 : M.mem h X) (h14 : M.mem Raw X) (h15 : M.mem Hist X) (h16 : M.mem flag X) (h17 : M.mem First X) (h18 : M.mem I X)
    (law : Keep M X R Filter High Cap q n l k t u Zero s Bit h Raw Hist flag First I) :
    Keep M P (M.app f R) (M.app f Filter) (M.app f High) (M.app f Cap) (M.app f q) (M.app f n) (M.app f l) (M.app f k) (M.app f t) (M.app f u) (M.app f Zero) (M.app f s) (M.app f Bit) (M.app f h) (M.app f Raw) (M.app f Hist) (M.app f flag) (M.app f First) (M.app f I) := by
  let row : Nat → M.obj := push R (push Filter (push High (push Cap (push q (push n (push l (push k (push t (push u (push Zero (push s (push Bit (push h (push Raw (push Hist (push flag (push First (fun _ => I))))))))))))))))))
  have valid : ∀ i, M.mem (row i) X := push_read h0 (push_read h1 (push_read h2 (push_read h3 (push_read h4 (push_read h5 (push_read h6 (push_read h7 (push_read h8 (push_read h9 (push_read h10 (push_read h11 (push_read h12 (push_read h13 (push_read h14 (push_read h15 (push_read h16 (push_read h17 (fun _ => h18))))))))))))))))))
  exact (transport_local (keep_code 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18) el tx tp 18 row h18 (fun i _ => valid i)).mp law

end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
