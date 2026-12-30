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

def Perform (N : ZFCModel.{0}) (U Zero One Ω Bit Types Ar Filter High Cap n Tape Inputs Nxt Raw Edges Reach Score First Hist Len flag want I : N.obj) :=
  ∀ h, N.mem h Hist → ∀ a, N.mem a I → a = N.ordered Zero h → N.atPair Len h n →
    ∃ l, N.mem l Ω ∧ ∃ k, N.mem k Ω ∧ ∃ t, N.mem t U ∧ ∃ u, N.mem u Types ∧ ∃ s, N.mem s U ∧
    ∃ X, N.mem X U ∧ ∃ m, N.mem m I ∧ ∃ p, N.mem p U ∧ ∃ b, N.mem b U ∧ ∃ c, N.mem c U ∧
    ∃ q, N.mem q Ω ∧ ∃ arity, N.mem arity Ω ∧
    p = N.ordered t u ∧ b = N.ordered l p ∧ c = N.ordered h b ∧ m = N.ordered One c ∧
    Val N First a m ∧ Val N Inputs h X ∧ N.Map t k Ω ∧ N.Map s k Bit ∧
    (∀ i, N.mem i k → ∃ j, N.mem j Bit ∧ N.atPair s i j ∧ N.atPair X i j) ∧
    q = N.succ k ∧ arity = N.succ q ∧
    React N U Zero Bit Types Ar Filter High Cap q arity n l k t u s h Tape Inputs Nxt Raw Edges Reach Score First Hist Len flag want I

theorem perform_code (Zero One Ω Bit Types Ar Filter High Cap n Tape Inputs Nxt Raw Edges Reach Score First Hist Len flag want I : Nat) :
    Scope.codesIn (fun N U r => Perform N U (r Zero) (r One) (r Ω) (r Bit) (r Types) (r Ar) (r Filter) (r High) (r Cap) (r n) (r Tape) (r Inputs) (r Nxt) (r Raw) (r Edges) (r Reach) (r Score) (r First) (r Hist) (r Len) (r flag) (r want) (r I)) := by
  exact Scope.changeCode (Scope.ciBall Hist (Scope.ciBall (I+1) (Scope.ciImp (Scope.ciOrdered 0 (Zero+2) 1)
    (Scope.ciImp (Scope.ciEntry (Len+2) 1 (n+2))
    (Scope.ciBex (Ω+2) (Scope.ciBex (Ω+3) (Scope.ciSome (Scope.ciBex (Types+5) (Scope.ciSome (Scope.ciSome (Scope.ciBex (I+8) (Scope.ciSome (Scope.ciSome (Scope.ciSome (Scope.ciBex (Ω+12) (Scope.ciBex (Ω+13) (Scope.ciAnd (Scope.ciOrdered 4 9 8)
    (Scope.ciAnd (Scope.ciOrdered 3 11 4)
    (Scope.ciAnd (Scope.ciOrdered 2 13 3)
    (Scope.ciAnd (Scope.ciOrdered 5 (One+14) 2)
    (Scope.ciAnd (val_code (First+14) 12 5)
    (Scope.ciAnd (val_code (Inputs+14) 13 6)
    (Scope.ciAnd (Scope.ciMap 9 10 (Ω+14))
    (Scope.ciAnd (Scope.ciMap 7 10 (Bit+14))
    (Scope.ciAnd (Scope.ciBall 10 (Scope.ciBex (Bit+15) (Scope.ciAnd (Scope.ciEntry 9 1 0)
    (Scope.ciEntry 8 1 0))))
    (Scope.ciAnd (next_code 10 1)
    (Scope.ciAnd (next_code 1 0)
    (react_code (Zero+14) (Bit+14) (Types+14) (Ar+14) (Filter+14) (High+14) (Cap+14) 1 0 (n+14) 11 10 9 8 7 13 (Tape+14) (Inputs+14) (Nxt+14) (Raw+14) (Edges+14) (Reach+14) (Score+14) (First+14) (Hist+14) (Len+14) (flag+14) (want+14) (I+14))))))))))))))))))))))))))))) (fun _ _ _ => Iff.rfl)
theorem lift_perform {Zero One Ω Bit Types Ar Filter High Cap n Tape Inputs Nxt Raw Edges Reach Score First Hist Len flag want I : M.obj}
    (el : Elementary M X P f) (tx : M.isTrans X) (tp : M.isTrans P)
    (h0 : M.mem Zero X) (h1 : M.mem One X) (h2 : M.mem Ω X) (h3 : M.mem Bit X) (h4 : M.mem Types X) (h5 : M.mem Ar X) (h6 : M.mem Filter X) (h7 : M.mem High X) (h8 : M.mem Cap X) (h9 : M.mem n X) (h10 : M.mem Tape X) (h11 : M.mem Inputs X) (h12 : M.mem Nxt X) (h13 : M.mem Raw X) (h14 : M.mem Edges X) (h15 : M.mem Reach X) (h16 : M.mem Score X) (h17 : M.mem First X) (h18 : M.mem Hist X) (h19 : M.mem Len X) (h20 : M.mem flag X) (h21 : M.mem want X) (h22 : M.mem I X)
    (law : Perform M X Zero One Ω Bit Types Ar Filter High Cap n Tape Inputs Nxt Raw Edges Reach Score First Hist Len flag want I) :
    Perform M P (M.app f Zero) (M.app f One) (M.app f Ω) (M.app f Bit) (M.app f Types) (M.app f Ar) (M.app f Filter) (M.app f High) (M.app f Cap) (M.app f n) (M.app f Tape) (M.app f Inputs) (M.app f Nxt) (M.app f Raw) (M.app f Edges) (M.app f Reach) (M.app f Score) (M.app f First) (M.app f Hist) (M.app f Len) (M.app f flag) (M.app f want) (M.app f I) := by
  let row : Nat → M.obj := push Zero (push One (push Ω (push Bit (push Types (push Ar (push Filter (push High (push Cap (push n (push Tape (push Inputs (push Nxt (push Raw (push Edges (push Reach (push Score (push First (push Hist (push Len (push flag (push want (fun _ => I))))))))))))))))))))))
  have valid : ∀ i, M.mem (row i) X := push_read h0 (push_read h1 (push_read h2 (push_read h3 (push_read h4 (push_read h5 (push_read h6 (push_read h7 (push_read h8 (push_read h9 (push_read h10 (push_read h11 (push_read h12 (push_read h13 (push_read h14 (push_read h15 (push_read h16 (push_read h17 (push_read h18 (push_read h19 (push_read h20 (push_read h21 (fun _ => h22))))))))))))))))))))))
  exact (transport_local (perform_code 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22) el tx tp 22 row h22 (fun i _ => valid i)).mp law

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
