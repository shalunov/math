import IU13BMountReplyContact
import IU13BMountReplyWritten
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

def StepLaw (N : ZFCModel.{0}) (U R Filter High Cap q n l k t u Zero s Bit h Tape Inputs Nxt Raw Edges Reach Score First Hist Len flag want : N.obj) : Prop :=
  ∀ v, N.mem v R → N.atPair Filter v u → N.atPair High v q → N.atPair Cap v q →
    ∃ x, N.mem x U ∧ ∃ y, N.mem y U ∧ ∃ Z, N.mem Z U ∧
    Written N U Tape Inputs h y n Nxt Bit x l k t u v s ∧
    Contact N U Zero Bit h n l k t u v s x Raw y Z ∧
    Progress N U Zero Bit Edges Reach Score First Hist Len Nxt flag want Z x y

theorem step_code (R Filter High Cap q n l k t u Zero s Bit h Tape Inputs Nxt Raw Edges Reach Score First Hist Len flag want : Nat) :
    Scope.codesIn (fun N U r => StepLaw N U (r R) (r Filter) (r High) (r Cap) (r q) (r n) (r l) (r k) (r t) (r u) (r Zero) (r s) (r Bit) (r h) (r Tape) (r Inputs) (r Nxt) (r Raw) (r Edges) (r Reach) (r Score) (r First) (r Hist) (r Len) (r flag) (r want)) := by
  refine Scope.changeCode (Scope.ciBall R (Scope.ciImp (Scope.ciEntry (Filter+1) 0 (u+1))
    (Scope.ciImp (Scope.ciEntry (High+1) 0 (q+1)) (Scope.ciImp (Scope.ciEntry (Cap+1) 0 (q+1))
    (Scope.ciSome (Scope.ciSome (Scope.ciSome
      (Scope.ciAnd (Written_code (Tape+4) (Inputs+4) (h+4) 1 (n+4) (Nxt+4) (Bit+4) 2 (l+4) (k+4) (t+4) (u+4) 3 (s+4))
      (Scope.ciAnd (Contact_code (Zero+4) (Bit+4) (h+4) (n+4) (l+4) (k+4) (t+4) (u+4) 3 (s+4) 2 (Raw+4) 1 0)
      (Progress_code (Zero+4) (Bit+4) (Edges+4) (Reach+4) (Score+4) (First+4) (Hist+4) (Len+4)
        (Nxt+4) (flag+4) (want+4) 0 2 1))))))))))
    ?_
  intro N U r
  exact Iff.rfl

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
