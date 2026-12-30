import IU13BMountNearDuoSheetReaderLegalRanks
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

def Renew (N : ZFCModel.{0}) (U Zero Bit Types Ar Filter High Cap q n l k t u s h Tape Inputs Nxt Raw Edges Reach Score First Hist Len flag want I : N.obj) :=
  ∀ v, N.mem v Types → N.atPair Ar v q → N.atPair Filter v u → N.atPair High v q → N.atPair Cap v q →
    ∃ x, N.mem x Bit ∧ ∃ y, N.mem y Hist ∧ ∃ Z, N.mem Z U ∧
    Written N U Tape Inputs h y n Nxt Bit x l k t u v s ∧
    Contact N U Zero Bit h n l k t u v s x Raw y Z ∧
    Witness.Progress N U Zero Bit Edges Reach Score First Hist Len Nxt flag want Z x y ∧
    ∃ Y, N.mem Y I ∧ ∃ a, N.mem a I ∧ ∃ i, N.mem i U ∧ ∃ j, N.mem j U ∧
      Y = N.ordered Zero y ∧ a = N.ordered Zero h ∧ Val N Score Y i ∧ Val N Score a j ∧ N.mem i j

theorem renew_code (Zero Bit Types Ar Filter High Cap q n l k t u s h Tape Inputs Nxt Raw Edges Reach Score First Hist Len flag want I : Nat) :
    Scope.codesIn (fun N U r => Renew N U (r Zero) (r Bit) (r Types) (r Ar) (r Filter) (r High) (r Cap) (r q) (r n) (r l) (r k) (r t) (r u) (r s) (r h) (r Tape) (r Inputs) (r Nxt) (r Raw) (r Edges) (r Reach) (r Score) (r First) (r Hist) (r Len) (r flag) (r want) (r I)) := by
  exact Scope.changeCode (Scope.ciBall Types (Scope.ciImp (Scope.ciEntry (Ar+1) 0 (q+1))
    (Scope.ciImp (Scope.ciEntry (Filter+1) 0 (u+1))
    (Scope.ciImp (Scope.ciEntry (High+1) 0 (q+1))
    (Scope.ciImp (Scope.ciEntry (Cap+1) 0 (q+1))
    (Scope.ciBex (Bit+1) (Scope.ciBex (Hist+2) (Scope.ciSome (Scope.ciAnd (Written_code (Tape+4) (Inputs+4) (h+4) 1 (n+4) (Nxt+4) (Bit+4) 2 (l+4) (k+4) (t+4) (u+4) 3 (s+4))
    (Scope.ciAnd (Contact_code (Zero+4) (Bit+4) (h+4) (n+4) (l+4) (k+4) (t+4) (u+4) 3 (s+4) 2 (Raw+4) 1 0)
    (Scope.ciAnd (Progress_code (Zero+4) (Bit+4) (Edges+4) (Reach+4) (Score+4) (First+4) (Hist+4) (Len+4) (Nxt+4) (flag+4) (want+4) 0 2 1)
    (Scope.ciBex (I+4) (Scope.ciBex (I+5) (Scope.ciSome (Scope.ciSome (Scope.ciAnd (Scope.ciOrdered 3 (Zero+8) 5)
    (Scope.ciAnd (Scope.ciOrdered 2 (Zero+8) (h+8))
    (Scope.ciAnd (val_code (Score+8) 3 1)
    (Scope.ciAnd (val_code (Score+8) 2 0)
    (Scope.ciMem 1 0)))))))))))))))))))) (fun _ _ _ => Iff.rfl)

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
