import IU13BMountNearDuoSheetReaderTurn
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

def Agrees (N : ZFCModel.{0}) (U Hist Len Tape Prev Lens Words Subs Inputs : N.obj) :=
  ∀ h, N.mem h Hist → ∃ n, N.mem n U ∧ ∃ A, N.mem A U ∧ ∃ V, N.mem V U ∧
    ∃ L, N.mem L U ∧ ∃ W, N.mem W U ∧ ∃ S, N.mem S U ∧ ∃ X, N.mem X U ∧
    Val N Len h n ∧ Val N Tape h A ∧ Val N Prev h V ∧ Val N Lens h L ∧
    Val N Words h W ∧ Val N Subs h S ∧ Val N Inputs h X ∧
    ∀ j, N.mem j n → ∀ z, N.mem z U → N.atPair A j z →
    ∀ i, N.mem i U → ∀ l, N.mem l U → ∀ k, N.mem k U → ∀ t, N.mem t U →
    ∀ u, N.mem u U → ∀ w, N.mem w U → ∀ b, N.mem b U → ∀ s, N.mem s U →
      PacketAt N z i l k t u w b s → Val N L j k ∧ Val N W j t ∧ Val N S j w ∧
        Val N X j b ∧ (n = N.succ j → V = u)

theorem agrees_code (Hist Len Tape Prev Lens Words Subs Inputs : Nat) :
    Scope.codesIn (fun N U r => Agrees N U (r Hist) (r Len) (r Tape) (r Prev) (r Lens) (r Words) (r Subs) (r Inputs)) := by
  exact Scope.changeCode (Scope.ciBall Hist (Scope.ciSome (Scope.ciSome (Scope.ciSome (Scope.ciSome (Scope.ciSome (Scope.ciSome (Scope.ciSome (Scope.ciAnd (val_code (Len+8) 7 6)
    (Scope.ciAnd (val_code (Tape+8) 7 5)
    (Scope.ciAnd (val_code (Prev+8) 7 4)
    (Scope.ciAnd (val_code (Lens+8) 7 3)
    (Scope.ciAnd (val_code (Words+8) 7 2)
    (Scope.ciAnd (val_code (Subs+8) 7 1)
    (Scope.ciAnd (val_code (Inputs+8) 7 0)
    (Scope.ciBall 6 (Scope.ciAll (Scope.ciImp (Scope.ciEntry 7 1 0)
    (Scope.ciAll (Scope.ciAll (Scope.ciAll (Scope.ciAll (Scope.ciAll (Scope.ciAll (Scope.ciAll (Scope.ciAll (Scope.ciImp (packet_code 8 7 6 5 4 3 2 1 0)
    (Scope.ciAnd (val_code 13 9 5)
    (Scope.ciAnd (val_code 12 9 4)
    (Scope.ciAnd (val_code 11 9 2)
    (Scope.ciAnd (val_code 10 9 1)
    (Scope.ciImp (next_code 9 16)
    (Scope.ciEq 14 3))))))))))))))))))))))))))))))))) (fun _ _ _ => Iff.rfl)

theorem lift_agrees {Hist Len Tape Prev Lens Words Subs Inputs : M.obj}
    (el : Elementary M X P f) (tx : M.isTrans X) (tp : M.isTrans P)
    (h0 : M.mem Hist X) (h1 : M.mem Len X) (h2 : M.mem Tape X) (h3 : M.mem Prev X) (h4 : M.mem Lens X) (h5 : M.mem Words X) (h6 : M.mem Subs X) (h7 : M.mem Inputs X)
    (law : Agrees M X Hist Len Tape Prev Lens Words Subs Inputs) :
    Agrees M P (M.app f Hist) (M.app f Len) (M.app f Tape) (M.app f Prev) (M.app f Lens) (M.app f Words) (M.app f Subs) (M.app f Inputs) := by
  let row : Nat → M.obj := push Hist (push Len (push Tape (push Prev (push Lens (push Words (push Subs (fun _ => Inputs)))))))
  have valid : ∀ i, M.mem (row i) X := push_read h0 (push_read h1 (push_read h2 (push_read h3 (push_read h4 (push_read h5 (push_read h6 (fun _ => h7)))))))
  exact (transport_local (agrees_code 0 1 2 3 4 5 6 7) el tx tp 7 row h7 (fun i _ => valid i)).mp law

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
