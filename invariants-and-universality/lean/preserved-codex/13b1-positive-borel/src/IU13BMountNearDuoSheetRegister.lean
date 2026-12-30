import IU13BMountNearDuoSheetIssue
import IU13BMountWidthExtend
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

def RowsFor (N : ZFCModel.{0}) (R Types Dom Ar Pay d q : N.obj) :=
  ∀ v, N.mem v R → N.mem v Types ∧ N.atPair Ar v q ∧
    ∃ i, N.mem i d ∧ N.atPair Dom v i ∧ ∃ b, N.atPair Pay v b ∧ v = N.ordered i (N.ordered q b)

theorem rowsFor_code (R Types Dom Ar Pay d q : Nat) :
    Scope.codesIn (fun N _ r => RowsFor N (r R) (r Types) (r Dom) (r Ar) (r Pay) (r d) (r q)) := by
  refine Scope.ciChange (Scope.ciBall R (Scope.ciAnd (Scope.ciMem 0 (Types+1))
    (Scope.ciAnd (Scope.ciEntry (Ar+1) 0 (q+1))
    (Scope.ciBex (d+1) (Scope.ciAnd (Scope.ciEntry (Dom+2) 1 0)
    (Scope.ciSome (Scope.ciSome (Scope.ciAnd (Scope.ciEntry (Pay+4) 3 1)
    (Scope.ciAnd (Scope.ciOrdered 3 2 0)
    (Scope.ciOrdered 0 (q+4) 1)))))))))) ?_
  intro N U tr r mem
  constructor
  · intro H v vr
    obtain ⟨vt,ar,i,id,vd,b,_,a,_,vb,eq,eq'⟩ := H v vr
    change v = N.ordered i a at eq
    change a = N.ordered (r q) b at eq'
    exact ⟨vt,ar,i,id,vd,b,vb,eq.trans (congrArg (N.ordered i) eq')⟩
  intro H v vr
  obtain ⟨vt,ar,i,id,vd,b,vb,eq⟩ := H _ vr
  have ax := (ordered_parts tr ((congrArg (fun z => N.mem z U) eq).mp (tr _ (mem R) _ vr))).2
  exact ⟨vt,ar,i,id,vd,b,(ordered_parts tr ax).2,_,ax,vb,eq,rfl⟩

theorem lift_rowsFor {R Types Dom Ar Pay d q : M.obj}
    (el : Elementary M X P f) (tx : M.isTrans X) (tp : M.isTrans P)
    (h0 : M.mem R X) (h1 : M.mem Types X) (h2 : M.mem Dom X) (h3 : M.mem Ar X) (h4 : M.mem Pay X) (h5 : M.mem d X) (h6 : M.mem q X)
    (law : RowsFor M R Types Dom Ar Pay d q) :
    RowsFor M (M.app f R) (M.app f Types) (M.app f Dom) (M.app f Ar) (M.app f Pay) (M.app f d) (M.app f q) := by
  let row : Nat → M.obj := push R (push Types (push Dom (push Ar (push Pay (push d (fun _ => q))))))
  have valid : ∀ i, M.mem (row i) X := push_read h0 (push_read h1 (push_read h2 (push_read h3 (push_read h4 (push_read h5 (fun _ => h6))))))
  exact (transport_local (rowsFor_code 0 1 2 3 4 5 6) el tx tp 6 row h6 (fun i _ => valid i)).mp law

end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
