import IU13BMountNearDuoSheetReaderPaidLocal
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

def ReplyLaw (N : ZFCModel.{0}) (U Pool Codes δ Types Dom Ar Pay Subtype Filter ar p z K mark : N.obj) :=
  ∀ u, N.mem u Types → ∀ d, N.mem d δ → N.atPair Dom u d → N.atPair Ar u ar →
    ∀ b, N.mem b U → N.atPair Pay u b →
    ∀ v, N.mem v Pool → Paid N p z K v b →
    ∀ i, N.mem i d → ∀ h, N.mem h U → ∀ y, N.mem y U → N.sub y Codes →
    v = N.ordered i h → h = N.ordered ar y →
      N.mem v Types ∧ N.atPair Dom v i ∧ N.atPair Ar v ar ∧ N.atPair Pay v y ∧
      N.atPair Subtype v u ∧ (N.mem mark y → N.atPair Filter v u)

theorem replyLaw_code (Pool Codes δ Types Dom Ar Pay Subtype Filter ar p z K mark : Nat) :
    Scope.codesIn (fun N U r => ReplyLaw N U (r Pool) (r Codes) (r δ) (r Types) (r Dom) (r Ar) (r Pay) (r Subtype) (r Filter) (r ar) (r p) (r z) (r K) (r mark)) := by
  exact Scope.changeCode (Scope.ciBall Types (Scope.ciBall (δ+1) (Scope.ciImp (Scope.ciEntry (Dom+2) 1 0)
    (Scope.ciImp (Scope.ciEntry (Ar+2) 1 (ar+2))
    (Scope.ciAll (Scope.ciImp (Scope.ciEntry (Pay+3) 2 0)
    (Scope.ciBall (Pool+3) (Scope.ciImp (paid_code (p+4) (z+4) (K+4) 0 1)
    (Scope.ciBall 2 (Scope.ciAll (Scope.ciAll (Scope.ciImp (Scope.ciSub 0 (Codes+7))
    (Scope.ciImp (Scope.ciOrdered 3 2 1)
    (Scope.ciImp (Scope.ciOrdered 1 (ar+7) 0)
    (Scope.ciAnd (Scope.ciMem 3 (Types+7))
    (Scope.ciAnd (Scope.ciEntry (Dom+7) 3 2)
    (Scope.ciAnd (Scope.ciEntry (Ar+7) 3 (ar+7))
    (Scope.ciAnd (Scope.ciEntry (Pay+7) 3 0)
    (Scope.ciAnd (Scope.ciEntry (Subtype+7) 3 6)
    (Scope.ciImp (Scope.ciMem (mark+7) 0)
    (Scope.ciEntry (Filter+7) 3 6))))))))))))))))))))) (fun _ _ _ => Iff.rfl)

theorem lift_replyLaw {Pool Codes δ Types Dom Ar Pay Subtype Filter ar p z K mark : M.obj}
    (el : Elementary M X P f) (tx : M.isTrans X) (tp : M.isTrans P)
    (h0 : M.mem Pool X) (h1 : M.mem Codes X) (h2 : M.mem δ X) (h3 : M.mem Types X) (h4 : M.mem Dom X) (h5 : M.mem Ar X) (h6 : M.mem Pay X) (h7 : M.mem Subtype X) (h8 : M.mem Filter X) (h9 : M.mem ar X) (h10 : M.mem p X) (h11 : M.mem z X) (h12 : M.mem K X) (h13 : M.mem mark X)
    (law : ReplyLaw M X Pool Codes δ Types Dom Ar Pay Subtype Filter ar p z K mark) :
    ReplyLaw M P (M.app f Pool) (M.app f Codes) (M.app f δ) (M.app f Types) (M.app f Dom) (M.app f Ar) (M.app f Pay) (M.app f Subtype) (M.app f Filter) (M.app f ar) (M.app f p) (M.app f z) (M.app f K) (M.app f mark) := by
  let row : Nat → M.obj := push Pool (push Codes (push δ (push Types (push Dom (push Ar (push Pay (push Subtype (push Filter (push ar (push p (push z (push K (fun _ => mark)))))))))))))
  have valid : ∀ i, M.mem (row i) X := push_read h0 (push_read h1 (push_read h2 (push_read h3 (push_read h4 (push_read h5 (push_read h6 (push_read h7 (push_read h8 (push_read h9 (push_read h10 (push_read h11 (push_read h12 (fun _ => h13)))))))))))))
  exact (transport_local (replyLaw_code 0 1 2 3 4 5 6 7 8 9 10 11 12 13) el tx tp 13 row h13 (fun i _ => valid i)).mp law

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
