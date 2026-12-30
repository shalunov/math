import IU13BMountNearDuoSheetReaderDownTables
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
variable {κ Q : M.obj}
def InsideRep (M : ZFCModel.{0}) (P Q κ ρ E x : M.obj) :=
  ∃ g, M.mem g Q ∧ ∃ a, M.mem a ρ ∧ ∃ D, M.mem D P ∧ ∃ B, M.mem B P ∧
    M.sub D κ ∧ M.Map g D Q ∧ M.atPair E D B ∧ M.mem a B ∧ x = M.ordered g a

theorem ci_inside (q k l e z : Nat) :
    Scope.codesIn (fun M P r => InsideRep M P (r q) (r k) (r l) (r e) (r z)) :=
  ciBex q (ciBex (l+1) (ciSome (ciSome (ciAnd (ciSub 1 (k+4)) (ciAnd (ciMap 3 1 (q+4))
    (ciAnd (ciEntry (e+4) 1 0) (ciAnd (ciMem 2 0) (ciOrdered (z+4) 3 2))))))))

theorem rep_exact (tx : M.isTrans P) (ep : M.mem E P) :
    InsideRep M P Q κ ρ E x ↔ ShortRepresentative M κ Q Q E ρ x := by
  constructor
  · rintro ⟨g,gq,a,ar,D,_,B,_,s,m,edge,h,e⟩
    exact ⟨g,a,D,B,gq,ar,⟨s,LevyGraph.of_map m⟩,edge,h,e⟩
  rintro ⟨g,a,D,B,gq,ar,h,edge,ab,e⟩
  exact ⟨g,gq,a,ar,D,arg_left tx ep edge,B,edge_mem tx ep edge,h.1,h.2.map,edge,ab,e⟩

def StockLaw (M : ZFCModel.{0}) (P Q κ ρ E T : M.obj) :=
  ∀ x, M.mem x P → (M.mem x T ↔ InsideRep M P Q κ ρ E x)

theorem ci_stock_law : Scope.codesIn
    (fun M P r => StockLaw M P (r 0) (r 1) (r 2) (r 3) (r 4)) :=
  ciAll (ciIff (ciMem 0 5) (ci_inside 1 2 3 4 0))

theorem stock_exact (localP : Local M P) (qp : M.mem Q P)
    (rp : M.mem ρ P) (ep : M.mem E P) (tp : M.mem T P) :
    StockLaw M P Q κ ρ E T ↔ Terms M Q κ ρ E T := by
  have tr := localP.trans
  constructor
  · intro law x
    constructor
    · exact fun xt => (rep_exact tr ep).mp ((law _ (tr _ tp _ xt)).mp xt)
    intro rep
    have xp : M.mem x P := by
      obtain ⟨g,a,_,_,gq,ar,_,_,_,rfl⟩ := rep
      exact localP.ordered (tr _ qp _ gq) (tr _ rp _ ar)
    exact (law _ xp).mpr ((rep_exact tr ep).mpr rep)
  exact fun t x _ => (t x).trans (rep_exact tr ep).symm

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


