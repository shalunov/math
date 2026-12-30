import IU13BMountNearDuoSheetReaderOntoReads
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
variable (fold : Counted M X A B f)
variable (pa : M.mem P A) (ka : M.mem κ A) (ra : M.mem ρ A) (ea : M.mem E A)
variable (fa : M.mem F A) (ha : M.mem H A) (ba : M.mem K A) (la : M.mem l A) (ta : M.mem t A)

variable (loc : Local M P)
variable (qp : UnderRank M A P Q) (kp : UnderRank M A P κ) (rp : UnderRank M A P ρ)
variable (ep : UnderRank M A P E) (fp : UnderRank M A P F) (tp : UnderRank M A P T)
variable (gp : UnderRank M A P G) (yp : UnderRank M A P Y) (wp : UnderRank M A P M.omega)
variable (jp : UnderRank M A P j)

def Diagonal (M : ZFCModel.{0}) (P Q κ G a x y : M.obj) :=
  ∃ h, M.mem h Q ∧ M.Map h κ Q ∧ (∀ i, M.mem i κ → M.atPair h i x) ∧
    ∃ z, M.mem z P ∧ z = M.ordered h a ∧ M.atPair G z y

theorem diagonal_exact (tr : M.isTrans P) (gp' : M.mem G P) :
    Diagonal M P Q κ G a x y ↔ FixedImage M Q κ G a x y := by
  exact ⟨fun ⟨h,hq,m,c,z,_,e,v⟩ => ⟨h,hq,m,c,z,e,v⟩,
    fun ⟨h,hq,m,c,z,e,v⟩ => ⟨h,hq,m,c,z,arg_left tr gp' v,e,v⟩⟩

theorem ci_diagonal :
    Scope.codesIn (fun M P v => Diagonal M P (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)) :=
  ciBex 0 (ciAnd (ciMap 0 2 1) (ciAnd (ciBall 2 (ciEntry 1 0 6))
    (ciSome (ciAnd (ciOrdered 0 1 5) (ciEntry 4 0 7)))))

include fold pa loc qp kp gp yp wp jp in
theorem Counted.constants (co : Constants M Q κ G M.omega Y j) :
    Constants M (M.app f Q) (M.app f κ) (M.app f G) M.omega (M.app f Y) (M.app f j) := by
  refine ⟨fold.map jp.1 qp.1 yp.1 co.map,?_⟩
  intro x' xq'
  obtain ⟨x,xa,xq,rfl⟩ := (fold.cut.graph.image qp.1).mp xq'
  have xp : UnderRank M A P x := ⟨xa,loc.trans _ qp.2 _ xq⟩
  have jxp : UnderRank M A P (M.app j x) := ⟨fold.value jp.1 xa co.map xq,
    loc.trans _ yp.2 _ (co.map.2 _ xq).1⟩
  let row : Nat → M.obj := push Q (push κ (push G (push M.omega (push x (fun _ => M.app j x)))))
  have ok : ∀ i, UnderRank M A P (row i) :=
    cons_rank qp (cons_rank kp (cons_rank gp (cons_rank wp (cons_rank xp (fun _ => jxp)))))
  have res : Diagonal M (M.app f P) (M.app f Q) (M.app f κ) (M.app f G)
      (M.app f M.omega) (M.app f x) (M.app f (M.app j x)) :=
    (fold.clause pa loc.trans ci_diagonal 5 row jxp ok).mpr
      ((diagonal_exact loc.trans gp.2).mpr (co.values x xq))
  rw [fold.cut.omega] at res
  rw [fold.eval jp.1 qp.1 yp.1 co.map xa xq]
  exact (diagonal_exact (fold.section_trans pa loc.trans) ((fold.mem gp.1 pa).mpr gp.2)).mp res

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


