import IU13BMountNearDuoSheetReaderStockReflect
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

def GridAt (M : ZFCModel.{0}) (κ L g : M.obj) :=
  ∀ p, M.mem p g → ∃ i x, M.mem i κ ∧ M.mem x L ∧ p = M.ordered i x

theorem grid_at (k l g : Nat) :
    Scope.codesIn (fun M _ q => GridAt M (q k) (q l) (q g)) := by
  apply changeCode (ciBall g (ciBex (k+1) (ciBex (l+2) (ciOrdered 2 1 0))))
  intro V H row
  constructor
  · intro p t tg
    obtain ⟨i,ik,x,xl,e⟩ := p t tg
    exact ⟨i,x,ik,xl,e⟩
  intro p t tg
  obtain ⟨i,x,ik,xl,e⟩ := p t tg
  exact ⟨i,ik,x,xl,e⟩

def GridLaw (M : ZFCModel.{0}) (P Q Y κ L : M.obj) :=
  ∀ g, M.mem g P → GridAt M κ L g → (M.mem g Q ↔ M.mem g Y)

theorem ci_grid_law :
    Scope.codesIn (fun M P v => GridLaw M P (v 0) (v 1) (v 2) (v 3)) :=
  ciAll (ciImp (grid_at 3 4 0) (ciIff (ciMem 0 1) (ciMem 0 2)))

include fold pa loc qp kp yp in
theorem Counted.compatible (lp : UnderRank M A P L) (a₀' : AgreeOn M Q Y κ L) :
    AgreeOn M (M.app f Q) (M.app f Y) (M.app f κ) (M.app f L) := by
  let row : Nat → M.obj := push Q (push Y (push κ (fun _ => L)))
  have ok : ∀ i, UnderRank M A P (row i) :=
    cons_rank qp (cons_rank yp (cons_rank kp (fun _ => lp)))
  have k : GridLaw M (M.app f P) (M.app f Q) (M.app f Y) (M.app f κ) (M.app f L) :=
    (fold.clause pa loc.trans ci_grid_law 3 row lp ok).mpr (fun g _ => a₀' g)
  have tr := fold.section_trans pa loc.trans
  intro g h
  exact ⟨fun a => (k g (tr _ ((fold.mem qp.1 pa).mpr qp.2) _ a) h).mp a,
    fun a => (k g (tr _ ((fold.mem yp.1 pa).mpr yp.2) _ a) h).mpr a⟩

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
