import IU13BMountNearDuoSheetReaderInsideRead
import IU13BMountNearDuoSheetReaderDiagonal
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

include fold pa loc fp in
theorem Counted.read_iff (px : UnderRank M A P p) (qx : UnderRank M A P q) :
    ShortExtenderRead M (M.app f F) (M.app f p) (M.app f q) false ↔
      ShortExtenderRead M F p q false := by
  let row : Nat → M.obj := push F (push p (fun _ => q))
  have ok : ∀ i, UnderRank M A P (row i) := cons_rank fp (cons_rank px (fun _ => qx))
  rw [←inside_read_iff loc fp.2 px.2 qx.2,
    ←inside_read_iff (Counted.local_rank fold pa loc) ((fold.mem fp.1 pa).mpr fp.2)
      ((fold.mem px.1 pa).mpr px.2) ((fold.mem qx.1 pa).mpr qx.2)]
  exact fold.clause pa loc.trans (ci_inside_read 0 1 2) 2 row qx ok

include fold pa loc qp kp rp ep fp tp gp yp in
theorem Counted.carrier (big : Plane M Q κ ρ E F H T R Y G) :
    ∃ R', Carrier M (M.app f Q) (M.app f κ) (M.app f ρ) (M.app f E) (M.app f F)
        (M.app f T) R' (M.app f Y) (M.app f G) := by
  have m := fold.map gp.1 tp.1 yp.1 big.map
  refine read_carrier (fold.terms pa loc qp kp rp ep tp big.terms) m
    (fold.covers pa loc tp gp yp big.map big.onto) (fold.section_trans yp.1 big.trans) ?_
  intro a b at' bt
  obtain ⟨p,pA,pt,rfl⟩ := (fold.cut.graph.image tp.1).mp at'
  obtain ⟨q,qA,qt,rfl⟩ := (fold.cut.graph.image tp.1).mp bt
  have px : UnderRank M A P p := ⟨pA,loc.trans _ tp.2 _ pt⟩
  have qx : UnderRank M A P q := ⟨qA,loc.trans _ tp.2 _ qt⟩
  rw [fold.eval gp.1 tp.1 yp.1 big.map pA pt,fold.eval gp.1 tp.1 yp.1 big.map qA qt,
    fold.mem (fold.value gp.1 pA big.map pt) (fold.value gp.1 qA big.map qt),
    Counted.read_iff fold pa loc fp px qx]
  exact (big.edge _ _ pt qt).symm

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


