import IU13BMountNearDuoSheetReaderStockReflect
import IU13BMountNearDuoSheetReaderRepBounded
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

include fold pa loc in
theorem Counted.local_rank : Local M (M.app f P) := by
  obtain ⟨j',el,_,_⟩ := fold.inverse pa
  have w := (fold.mem fold.cut.hull.nat pa).mpr loc.nat
  rw [fold.cut.omega] at w
  exact loc.down el (fold.section_trans pa loc.trans) w

include fold pa loc qp kp rp ep tp in
theorem Counted.terms (terms' : Terms M Q κ ρ E T) :
    Terms M (M.app f Q) (M.app f κ) (M.app f ρ) (M.app f E) (M.app f T) := by
  let row : Nat → M.obj := push Q (push κ (push ρ (push E (fun _ => T))))
  have ok : ∀ i, UnderRank M A P (row i) :=
    cons_rank qp (cons_rank kp (cons_rank rp (cons_rank ep (fun _ => tp))))
  apply (stock_exact (Counted.local_rank fold pa loc) ((fold.mem qp.1 pa).mpr qp.2)
    ((fold.mem rp.1 pa).mpr rp.2) ((fold.mem ep.1 pa).mpr ep.2) ((fold.mem tp.1 pa).mpr tp.2)).mp
  exact (fold.clause pa loc.trans ci_stock_law 4 row tp ok).mpr
    ((stock_exact loc qp.2 rp.2 ep.2 tp.2).mpr terms')

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


