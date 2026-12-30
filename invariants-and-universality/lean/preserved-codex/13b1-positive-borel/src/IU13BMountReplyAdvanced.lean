import IU13BMountReplyFixedChoice
import IU13BMountReplyEtch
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
open IU13B1.NativeGstar IU13B1.NativeGstar.Rule5Mount
variable {r₂ : Loom.GStarRound M} {h' s' y' flag : M.obj}

structure Advanced (p₀ : Policy e₁ Clock νH) (h₀ : M.obj) (r₁ : Loom.GStarRound M)
    (f P w flag want x y : M.obj) : Prop where
  bit : M.mem x M.two
  hist : M.mem y (M.app f p₀.book.H)
  into : M.mem y P
  posted : Post M M.two (M.app f p₀.book.Ranked) (M.app f p₀.posts) (M.app f p₀.edges)
      (M.app f p₀.reach) (M.app f p₀.score)
      (NodeCode.offered M (M.app f h₀) (shiftAnswer M f r₁ w)) (M.app f h₀) (packet₀ (shiftAnswer M f r₁ w))
      (answered M (M.app f h₀) (shiftAnswer M f r₁ w))
  step : M.atPair (M.app f p₀.raw) (enterBit M (M.app f h₀) (shiftAnswer M f r₁ w) x) y
  edge : M.atPair (M.app f p₀.edges) (answered M (M.app f h₀) (shiftAnswer M f r₁ w)) (ready M y)
  reached : M.mem (ready M y) (M.app f p₀.reach)
  length : M.atPair (M.app f p₀.book.Length) y (M.succ r₁.n)
  written : Written M P (M.app f p₀.book.Tape) (M.app f p₀.book.Inputs) (M.app f h₀) y r₁.n
    (M.succ r₁.n) M.two x r₁.l r₁.k r₁.t (M.app f r₁.u) w r₁.s
  decrease : ∃ i j, M.atPair (M.app f p₀.score) (ready M y) i ∧
    M.atPair (M.app f p₀.score) (answered M (M.app f h₀) (shiftAnswer M f r₁ w)) j ∧ M.mem i j
  external : flag = M.empty → x = want
  internal : flag ≠ M.empty → M.atPair (M.app f p₀.first)
    (answered M (M.app f h₀) (shiftAnswer M f r₁ w)) (ready M y)

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
