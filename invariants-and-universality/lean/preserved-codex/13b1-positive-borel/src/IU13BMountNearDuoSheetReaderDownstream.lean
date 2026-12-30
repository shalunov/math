import IU13BMountNearDuoSheetReaderCapacityTransfer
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
variable {N Q Q' H' b' : M.obj}

def Downstream (M : ZFCModel.{0}) (Z Y N F H τ η k δ α A : M.obj) :=
  ∃ ρ B β C L U,
    IndexedRow M Z Y N F H τ η k ρ B ∧ Workshop M Z Y F H τ ρ δ β C L ∧
    RegularCut M N α U A ∧ M.mem (M.succ α) N ∧ M.mem ρ α ∧
    M.atPair U ρ L ∧ Capacity.Limit M N ρ

theorem local_next (l : Local M X) (bx : M.mem b X) : M.mem (M.succ b) X := by
  have eq : M.succ b = M.adjoin b b := M.laws.ext _ _ fun i =>
    (M.mem_succ b i).trans (M.adjoin_iff b b i).symm
  rw [eq]
  exact l.add _ bx _ bx

theorem downstream
    (sq : CutSquare M X Q Y A b α H J g)
    (p : RegularCut M P b' H' Q')
    (lx : Local M X) (lp : Local M P) (ly : Local M Y)
    (dx : M.mem δ b) (dp : M.mem δ b') (dy : M.mem δ α)
    (gs : GradeSupply M X M.omega δ) (rs : RegularSupply M P M.omega δ)
    (el : Elementary M Q (M.app g Q) k)
    (row : IndexedRow M Q Q' (M.app g Q) H H' τ η k ρ B)
    (c : HeldRanks M δ X P τ ρ β C L) (sub : M.sub L Y) :
    Downstream M Q Q' (M.app g Q) H H' τ η k δ α A := by
  have w := c.prepare sq.cut p dx dp lx lp gs rs
  have rd := w.below
  have drop := sq.later.hist.ord.1 _ dy _ rd
  obtain ⟨wr,_,atL,I,old,_⟩ := w.actual.2.2.2.2.2
  have wd := (ord_mem p.hist.ord dp).1 _ rd _ wr
  have wb := sq.cut.hist.ord.1 _ dx _ wd
  obtain ⟨U,src,sn,_⟩ := sq.target_cut ly wb (local_next lx sq.cut.hist.height)
  have into := landing_inclusion old sub sq.later drop sq.nested sq.trans
  exact ⟨ρ,B,β,C,L,U,row,w,src,sn,drop,w.target row el src drop p dp lp c.2.2.2.2.2.2.1 into⟩

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
