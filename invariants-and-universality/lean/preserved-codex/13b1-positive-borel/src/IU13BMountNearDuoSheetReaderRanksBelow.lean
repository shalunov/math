import IU13BMountNearDuoSheetReaderIssuerRank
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
variable {Q Q' H' b' : M.obj}

theorem at_rank (hist : History M X b H) (ib : M.mem i b)
    (r : WideRank M X i B) : M.atPair H i B := by
  have ix := hist.trans _ hist.height _ ib
  obtain ⟨H',h',top⟩ := wide_history hist.trans (ord_mem hist.ord ib) ix r
  have hi := hist.lower ib
  obtain ⟨Z',hz⟩ := hist.exists_at (below_top ib)
  have sub := hi.common h' hz top
  have sub' := h'.common hi top hz
  have eq := M.laws.ext Z' B (fun z =>
    ⟨fun h => sub _ h (hist.trans _ (edge_mem hist.trans hist.book hz) z h),
     fun h => sub' _ h (hist.trans _ (edge_mem hist.trans h'.book top) z h)⟩)
  rwa [←eq]

theorem history_contains (hist : History M X b H) (top : M.atPair H b B) : M.sub b B := by
  obtain ⟨U,test⟩ := M.cut b (M.env H)
    (fun v => ∀ C, M.atPair (v 1) (v 0) C → ¬M.sub (v 0) C) (by sets16410)
  change ∀ y, M.mem y U ↔ M.mem y b ∧ ∀ C, M.atPair H y C → ¬M.sub y C at test
  have good x : ¬ M.mem x U := by
    intro xu
    obtain ⟨y,yu,least⟩ := M.laws.foundation _ (nonempty_set xu)
    obtain ⟨yb,h⟩ := (test _).mp yu
    obtain ⟨C,cy⟩ := hist.exists_at (below_top yb)
    apply h C cy
    intro z zy
    have zb := hist.ord.1 _ yb _ zy
    apply (hist.read (below_top yb) cy (hist.trans _ hist.height _ zb)).mpr
    by_contra miss
    exact least _ zy ((test _).mpr ⟨zb,fun A a sub => miss ⟨z,zy,A,a,sub⟩⟩)
  intro x xb
  apply (hist.read (at_top _ _) top (hist.trans _ hist.height _ xb)).mpr
  by_contra miss
  exact good x ((test _).mpr ⟨xb,fun C c sub => miss ⟨x,xb,C,c,sub⟩⟩)

theorem common_base (c : CommonCut M δ η X P τ β C B)
    (l : RegularCut M X b H Q) (r : RegularCut M P b' H' Q')
    (dl : M.mem δ b) (dr : M.mem δ b') :
    M.mem C Q ∧ M.mem C Q' ∧ M.mem B C ∧ M.isTrans B ∧ M.sub τ B ∧
    M.atPair H τ B ∧ M.atPair H' τ B := by
  have ib := l.hist.ord.1 _ dl _ c.bound
  have jb := r.hist.ord.1 _ dr _ c.bound
  have ta := at_rank l.hist (l.hist.ord.1 _ ib _ c.between) c.wb
  have tb := at_rank r.hist (r.hist.ord.1 _ jb _ c.between) c.wb'
  have ca := at_rank l.hist ib c.wc
  have cb := at_rank r.hist jb c.wc'
  refine ⟨(l.hist.below (at_top _ _) l.top ib ca).1,(r.hist.below (at_top _ _) r.top jb cb).1,
    (l.hist.below (below_top ib) ca c.between ta).1,l.hist.transitive (below_top (l.hist.ord.1 _ ib _ c.between)) ta,
    ?_,ta,tb⟩
  intro x xi
  have sub := (ord_mem l.hist.ord dl).1 _ c.bound _ c.between
  exact history_contains (l.hist.lower (l.hist.ord.1 _ dl _ sub)) ta _ xi

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
