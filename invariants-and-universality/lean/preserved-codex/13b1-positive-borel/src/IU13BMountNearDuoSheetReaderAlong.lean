import IU13BMountNearDuoSheetReaderFullIssued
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
structure Along (e₁ : Equipped a₁ Tree Subtype High Cap) (τ w R Z P f L : M.obj) : Prop where
  step : AtCut e₁ τ w R Z P f
  cut : M.isTrans L
  large : M.sub L (M.app f (M.app W τ))
  dx : M.mem δ Z
  rank : M.mem (M.app W δ) Z
  names : M.mem a₁.names Z
  codes : M.mem a₁.codes Z

variable (path : Along e₁ τ w R Z P f L)
include path

theorem Along.covered : M.sub L P := by
  have vd : M.mem (M.app W τ) (M.app W δ) :=
    (a₁.stages.2 _ (at_top _ _) _).mpr ⟨τ,path.step.below,fun _ a => a⟩
  exact fun _ h => path.step.target _ (path.step.arrow.1.2 _ (path.step.source _ path.rank _ vd)).1 _
    (path.large _ h)

theorem Along.keep_names (mn : M.mem m a₁.names) (mr : M.mem m L) :
    M.mem m (M.app f a₁.names) := by
  obtain ⟨n,D,nw,mm,domain⟩ := (a₁.finite _).mp mn
  have dw : M.sub D M.omega := by
    intro i id
    obtain ⟨l,_,p⟩ := domain _ id
    exact (pair_domain a₁.addr.enc p).2
  have dd := path.step.below
  obtain ⟨W',lev⟩ := a₁.stages.restrict a₁.inc.1.1 dd
  have top := a₁.stages.agree lev a₁.inc.1.1 (below_top dd) (at_top _ _)
  have vd : M.mem (M.app W τ) (M.app W δ) :=
    (a₁.stages.2 _ (at_top _ _) _).mpr ⟨τ,dd,fun _ b => b⟩
  have low : M.mem D (M.app W τ) := by
    rw [top]
    exact Rule5.rank_subset_mem lev (Rule5.rank_omega_mem path.step.strong lev) dw
  have du := (a₁.stages.trans a₁.inc.1.1 (at_top _ _)) _ vd _ low
  obtain ⟨S,space⟩ := M.map_space D (M.app W τ)
  have su := Rule5.Labels.space_rank a₁.inc a₁.stages du vd space
  have small := a₁.stages.mono a₁.inc.1.1 (at_top _ _) dd
  have sub : M.sub S a₁.names := by
    intro g gs
    have gm := (space g).mp gs
    exact (a₁.finite _).mpr ⟨n,D,nw,⟨gm.1,fun _ h =>
      ⟨small _ (gm.2 _ h).1,(gm.2 _ h).2⟩⟩,domain⟩
  have inX := path.step.source _ path.rank
  have ir := (path.step.arrow.sub_iff path.step.source path.step.target (inX _ su) path.names).mpr sub
  apply ir
  apply (elementary_full_function_space path.step.arrow path.step.source path.step.target (inX _ du)
    (inX _ vd) (inX _ su) space m (path.covered _ mr)).mpr
  rw [path.step.fixed _ low]
  refine ⟨mm.1,?_⟩
  intro i id
  have mp := (mm.2 _ id).2
  exact ⟨path.large _ (ordered_parts path.cut (path.cut _ mr _ mp)).2,mp⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
