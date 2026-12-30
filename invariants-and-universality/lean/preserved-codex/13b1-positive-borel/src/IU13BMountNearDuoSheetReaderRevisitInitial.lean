import IU13BMountNearDuoSheetReaderRevisit
import IU13BMountNearDuoSheetReaderInitialLand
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
variable {N : M.obj} {r₃ : Loom.GStarRound M}
theorem revisit_initial (delay : Current.Delay M D S Γ Tree)
    (stable : Stable a₁) (ht : M.mem (triple M νL) (M.succ θ))
    (old : StageLevel p₀ I₀ E₀ d u R (M.app V μ) P' f)
    (room : StageRoom M δ θ μ V (M.app V μ))
    (data : PadData e₁ Γ νH Catalog Table (M.app V μ))
    (zero : r₃.k = M.empty)
    (ans : ReadyReply e₁ νH r₃.k M.empty r₃.s r₃.t u d x τ r₃.w a b)
    (now : Guarded p₀ I₀ E₀ E U T Z P F h₀ r₁ i)
    (issuer : LocalStage M P)
    (entry : SelectedEntry p₀ F P h₀ r₁ r₃ i τ)
    (high : AcrossCovers a₁ (M.succ (M.succ r₃.k)) c (Face.oneDown Branch.query))
    (cut : CommonCut M δ i (M.app V μ) P τ β C B)
    (rd : M.mem ρ δ) (encl : Encloses M P M.omega ρ L) (lp : M.mem L P)
    (arrow : RelativeMap M C B Y j τ ρ L l t)
    (land : Landed M (M.app V μ) P C Y j τ ρ (M.app F (M.app W δ)) l t L N g)
    (ac : M.mem A C) (col : Column M B c (M.app a₁.enc M.empty) (key a₁ r₁.k) (M.app e₁.payload r₃.w) A)
    (hit : M.mem r₁.u (M.app g A)) :
    LiftedWord p₀ I₀ E₀ Γ Catalog Table τ r₃.w A μ V N g i r₁ (M.app g M.empty) := by
  have tx := old.cut.source
  have ax := tx _ cut.cp _ ac
  have an := ans.1
  obtain ⟨next,space⟩ := initial_land old room issuer an.jump an.small an.inc an.ready rd
    now.stage.small encl lp arrow land ax
  have eq := ((wide_iff room.cm.1.1 room.lev (at_top _ _)).mp cut.wb).2.trans
    (room.lev.agree a₁.stages room.cm.1.1 (below_top room.dm) (below_top an.small))
  rw [eq] at col
  have sub : M.sub A (M.app W δ) := fun _ ha =>
    a₁.stages.mono a₁.inc.1.1 (at_top _ _) an.small _ ((col _).mp ha).1
  have low := (land.arrow.sub_iff tx land.trans ax old.kit.rank).mpr sub _ hit
  have book := now.book
  obtain ⟨_,kw,tm,_,_,_,_,sm,_⟩ := now.move.legal
  have bit : (shiftedAtoms e₁ F).X = M.two := by
    change M.app F e₁.atoms.X = _
    rw [e₁.bx]
    exact (now.stage.cut.nat (M.laws.infinity.1.2 _ (M.laws.infinity.1.2 _ M.laws.infinity.1.1))).2
  rw [bit] at sm
  obtain ⟨m,mark,mb⟩ := (e₁.auth _ _ _).mp book.node
  have st := old.kit.stock
  have ent := next.returns.toAlong.retain_rank book.below (M.laws.infinity.1.2 _ kw)
    book.original low book.key
  have hn := next.cut.node next.kit.under st.data.d11 st.power ent book.node
  refine ⟨next,space,data,ent,hn,?_⟩
  have vm : M.Map M.empty r₃.k Γ := by rw [zero]; exact Calculus.empty_map M _
  have law := base_law (e := e₁) delay entry.atIndex.arity vm an.lowerMap an.lowerTuple ht kw sm tm
    mark an.small an.inc (fixed_key stable an.small an.inc kw) an.lowerTruth high col
  obtain ⟨H,hm,sb,hn,η,J,Sat,L',B',g',eq',rh,ss,lc,pb,gm,sl,truth⟩ :=
    shift next.cut st next.kit.under kw data.gx st.data.d0 mark law hit ent mb
  have pm := image_map next.cut.arrow tx land.trans next.cut.types st.power next.cut.pay e₁.pm
  have same := (map_at pm pb).symm.trans (map_at pm ent.2.2.2)
  exact ⟨H,_,_,hm,sb,rfl,rfl,hn,η,J,Sat,L',B',g',eq',rh,ss,lc,pb,gm,sl,truth,m,by rwa [same]⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

