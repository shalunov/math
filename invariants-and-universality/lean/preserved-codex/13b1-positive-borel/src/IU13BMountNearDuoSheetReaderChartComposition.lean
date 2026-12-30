import IU13BMountNearDuoSheetReaderChartCode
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
variable {τ₀ w₀ models labels N : M.obj} {r₂ r₃ : Loom.GStarRound M}
variable {charts models' labels' charts' : M.obj}

def Chained (M : ZFCModel.{0}) (Z n f g h : M.obj) :=
  (n = M.empty ∧ h = g) ∨
    (n ≠ M.empty ∧ ∀ a, M.mem a Z → M.app h a = M.app g (M.app f a))

theorem chart_lift
    (located : BasedSource e₁ Γ Catalog d (M.app V μ) τ₀ w₀ X r₁.l r₃.k r₃.s r₃.t r₃.w τ H)
    (seed : PlaySeed p₀ I₀ E₀ Γ Catalog Table d u R μ V τ₀ w₀)
    (old : r₁.l ≠ M.empty → ChartAt e₁ Γ Catalog d (M.app V μ) X H f r₃.k r₃.s r₃.t r₃.w)
    (delay : Current.Delay M D S Γ Tree)
    (stable : Stable a₁) (ht : M.mem (triple M νL) (M.succ θ))
    (now : Tracked p₀ I₀ E₀ E U T Z O P F h₀ r₁ i)
    (entry : SelectedEntry p₀ F P h₀ r₁ r₃ i τ)
    (high : AcrossCovers a₁ (M.succ (M.succ r₃.k)) c (Face.oneDown Branch.query))
    (cut : CommonCut M δ i X P τ β C B)
    (rd : M.mem ρ δ) (encl : Encloses M P M.omega ρ L) (lp : M.mem L P)
    (arrow : RelativeMap M C B Y j τ ρ L l t)
    (land : Landed M X P C Y j τ ρ (M.app F (M.app W δ)) l t L N g)
    (ac : M.mem A C) (col : Column M B c (M.app a₁.enc M.empty) (key a₁ r₁.k) (M.app e₁.payload r₃.w) A)
    (hit : M.mem r₁.u (M.app g A)) :
    ∃ h, Chained M (M.app V μ) r₁.l f g h ∧ LiftedWord p₀ I₀ E₀ Γ Catalog Table d u R μ V N h i r₁ (M.app g H) := by

  obtain ⟨Q,q,st,home⟩ := seed.anchor
  rcases located with ⟨zero,zk,es,et,ew,etau,eq,he⟩ | ⟨nz,_⟩
  · subst X H w₀ τ₀
    obtain ⟨x,a,b,ans⟩ := seed.answer
    have prepared : ReadyReply e₁ νH r₃.k M.empty r₃.s r₃.t u d x τ r₃.w a b := by
      rwa [zk,es,et]
    obtain ⟨root,space,rest⟩ := revisit_initial delay stable ht st seed.room seed.data zk prepared
      now.valid now.room.work entry high cut rd encl lp arrow land ac col hit
    have lift := a₁.stages.mono a₁.inc.1.1 (below_top ans.1.small) ans.1.jump
    have shifted : MovingStage M δ W d (M.app V μ) N g :=
      ⟨root.cut.arrow,root.cut.target,fun _ ha => root.cut.fixed _ (lift _ ha),
        root.fix,root.small,space.work.lists⟩
    exact ⟨g,.inl ⟨zero,rfl⟩,((moving_stage_iff st home).mp shifted).1,space,rest⟩
  obtain ⟨m,vm,node,z,x,y,ξ,dt,ans⟩ := old nz
  have same := (map_at e₁.dm ans.dom).symm.trans (map_at e₁.dm entry.marked.dom)
  subst ξ
  obtain ⟨stage,room⟩ := (moving_stage_iff st home).mp m
  obtain ⟨h,comp,ok⟩ := revisit delay stable ht stage room seed.data vm node dt ans now.valid now.room.work
    entry high cut rd encl lp arrow land ac col hit
  exact ⟨h,.inr ⟨nz,comp⟩,ok⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

