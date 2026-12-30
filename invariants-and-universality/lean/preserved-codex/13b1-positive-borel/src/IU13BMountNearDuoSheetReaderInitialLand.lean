import IU13BMountNearDuoSheetReaderAfterOld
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
variable {N : M.obj}

theorem initial_land
    (old : StageLevel p₀ I₀ E₀ d u R (M.app V μ) P f)
    (room : StageRoom M δ θ μ V (M.app V μ))
    (issuer : LocalStage M X)
    (dt : M.mem d τ) (td : M.mem τ δ) (ina : Inaccessible M τ)
    (wt : M.mem w e₁.atoms.types)
    (rd : M.mem ρ δ) (rest : M.sub K (M.app W δ))
    (encl : Encloses M X M.omega ρ L) (lx : M.mem L X)
    (arrow : RelativeMap M C B Y j τ ρ L l t)
    (land : Landed M (M.app V μ) X C Y j τ ρ K l t L N g)
    (ax : M.mem A (M.app V μ)) :
    StageLevel p₀ I₀ E₀ τ w A (M.app V μ) N g ∧ StageRoom M δ θ μ V N := by
  have st := old.kit
  have m₀ := old.cut
  have tx := m₀.source
  have wx := tx _ m₀.types _ wt
  have below := a₁.stages.mono a₁.inc.1.1 (at_top _ _) td
  have low : M.sub (M.app W τ) (M.app V μ) := fun _ h => tx _ st.rank _ (below _ h)
  have under : Under a₁ τ := by
    intro x p hit
    obtain ⟨sm,pm⟩ := st.under _ _ hit
    have lift := a₁.stages.mono a₁.inc.1.1 (below_top td) dt
    exact ⟨lift _ sm,lift _ pm⟩
  have ctx : StageContext p₀ I₀ E₀ τ w A (M.app V μ) :=
    ⟨st.stock,st.rows,st.labels,st.stages,st.rank,st.names,st.codes,under,wx,ax⟩
  have fixed (x) (hx : M.mem x (M.app W τ)) : M.app g x = x := by
    rw [←room.lev.agree a₁.stages room.cm.1.1 (below_top room.dm) (below_top td)] at hx
    exact land.arrow.fix_level room.lev room.cm.1.1 ⟨ina.1,.inr ina.2.1⟩
      (below_top (room.cm.1.1.1 _ room.dm _ td)) land.trans land.fixed hx
  have at₀ : AtCut e₁ τ w A (M.app V μ) N g :=
    ⟨land.arrow,tx,land.trans,td,ina,low,fixed,ax,wx,m₀.types,m₀.dom,m₀.arity,m₀.pay,m₀.high,
      m₀.cap,m₀.subtype⟩
  obtain ⟨_,_,_,_,E,F,H,S,T,Q,G,ek,_,_,_,_,_,_,_,plane,constants⟩ := land.records
  have bd : Derived.BoundedPlane M δ W (M.app V μ) τ ρ E F H T Q N G g :=
    ⟨a₁.inc,a₁.stages,plane,land.arrow,constants,encl.1.1.1 _ arrow.above _ ina.2.1,
      td,rd,rest _ ek,st.stock.dx⟩
  obtain ⟨gf,gs⟩ := stage_height bd (rank_chain a₁.inc a₁.stages) st.rank (fun _ h => h)
    (a₁.stages.ordinals a₁.inc.1.1 (at_top _ _))
  have next : StageLevel p₀ I₀ E₀ τ w A (M.app V μ) N g := ⟨ctx,at₀,gf,gs⟩
  exact ⟨next,switched_room issuer room next encl lx arrow land ina.2.1⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

