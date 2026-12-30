import IU13BMountNearDuoSheetReaderWideConstants
import IU13BMountNearDuoSheetReaderIndexed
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
structure Landed (M : ZFCModel.{0}) (X P C Y j d ρ K l t L N g : M.obj) : Prop where
  arrow : Elementary M X N g
  trans : M.isTrans N
  fixed : ∀ i, M.mem i d → M.app g i = i
  jump : M.sub ρ (M.app g d)
  shared : M.sub L N
  read : ∀ x, M.mem x C → ∀ y, M.mem y L → (M.mem y (M.app g x) ↔ M.mem y (M.app j x))
  records : ∃ I J D A E F H S T R G, M.mem E K ∧ M.mem F K ∧ M.mem H K ∧ M.mem S K ∧
    Derived.LocalKit M P C Y j d ρ I J D A E F H ∧ LayerRead M C j ρ S ∧
    SourceTables M P d ρ E F H S l t ∧ AgreeOn M P X d d ∧
    Plane M X d ρ E F H T R N G ∧ Constants M X d G M.omega N g

theorem land (dst : LocalStage M X) (src : LocalStage M P)
    (cx : M.sub C X) (cp : M.sub C P)
    (large : Shelters M X β C) (small : Shelters M P β C)
    (bound : Bounds M C) (low : Los.Selects M C d) (high : Los.Selects M X d)
    (arrow : RelativeMap M C B Y j d ρ L l t)
    (span : Derived.IndexedSpan M C d ρ j C L) (wr : M.mem M.omega ρ)
    (tables : BookTables M X P C Y j d ρ K l t) :
    ∃ N g, Landed M X P C Y j d ρ K l t L N g := by
  obtain ⟨I,J,D,A,E,F,H,S,ek,fk,hk,sk,kit,bk,tab,agree⟩ := tables
  have dc := kit.crit
  have agree' := within_rank small cp dc dc
  obtain ⟨T,R,Z,G,f,m₀,el₀,co₀⟩ := Derived.later_plane tab src.loc src.bounds src.lists
    kit.source bound dc low wr agree'
  obtain ⟨T',R',N,G',g,m₁,el₁,co₁⟩ := Derived.later_plane tab src.loc src.bounds src.lists
    dst.loc dst.bounds (cx _ dc) high wr agree
  obtain ⟨fix,jump,_,test⟩ := local_test arrow span kit m₀ el₀ co₀ wr
  have eq {x} (inc : M.mem x C) :=
    wide_constants tab src small large wr cp cx m₀ m₁ el₀ el₁ co₀ co₁ inc
  have read x (xx : M.mem x C) y (yl : M.mem y L) :
      M.mem y (M.app g x) ↔ M.mem y (M.app j x) := by
    rw [←eq xx]
    exact test _ xx _ yl
  refine ⟨N,g,el₁,m₁.trans,fun i id => (eq (kit.source.trans _ dc _ id)).symm.trans (fix i id),
    by rwa [←eq dc],?_,read,I,J,D,A,E,F,H,S,T',R',G',ek,fk,hk,sk,kit,bk,tab,agree,m₁,co₁⟩
  obtain ⟨U,h,_,hc,_,_,all⟩ := span
  obtain ⟨V,vc,hv,tv⟩ := bound _ hc
  have tr := arrow.elem.map_trans arrow.trans vc tv
  have hh := (arrow.elem.mem_iff hc vc).mpr hv
  intro y yl
  obtain ⟨_,_,_,hit⟩ := all _ yl
  exact m₁.trans _ (el₁.1.2 _ (cx _ vc)).1 _
    ((read _ vc _ yl).mpr (edge_mem tr hh hit))
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
