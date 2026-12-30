import IU13BMountNearDuoSheetReaderGuarded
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

theorem StageLevel.returns (at₀ : StageLevel p₀ I₀ E₀ d u R Z X f) :
    Returns e₁ d u R Z X f (M.app W d) := by
  have m := at₀.cut
  have k := at₀.kit
  have vd : M.mem (M.app W d) (M.app W δ) :=
    (a₁.stages.2 _ (at_top _ _) _).mpr ⟨d,m.below,fun _ h => h⟩
  have tr := a₁.stages.trans a₁.inc.1.1 (below_top m.below)
  refine ⟨⟨m,tr,?_,k.stock.dx,k.rank,k.names,k.codes⟩,at₀.fix,at₀.small⟩
  intro x small
  have up := image_mem m.arrow m.source m.target (m.source _ k.rank _ vd) small
  rwa [m.fixed _ small] at up

theorem Guarded.empty_reach (now : Guarded p₀ I₀ E₀ d u R Z X f h₀ r₁ i)
    (blank : M.mem (Policies.blank M) Tree) (zero : r₁.k = M.empty) (Γ : M.obj) :
    ShiftNode e₁ f Γ r₁.k r₁.s r₁.t M.empty r₁.u := by
  have m := now.stage.cut
  have tree := now.stage.kit.stock.tree
  have zx := m.source _ tree _ blank
  have live := image_mem m.arrow m.source m.target tree blank
  unfold Policies.blank at zx live
  have z := (m.nat M.laws.infinity.1.1).2
  rw [image_ordered m.arrow m.source m.target zx,
    image_ordered m.arrow m.source m.target (ordered_parts m.source zx).1,z] at live
  obtain ⟨s,t,η,H,S,C,B,g,eq,rh,ss,lc,pb,gm,sl,truth,_⟩ := now.low zero
  unfold ShiftNode
  rw [zero,s,t]
  refine ⟨M.empty,Calculus.empty_map M _,?_,live,η,H,S,C,B,g,eq,rh,ss,lc,pb,gm,sl,truth⟩
  rw [z]
  exact fun _ h => h

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
