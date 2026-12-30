import IU13BMountNearDuoSheetReaderLocalStage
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
theorem wide_selects (h : Local M X) (bx : M.mem β X)
    (ina : RankInaccessibleAt M X β) (wb : M.mem M.omega β) (a : WideRank M X β C)
    (db : M.mem d β) (dc : M.mem d C) : Los.Selects M C d := by
  obtain ⟨H,reg⟩ := wide_cut h.toFragment bx ina wb a
  apply Los.selects_at_cut reg h wb dc
  intro f fx fm co
  apply (ina.2.2 _ db).1
  refine ⟨f,fx,fm,?_⟩
  intro x xb
  obtain ⟨i,id,hit⟩ := co _ xb
  exact ⟨i,_,id,(fm.2 _ id).1,(fm.2 _ id).2,hit⟩

theorem across_rank (cover : Shelters M X β C) (other : Shelters M P β C)
    (cx : M.sub C X) (cp : M.sub C P) (dc : M.mem d C) (lc : M.mem L C) :
    AgreeOn M P X d L := by
  obtain ⟨I,ic,prod⟩ := cover.2.2.1.products dc lc
  intro g h
  have sub : M.sub g I := fun p a => (prod p).mpr (h p a)
  exact ⟨fun gp => cx _ (other.2.2.2.1 _ ic _ gp sub),
    fun gx => cp _ (cover.2.2.2.1 _ ic _ gx sub)⟩

theorem within_rank (other : Shelters M P β C) (cp : M.sub C P)
    (dc : M.mem d C) (lc : M.mem L C) :
    AgreeOn M P C d L := by
  obtain ⟨I,ic,prod⟩ := other.2.2.1.products dc lc
  intro g h
  exact ⟨fun gp => other.2.2.2.1 _ ic _ gp (fun p a => (prod p).mpr (h p a)),
    fun gc => cp _ gc⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
