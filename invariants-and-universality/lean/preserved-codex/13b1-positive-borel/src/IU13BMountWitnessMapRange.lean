import IU13BMountWitnessCompleteStrata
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

theorem graph (a₀ : Materials M δ W θ Tower νL Pool Par)
    (bt : M.mem β (M.succ θ)) (gap : M.mem (nativeRankFour M (M.succ η)) β)
    (de : M.mem δ η) (sub : M.sub D M.omega) (fm : M.Map f D (M.app Tower η)) :
    M.mem f (M.app Tower β) := by
  have ob := ordinal_le a₀.ord bt
  obtain ⟨eb,sb,_⟩ := room ob gap
  have hb := ob.1 _ gap _ (below_top (below_top (at_top M (M.succ (M.succ η)))))
  have st := below_top (below_le a₀.ord bt sb)
  have ht := below_top (below_le a₀.ord bt hb)
  have et := below_top (below_le a₀.ord bt eb)
  have use := a₀.lev.ordinals a₀.ord et
  have od := (ord_mem ob eb).1 _ de _ a₀.inc.2.1
  refine (a₀.lev.2 _ bt _).mpr ⟨_,hb,?_⟩
  intro y yf
  obtain ⟨i,id,rfl⟩ := fm.1 _ yf
  exact ordered_at a₀.lev st ht (at_top _ _) (at_top _ _)
    (use _ ((ord_mem ob eb).1 _ od _ (sub _ id))) (fm.2 _ id).1

theorem inside_stage (a₀ : Materials M δ W θ Tower νL Pool Par)
    (bt : M.mem β (M.succ θ)) (db : M.mem δ β) :
    M.sub (M.app W δ) (M.app Tower β) := by
  rw [←a₀.lev.agree a₀.stages a₀.ord (below_top (below_le a₀.ord bt db)) (at_top _ _)]
  exact a₀.lev.mono a₀.ord bt db

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
