import IU13BMountWitnessCells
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

theorem RecordAt.pack (rc : RecordAt a₀ k w β a)
    (bt : M.mem β (M.succ θ)) (db : M.mem δ β) (kw : M.mem k M.omega) :
    PacksFront M (M.app Tower β) δ (M.ordered (key a₀ (M.succ k)) w) (M.succ k) a query := by
  obtain ⟨η,α,τ,B,A,s,f,gap,eb,de,ad,ina,ta,word,am,pm,fr,ord,cert⟩ := rc
  obtain ⟨p,S,C,pl,su,cu,bu,valid,pk,row⟩ := cert
  have ob := ordinal_le a₀.ord bt
  have tr := a₀.lev.trans a₀.ord bt
  have sb := (room ob gap).2.1
  have st := below_top (below_le a₀.ord bt sb)
  have qw := M.laws.infinity.1.2 _ kw
  have nw := M.laws.infinity.1.2 _ qw
  have td := a₀.inc.1.1.1 _ ad _ ta
  have nm := a₀.lev.ordinals a₀.ord st _ ((ordinal_le a₀.ord st).1 _ (below_top de) _
    (a₀.inc.1.1.1 _ a₀.inc.2.1 _ nw))
  have inH := a₀.lev.mono a₀.ord bt sb
  have nat := a₀.lev.ordinals a₀.ord bt
  refine ⟨A,graph a₀ bt gap de (M.omega_ord.1 _ nw) am,?_,query_iff.mpr ?_⟩
  · intro i iq
    rw [←fr _ iq]
    exact (am.2 _ (below_top iq)).2
  refine ⟨η,nat _ eb,_,nat _ sb,α,nat _ (ob.1 _ db _ ad),τ,nat _ (ob.1 _ db _ td),
    _,level_mem a₀.lev bt eb,_,level_mem a₀.lev bt sb,_,at_low a₀ bt db ad,_,at_low a₀ bt db td,
    _,inH _ nm,B,inH _ bu,_,pair_high a₀ bt gap nm bu,?_,rfl,rfl,word,?_⟩
  · exact (strata_iff a₀ bt db).mpr ⟨gap,de,rfl,ad,ina,ta,rfl,rfl,rfl,rfl⟩
  exact ⟨p,tr _ (level_mem a₀.lev bt eb) _ pl,S,inH _ su,C,inH _ cu,s,bounded_permutation a₀ bt db nw pm,
    f,graph a₀ bt gap de (fun _ h => h) pk.1,pl,valid,bundle_iff.mpr pk,(spell_iff pk.1 nw).mpr
    ⟨am,pm,ord⟩,cells a₀ st de ad ta nw pl su cu bu row⟩

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
