import IU13BMountWitnessStatement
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

def RecordAt (a₀ : Materials M δ W θ Tower νL Pool Par) (k w β a : M.obj) :=
  ∃ η α τ B A s f, M.mem (nativeRankFour M (M.succ η)) β ∧
    Permuted a₀ k w β a η α τ B A s f

theorem sound (a₀ : Materials M δ W θ Tower νL Pool Par)
    (bt : M.mem β (M.succ θ)) (db : M.mem δ β) (kw : M.mem k M.omega)
    (packed : PacksFront M (M.app Tower β) δ (M.ordered (key a₀ (M.succ k)) w) (M.succ k) a query) :
    RecordAt a₀ k w β a := by
  obtain ⟨A,_,fr,ok⟩ := packed
  obtain ⟨η,_,i,_,α,_,τ,_,L,_,H,_,Sm,_,Vt,_,n,_,B,_,b,_,layers,rfl,rfl,word,body⟩ :=
    query_iff.mp ok
  obtain ⟨gap,de,rfl,ad,ina,ta,rfl,rfl,rfl,rfl⟩ := (strata_iff a₀ bt db).mp layers
  obtain ⟨p,_,S,_,C,_,s,_,f,_,pl,valid,bundle,spell,_,inside,row⟩ := body
  have pk := bundle_iff.mp bundle
  have nw := M.laws.infinity.1.2 _ (M.laws.infinity.1.2 _ kw)
  obtain ⟨am,pm,order⟩ := (spell_iff pk.1 nw).mp spell
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,su,_,_,cu,bu⟩ := inside
  exact ⟨η,α,τ,B,A,s,f,gap,(room (ordinal_le a₀.ord bt) gap).1,de,ad,ina,ta,word,am,pm,
    fun _ iq => map_at am (fr _ iq),order,p,S,C,pl,su,cu,bu,valid,pk,row⟩

theorem realized (bt : M.mem β (M.succ θ)) (db : M.mem δ β) (kw : M.mem k M.omega)
    (wt : M.mem w e.atoms.types)
    (packed : PacksFront M (M.app Tower β) δ (M.ordered (key a₀ (M.succ k)) w) (M.succ k) a query) :
    RealizedBelow e k w β a := by
  obtain ⟨_,_,_,_,_,_,_,_,perm⟩ := sound a₀ bt db kw packed
  exact perm.realizes bt kw wt

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
