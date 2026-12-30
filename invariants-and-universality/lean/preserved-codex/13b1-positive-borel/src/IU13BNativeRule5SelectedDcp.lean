import IU13BNativeDcpVariableFields

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000

open IU16410 IU16410.ZFCModel
namespace IU13B1.RankClock
variable {V : ZFCModel.{0}}

/-- Membership, free-variable bound and truth at the original assignment. -/
def Rule5RegisteredTest (V : ZFCModel.{0}) (F q C S g R : V.obj) : Prop :=
  ∃ p, V.atPair R q p ∧ V.mem p C ∧ Rule5FreeInPrefix V F p q ∧ V.atPair S p g

def Rule5Tests (V : ZFCModel.{0}) (F q C S g Largest Inside Inacc Stretch : V.obj) : Prop :=
  Rule5RegisteredTest V F q C S g Largest ∧ Rule5RegisteredTest V F q C S g Inside ∧
  Rule5RegisteredTest V F q C S g Inacc ∧ Rule5RegisteredTest V F q C S g Stretch

/-- An exact read of the original preimage under dcp. -/
def Rule5DcpTables (V : ZFCModel.{0})
    (Tokens Rank Codes Dom Arity Payload Free Largest Inside Inacc Stretch Elastic : V.obj) : Prop :=
  ∃ Short D Rank₁ Arity₁ Payload₁ Elastic₁,
      V.Map D Tokens Short ∧ V.Map Rank₁ Short Rank ∧ V.Map Arity₁ Short V.omega ∧
      V.Map Payload₁ Short (V.power Codes) ∧
      (∀ z, V.mem z Elastic₁ ↔ V.mem z Short ∧
        Rule5ElasticToken V Payload₁ Arity₁ Largest Inside Inacc Stretch z) ∧
      (∀ u, V.mem u Elastic ↔ V.mem u Tokens ∧ ∃ z, V.atPair D u z ∧ V.mem z Elastic₁) ∧
      ∀ u, V.mem u Tokens → ∃ z q b,
        V.mem z Short ∧ V.atPair D u z ∧ V.atPair Arity u (V.succ q) ∧
        V.atPair Rank₁ z (V.app Dom u) ∧ V.atPair Arity₁ z q ∧ V.atPair Payload₁ z b ∧
        ∀ p, V.mem p b ↔ V.mem p (V.app Payload u) ∧ Rule5FreeInPrefix V Free p q

theorem rule5_dcp_tables
    {Tokens Rank Codes Dom Arity Payload Free Largest Inside Inacc Stretch : V.obj}
    (dm : V.Map Dom Tokens Rank) (am : V.Map Arity Tokens V.omega)
    (pm : V.Map Payload Tokens (V.power Codes))
    (su : ∀ u, V.mem u Tokens → ∃ q, V.mem q V.omega ∧ V.atPair Arity u (V.succ q)) :
    ∃ Elastic, Rule5DcpTables V Tokens Rank Codes Dom Arity Payload Free
      Largest Inside Inacc Stretch Elastic := by
  obtain ⟨Short,D,R,A,P,E,U,rest⟩ := native_actual_variable_dcp_elasticity
    (Free := Free) (Largest := Largest) (Inside := Inside) (Inacc := Inacc)
    (Stretch := Stretch) dm am pm su
  exact ⟨U,Short,D,R,A,P,E,rest⟩

/-- Restrict language and payload together, retaining the actual Tarski
assignment. Its graph need not live inside the evaluated rank. -/
theorem rule5_selected_dcp_truth
    {C S g T F q b : V.obj}
    (truth : ∀ p, V.mem p T ↔ V.mem p C ∧ V.atPair S p g)
    (cut : ∀ p, V.mem p b ↔ V.mem p T ∧ Rule5FreeInPrefix V F p q) :
    ∃ L, (∀ p, V.mem p L ↔ V.mem p C ∧ Rule5FreeInPrefix V F p q) ∧
      ∀ p, V.mem p b ↔ V.mem p L ∧ V.atPair S p g := by
  obtain ⟨L,e⟩ := V.cut C (push F (V.env q))
    (fun s => ∀ i, V.atPair (s 1) (s 0) i → V.mem i (s 2)) (by sets16410)
  change ∀ p, V.mem p L ↔ V.mem p C ∧ Rule5FreeInPrefix V F p q at e
  refine ⟨L,e,fun p => ?_⟩
  rw [cut,truth,e]
  exact ⟨fun ⟨⟨a,b⟩,c⟩ => ⟨⟨a,c⟩,b⟩,fun ⟨⟨a,c⟩,b⟩ => ⟨⟨a,b⟩,c⟩⟩

/-- Every elastic read returns the actual projected token, with its
predecessor arity and full truth cut. -/
theorem rule5_selected_elastic_iff
    {Tokens Rank Codes Dom Arity Payload Free Largest Inside Inacc Stretch Elastic
      u q C S g : V.obj}
    (tables : Rule5DcpTables V Tokens Rank Codes Dom Arity Payload Free
      Largest Inside Inacc Stretch Elastic)
    (am : V.Map Arity Tokens V.omega) (ut : V.mem u Tokens)
    (qw : V.mem q V.omega) (ua : V.atPair Arity u (V.succ q))
    (truth : ∀ p, V.mem p (V.app Payload u) ↔ V.mem p C ∧ V.atPair S p g) :
    V.mem u Elastic ↔ Rule5Tests V Free q C S g Largest Inside Inacc Stretch := by
  obtain ⟨_,_,_,_,_,_,dm,_,a₁,p₁,small,full,read⟩ := tables
  obtain ⟨z,q',b,zs,dz,aq,_,az,pz,cut⟩ := read u ut
  have eq := V.succ_inj (pair_domain a₁ az).2 qw
    ((map_at am aq).symm.trans (map_at am ua))
  subst q'
  obtain ⟨L,lang,actual⟩ := rule5_selected_dcp_truth truth cut
  have one (R : V.obj) :
      (∃ p, V.atPair R q p ∧ V.mem p b) ↔ Rule5RegisteredTest V Free q C S g R := by
    constructor
    · rintro ⟨p,reg,pb⟩
      obtain ⟨pl,ps⟩ := (actual p).mp pb
      exact ⟨p,reg,((lang p).mp pl).1,((lang p).mp pl).2,ps⟩
    · rintro ⟨p,reg,pc,pf,ps⟩
      exact ⟨p,reg,(actual p).mpr ⟨(lang p).mpr ⟨pc,pf⟩,ps⟩⟩
  constructor
  · intro e
    obtain ⟨_,z',dz',mem⟩ := (full _).mp e
    have ze := (map_at dm dz').symm.trans (map_at dm dz)
    subst z'
    obtain ⟨_,b',q',p,r,i,s,hb,ha,lp,pt,lr,rt,li,it,ls,st⟩ := (small _).mp mem
    have be := (map_at p₁ hb).symm.trans (map_at p₁ pz)
    have qe := (map_at a₁ ha).symm.trans (map_at a₁ az)
    subst b' q'
    exact ⟨(one _).mp ⟨p,lp,pt⟩,(one _).mp ⟨r,lr,rt⟩,
      (one _).mp ⟨i,li,it⟩,(one _).mp ⟨s,ls,st⟩⟩
  · rintro ⟨hp,hr,hi,hs⟩
    obtain ⟨p,lp,pt⟩ := (one _).mpr hp
    obtain ⟨r,lr,rt⟩ := (one _).mpr hr
    obtain ⟨i,li,it⟩ := (one _).mpr hi
    obtain ⟨s,ls,st⟩ := (one _).mpr hs
    exact (full _).mpr ⟨ut,z,dz,(small z).mpr
      ⟨zs,b,q,p,r,i,s,pz,az,lp,pt,lr,rt,li,it,ls,st⟩⟩

end IU13B1.RankClock
