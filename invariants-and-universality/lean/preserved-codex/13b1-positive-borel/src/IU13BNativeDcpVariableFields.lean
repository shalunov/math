import IU13BNativeDcpVariableArityRegistry

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 15000000

open IU16410 IU16410.ZFCModel
namespace IU13B1.RankClock
variable {V : ZFCModel.{0}}

/-- Read original rank, actual finite arity and truth payload from a
single projected token; no constant one-arity read is valid here. -/
theorem native_variable_dcp_fields
    {Rank Codes Fields Short : V.obj}
    (fields : V.Product V.omega (V.power Codes) Fields)
    (short : V.Product Rank Fields Short) :
    ∃ D Q B, V.Map D Short Rank ∧ V.Map Q Short V.omega ∧
      V.Map B Short (V.power Codes) ∧
      ∀ i q b, V.mem i Rank → V.mem q V.omega → V.mem b (V.power Codes) →
        V.atPair D (V.ordered i (V.ordered q b)) i ∧
        V.atPair Q (V.ordered i (V.ordered q b)) q ∧
        V.atPair B (V.ordered i (V.ordered q b)) b := by
  obtain ⟨D,drel⟩ := V.relate Short Rank (V.env Fields)
    (fun s => ∃ f, V.mem f (s 2) ∧ s 0 = V.ordered (s 1) f) (by sets16410)
  change V.Rel Short Rank D (fun x i => ∃ f, V.mem f Fields ∧ x = V.ordered i f) at drel
  obtain ⟨Q,qrel⟩ := V.relate Short V.omega (push Rank (V.env (V.power Codes)))
    (fun s => ∃ i b f, V.mem i (s 2) ∧ V.mem b (s 3) ∧
      f = V.ordered (s 1) b ∧ s 0 = V.ordered i f) (by sets16410)
  change V.Rel Short V.omega Q (fun x q => ∃ i b f, V.mem i Rank ∧
    V.mem b (V.power Codes) ∧ f = V.ordered q b ∧ x = V.ordered i f) at qrel
  obtain ⟨B,brel⟩ := V.relate Short (V.power Codes) (push Rank (V.env V.omega))
    (fun s => ∃ i q f, V.mem i (s 2) ∧ V.mem q (s 3) ∧
      f = V.ordered q (s 1) ∧ s 0 = V.ordered i f) (by sets16410)
  change V.Rel Short (V.power Codes) B (fun x b => ∃ i q f, V.mem i Rank ∧
    V.mem q V.omega ∧ f = V.ordered q b ∧ x = V.ordered i f) at brel
  obtain ⟨dm,_⟩ := drel.map (by
    intro x xx
    obtain ⟨i,f,hi,hf,e⟩ := (short _).mp xx
    refine ⟨i,hi,⟨f,hf,e⟩,?_⟩
    rintro i' _ ⟨f',_,e'⟩
    exact (ordered_inj (M := V) (e'.symm.trans e)).1)
  obtain ⟨qm,_⟩ := qrel.map (by
    intro x xx
    obtain ⟨i,f,hi,hf,e⟩ := (short _).mp xx
    obtain ⟨q,b,hq,hb,rfl⟩ := (fields _).mp hf
    refine ⟨q,hq,⟨i,b,_,hi,hb,rfl,e⟩,?_⟩
    rintro q' _ ⟨i',b',_,_,_,rfl,e'⟩
    exact (ordered_inj (M := V) (ordered_inj (M := V) (e'.symm.trans e)).2).1)
  obtain ⟨bm,_⟩ := brel.map (by
    intro x xx
    obtain ⟨i,f,hi,hf,e⟩ := (short _).mp xx
    obtain ⟨q,b,hq,hb,rfl⟩ := (fields _).mp hf
    refine ⟨b,hb,⟨i,q,_,hi,hq,rfl,e⟩,?_⟩
    rintro b' _ ⟨i',q',_,_,_,rfl,e'⟩
    exact (ordered_inj (M := V) (ordered_inj (M := V) (e'.symm.trans e)).2).2)
  refine ⟨D,Q,B,dm,qm,bm,?_⟩
  intro i q b hi hq hb
  have f := (fields _).mpr ⟨q,b,hq,hb,rfl⟩
  have t := (short _).mpr ⟨i,_,hi,f,rfl⟩
  exact ⟨(drel.2 _ _ t hi).mpr ⟨_,f,rfl⟩,(qrel.2 _ _ t hq).mpr ⟨i,b,_,hi,hb,rfl,rfl⟩,
    (brel.2 _ _ t hb).mpr ⟨i,q,_,hi,hq,rfl,rfl⟩⟩

def Rule5ElasticToken (V : ZFCModel.{0})
    (Payload Arity Largest Inside Inacc Stretch u : V.obj) :=
  ∃ t a p b i s, V.atPair Payload u t ∧ V.atPair Arity u a ∧
    V.atPair Largest a p ∧ V.mem p t ∧ V.atPair Inside a b ∧ V.mem b t ∧
    V.atPair Inacc a i ∧ V.mem i t ∧ V.atPair Stretch a s ∧ V.mem s t

/-- Elasticity is read on the actual truth-set payload, not membership
in the ordered pair (critical ordinal, payload). The registered
arity belongs to that same root token. -/
theorem rule5_elastic_token_set (V : ZFCModel.{0})
    (Tokens Payload Arity Largest Inside Inacc Stretch : V.obj) :
    ∃ E, ∀ u, V.mem u E ↔ V.mem u Tokens ∧
      Rule5ElasticToken V Payload Arity Largest Inside Inacc Stretch u := by
  obtain ⟨E,read⟩ := V.cut Tokens
    (push Payload (push Arity (push Largest (push Inside (push Inacc (V.env Stretch))))))
    (fun s => Rule5ElasticToken V (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 0))
    (by unfold Rule5ElasticToken; sets16410)
  exact ⟨E,read⟩

private theorem rule5_elastic_on_dcp (V : ZFCModel.{0}) (Tokens D Elastic₁ : V.obj) :
    ∃ Elastic, ∀ u, V.mem u Elastic ↔ V.mem u Tokens ∧ ∃ z, V.atPair D u z ∧ V.mem z Elastic₁ := by
  obtain ⟨E,cut⟩ := V.cut Tokens (push D (V.env Elastic₁))
    (fun r => ∃ z, V.atPair (r 1) (r 0) z ∧ V.mem z (r 2)) (by sets16410)
  exact ⟨E,cut⟩

/-- Build the original elasticity field over every successor-arity
token using the exact variable-arity projected packet. The actual
truth of the Stretch sentence is a separate producer for selected
runs, not asserted merely because this graph is constructed. -/
theorem native_actual_variable_dcp_elasticity
    {Tokens Rank Codes Dom Arity Payload Free Largest Inside Inacc Stretch : V.obj}
    (dm : V.Map Dom Tokens Rank) (am : V.Map Arity Tokens V.omega)
    (pm : V.Map Payload Tokens (V.power Codes))
    (su : ∀ u, V.mem u Tokens → ∃ q, V.mem q V.omega ∧ V.atPair Arity u (V.succ q)) :
    ∃ Short D Rank₁ Arity₁ Payload₁ Elastic₁ Elastic,
      V.Map D Tokens Short ∧ V.Map Rank₁ Short Rank ∧ V.Map Arity₁ Short V.omega ∧
      V.Map Payload₁ Short (V.power Codes) ∧
      (∀ z, V.mem z Elastic₁ ↔ V.mem z Short ∧
        Rule5ElasticToken V Payload₁ Arity₁ Largest Inside Inacc Stretch z) ∧
      (∀ u, V.mem u Elastic ↔ V.mem u Tokens ∧ ∃ z, V.atPair D u z ∧ V.mem z Elastic₁) ∧
      ∀ u, V.mem u Tokens → ∃ z q b,
        V.mem z Short ∧ V.atPair D u z ∧ V.atPair Arity u (V.succ q) ∧
        V.atPair Rank₁ z (V.app Dom u) ∧ V.atPair Arity₁ z q ∧ V.atPair Payload₁ z b ∧
        ∀ p, V.mem p b ↔ V.mem p (V.app Payload u) ∧ Rule5FreeInPrefix V Free p q := by
  obtain ⟨Q,qm,source⟩ := native_actual_dcp_prefix_arities am su
  obtain ⟨Fields,Short,D,fields,short,d,proj⟩ := native_actual_variable_dcp_registry (Free := Free) dm qm pm
  obtain ⟨Rank₁,Arity₁,Payload₁,rd,ad,pd,read⟩ := native_variable_dcp_fields fields short
  obtain ⟨Elastic₁,cut⟩ := rule5_elastic_token_set V Short Payload₁ Arity₁ Largest Inside Inacc Stretch
  obtain ⟨Elastic,e⟩ := rule5_elastic_on_dcp V Tokens D Elastic₁
  refine ⟨Short,D,Rank₁,Arity₁,Payload₁,Elastic₁,Elastic,d,rd,ad,pd,cut,e,?_⟩
  intro u uu
  obtain ⟨b,bp,edge,truth⟩ := proj _ uu
  have rank := (dm.2 _ uu).1
  have arity := (qm.2 _ uu).1
  obtain ⟨r,a,p⟩ := read _ _ _ rank arity bp
  exact ⟨_,_,b,(map_at d edge) ▸ (d.2 _ uu).1,edge,source _ uu,r,a,p,truth⟩

end IU13B1.RankClock
