import IU13BNativeRule5Prefix

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000

open IU16410 IU16410.ZFCModel
namespace IU13B1.RankClock
variable {V : ZFCModel.{0}}

/-- Read the actual predecessor of each supplied successor arity.
There is one coded map for all original tokens, without choosing
a separate carrier for each arity. -/
theorem native_actual_dcp_prefix_arities
    {Tokens Arity : V.obj} (am : V.Map Arity Tokens V.omega)
    (successor : ∀ u, V.mem u Tokens → ∃ q, V.mem q V.omega ∧
      V.atPair Arity u (V.succ q)) :
    ∃ PrefixArity, V.Map PrefixArity Tokens V.omega ∧
      ∀ u, V.mem u Tokens → V.atPair Arity u (V.succ (V.app PrefixArity u)) := by
  obtain ⟨P,rel⟩ := V.relate Tokens V.omega (V.env Arity)
    (fun s => ∃ a, a = V.succ (s 1) ∧ V.atPair (s 2) (s 0) a) (by sets16410)
  change V.Rel Tokens V.omega P (fun u q => ∃ a, a = V.succ q ∧ V.atPair Arity u a) at rel
  obtain ⟨pm,read⟩ := rel.map (by
    intro u uu
    obtain ⟨q,qw,hq⟩ := successor _ uu
    refine ⟨q,qw,⟨_,rfl,hq⟩,?_⟩
    intro q' q'w hq'
    obtain ⟨_,rfl,ha⟩ := hq'
    have eq : V.succ q' = V.succ q := (map_at am ha).symm.trans (map_at am hq)
    exact V.succ_inj q'w qw eq)
  refine ⟨P,pm,?_⟩
  intro u uu
  obtain ⟨_,rfl,ha⟩ := read u uu
  exact ha

private def NativeFreePrefixPairs (V : ZFCModel.{0}) (Free p q : V.obj) : Prop :=
  ∀ i z, z = V.ordered p i → V.mem z Free → V.mem i q

private theorem native_free_prefix_pairs_iff (Free p q : V.obj) :
    NativeFreePrefixPairs V Free p q ↔ Rule5FreeInPrefix V Free p q := by
  exact ⟨fun h i hi => h i _ rfl hi,fun h i _ e hi => h i (e ▸ hi)⟩

/-- Construct the literal dcp packet for each internally finite arity:
rank, remaining arity, and the actual prefix truth cut. Tagging the
arity is important: two different finite arities may have the same
set of sentences in a particular represented language. -/
theorem native_actual_variable_dcp_registry
    {Tokens Rank Codes Dom PrefixArity Payload Free : V.obj}
    (dm : V.Map Dom Tokens Rank) (qm : V.Map PrefixArity Tokens V.omega)
    (pm : V.Map Payload Tokens (V.power Codes)) :
    ∃ Fields Short D,
      V.Product V.omega (V.power Codes) Fields ∧ V.Product Rank Fields Short ∧
      V.Map D Tokens Short ∧
      ∀ u, V.mem u Tokens → ∃ b, V.mem b (V.power Codes) ∧
        V.atPair D u (V.ordered (V.app Dom u) (V.ordered (V.app PrefixArity u) b)) ∧
        ∀ p, V.mem p b ↔ V.mem p (V.app Payload u) ∧
          Rule5FreeInPrefix V Free p (V.app PrefixArity u) := by
  obtain ⟨Fields,fields⟩ := V.cartesian V.omega (V.power Codes)
  obtain ⟨Short,short⟩ := V.cartesian Rank Fields
  obtain ⟨D,rel⟩ := V.relate Tokens Short (push Dom (push PrefixArity (push Payload (V.env Free))))
    (fun s => ∃ i q B b f, V.atPair (s 2) (s 0) i ∧ V.atPair (s 3) (s 0) q ∧
      V.atPair (s 4) (s 0) B ∧ f = V.ordered q b ∧ s 1 = V.ordered i f ∧
      ∀ p, V.mem p b ↔ V.mem p B ∧ NativeFreePrefixPairs V (s 5) p q)
    (by unfold NativeFreePrefixPairs; sets16410)
  change V.Rel Tokens Short D (fun u x => ∃ i q B b f, V.atPair Dom u i ∧
    V.atPair PrefixArity u q ∧ V.atPair Payload u B ∧ f = V.ordered q b ∧
    x = V.ordered i f ∧ ∀ p, V.mem p b ↔ V.mem p B ∧ NativeFreePrefixPairs V Free p q) at rel
  obtain ⟨m,rows⟩ := rel.map (by
    intro u uu
    let i := V.app Dom u
    let q := V.app PrefixArity u
    let B := V.app Payload u
    obtain ⟨b,cut⟩ := V.cut B (push Free (V.env q))
      (fun s => NativeFreePrefixPairs V (s 1) (s 0) (s 2))
      (by unfold NativeFreePrefixPairs; sets16410)
    change ∀ p, V.mem p b ↔ V.mem p B ∧ NativeFreePrefixPairs V Free p q at cut
    have bp : V.mem b (V.power Codes) :=
      (V.laws.power_spec _ _).mpr (fun p h => (V.laws.power_spec _ _).mp (pm.2 _ uu).1 _ ((cut _).mp h).1)
    have field := (fields _).mpr ⟨q,b,(qm.2 _ uu).1,bp,rfl⟩
    refine ⟨V.ordered i (V.ordered q b),(short _).mpr ⟨i,_,(dm.2 _ uu).1,field,rfl⟩,
      ⟨i,q,B,b,_,(dm.2 _ uu).2,(qm.2 _ uu).2,(pm.2 _ uu).2,rfl,rfl,cut⟩,?_⟩
    rintro _ _ ⟨i',q',B',b',_,hi,hq,hB,rfl,rfl,read⟩
    rw [←map_at dm hi,←map_at qm hq]
    rw [←map_at qm hq,←map_at pm hB] at read
    have eq : b' = b := V.laws.ext _ _ fun p => (read p).trans (cut p).symm
    rw [eq])
  refine ⟨Fields,Short,D,fields,short,m,?_⟩
  intro u uu
  obtain ⟨i,q,B,b,_,hi,hq,hB,rfl,e,read⟩ := rows _ uu
  rw [←map_at dm hi,←map_at qm hq] at e
  rw [←map_at qm hq,←map_at pm hB] at read
  exact ⟨b,(V.laws.power_spec _ _).mpr
    (fun p h => (V.laws.power_spec _ _).mp (pm.2 _ uu).1 _ ((read _).mp h).1),
    e ▸ (m.2 _ uu).2,fun p => (read p).trans (and_congr_right fun _ => native_free_prefix_pairs_iff _ _ _)⟩

end IU13B1.RankClock
