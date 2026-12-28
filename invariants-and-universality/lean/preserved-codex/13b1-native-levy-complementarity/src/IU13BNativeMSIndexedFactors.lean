import IU13BNativeMSCompatibleEdges
import IU13BNativeMSIndexedOrdinalFields
import IU13BNativeMSPackedRankTree

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B2.Dyadic.InternalTree.Loom
open IU13B1.Large
namespace IU13B1.NativeProjection
variable {M : ZFCModel.{0}}

def NativeIndexKeyEdge (M : ZFCModel.{0}) (K e s : M.obj) :=
  ∃ i j a b, e = M.ordered i j ∧ M.atPair K i a ∧ M.atPair K j b ∧
    s = M.ordered a b

/-- The actual numeral-edge stock and its coded map into the original
key-edge stock. Repetition in the enumeration is allowed. -/
theorem native_weak_index_edge_pull {S I K : M.obj}
    (km : M.Map K M.omega S) :
    ∃ D P, M.Map P D I ∧
      (∀ i j, M.mem (M.ordered i j) D ↔ M.mem i M.omega ∧ M.mem j M.omega ∧
        M.mem (M.ordered (M.app K i) (M.app K j)) I) ∧
      (∀ i j, M.mem (M.ordered i j) D →
        M.app P (M.ordered i j) = M.ordered (M.app K i) (M.app K j)) := by
  obtain ⟨W,w⟩ := M.cartesian M.omega M.omega
  obtain ⟨D,d⟩ := M.cut W (push K (M.env I))
    (fun z => ∃ x, M.mem x (z 2) ∧ NativeIndexKeyEdge M (z 1) (z 0) x)
    (by unfold NativeIndexKeyEdge; sets16410)
  change ∀ e, M.mem e D ↔ M.mem e W ∧ ∃ x, M.mem x I ∧ NativeIndexKeyEdge M K e x at d
  obtain ⟨P,p⟩ := M.relate D I (M.env K)
    (fun z => NativeIndexKeyEdge M (z 2) (z 0) (z 1))
    (by unfold NativeIndexKeyEdge; sets16410)
  change M.Rel D I P (NativeIndexKeyEdge M K) at p
  have unique {e x y : M.obj}
      (a : NativeIndexKeyEdge M K e x) (b : NativeIndexKeyEdge M K e y) : x = y := by
    obtain ⟨i,j,a,b,rfl,ka,kb,rfl⟩ := a
    obtain ⟨k,l,c,d,eq,kc,kd,rfl⟩ := b
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) eq
    exact congrArg₂ M.ordered ((map_at km ka).symm.trans (map_at km kc))
      ((map_at km kb).symm.trans (map_at km kd))
  obtain ⟨pm,pr⟩ := p.map (by
    intro e ed
    obtain ⟨_,x,xi,k⟩ := (d _).mp ed
    exact ⟨x,xi,k,fun y _ h => unique h k⟩)
  refine ⟨D,P,pm,fun i j => ⟨?_,?_⟩,fun i j e => ?_⟩
  · intro e
    obtain ⟨_,x,xI,a,b,u,v,eq,ku,kv,rfl⟩ := (d _).mp e
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) eq
    exact ⟨(pair_domain km ku).1,(pair_domain km kv).1,
      (map_at km ku).symm ▸ (map_at km kv).symm ▸ xI⟩
  · rintro ⟨iw,jw,mi⟩
    exact (d _).mpr ⟨(w _).mpr ⟨_,_,iw,jw,rfl⟩,_,mi,_,_,_,_,rfl,
      (km.2 _ iw).2,(km.2 _ jw).2,rfl⟩
  · obtain ⟨a,b,u,v,eq,ku,kv,r⟩ := pr _ e
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) eq
    exact r.trans (congrArg₂ M.ordered (map_at km ku).symm (map_at km kv).symm)

/-- Pull one exact factor family back to numeral pairs. Both
directions hold for the literal atPair graph, including source
membership for every read edge. -/
theorem native_actual_numeral_factor_graph {S I K J V : M.obj}
    (km : M.Map K M.omega S) (jm : M.Map J I V) :
    ∃ D E, M.Map E D V ∧
      (∀ i j, M.mem (M.ordered i j) D ↔ M.mem i M.omega ∧ M.mem j M.omega ∧
        M.mem (M.ordered (M.app K i) (M.app K j)) I) ∧
      ∀ i j f, M.atPair E (M.ordered i j) f ↔
        M.mem i M.omega ∧ M.mem j M.omega ∧
        M.atPair J (M.ordered (M.app K i) (M.app K j)) f := by
  obtain ⟨D,P,pm,ds,pr⟩ := native_weak_index_edge_pull (I := I) km
  obtain ⟨E,em,er⟩ := internal_map_compose pm jm
  refine ⟨D,E,em,ds,fun i j f => ⟨?_,?_⟩⟩
  · intro ef
    have ed := (pair_domain em ef).1
    have vv := jm.2 _ (pm.2 _ ed).1
    have eq := (map_at em ef).symm.trans (er _ ed)
    have defE := pr _ _ ed
    rw [defE] at eq vv
    exact ⟨((ds _ _).mp ed).1,((ds _ _).mp ed).2.1,eq.symm ▸ vv.2⟩
  · rintro ⟨iw,jw,ef⟩
    have ed := (ds _ _).mpr ⟨iw,jw,(pair_domain jm ef).1⟩
    have eq := er _ ed
    rw [pr _ _ ed,map_at jm ef] at eq
    exact eq ▸ (em.2 _ ed).2

/-- Actual ordinal height graph for the same numeral enumeration,
read straight from the exact packed stage ordinal under that key. -/
theorem native_actual_numeral_height_graph {S HV K H : M.obj}
    (km : M.Map K M.omega S) (hm : M.Map H S HV)
    (shape : ∀ s, M.mem s S → ∃ F T L q, q = M.ordered T L ∧ M.app H s = M.ordered F q) :
    ∃ W O, M.Map O M.omega W ∧
      ∀ i h, M.atPair O i h ↔
        M.mem i M.omega ∧ OrdPackFieldRead M .orderType (M.app H (M.app K i)) h := by
  obtain ⟨W,O₀,om,read⟩ := actual_ordinal_pack_field .orderType hm shape
  obtain ⟨O,oo,o⟩ := internal_map_compose km om
  refine ⟨W,O,oo,fun i h => ⟨?_,?_⟩⟩
  · intro p
    have iw := (pair_domain oo p).1
    exact ⟨iw,(map_at oo p).symm ▸ (o _ iw).symm ▸ read _ (km.2 _ iw).1⟩
  · rintro ⟨iw,h⟩
    have eq := ord_pack_field_unique (read _ (km.2 _ iw).1) h
    rw [←o _ iw] at eq
    exact eq ▸ (oo.2 _ iw).2

/-- The checked packed tree assembled over the original actual
numeral-indexed heights and the original exact factor graph. -/
theorem native_actual_numeral_packed_tree {S HV I K H J V π Ω : M.obj}
    (km : M.Map K M.omega S) (hm : M.Map H S HV) (jm : M.Map J I V)
    (shape : ∀ s, M.mem s S → ∃ F T L q, q = M.ordered T L ∧ M.app H s = M.ordered F q) :
    ∃ D W O E T, M.Map O M.omega W ∧ M.Map E D V ∧
      (∀ i h, M.atPair O i h ↔
        M.mem i M.omega ∧ OrdPackFieldRead M .orderType (M.app H (M.app K i)) h) ∧
      (∀ i j f, M.atPair E (M.ordered i j) f ↔
        M.mem i M.omega ∧ M.mem j M.omega ∧
        M.atPair J (M.ordered (M.app K i) (M.app K j)) f) ∧
      WeakPackedCode M π K O E Ω T := by
  obtain ⟨W,O,om,o⟩ := native_actual_numeral_height_graph km hm shape
  obtain ⟨D,E,em,_,e⟩ := native_actual_numeral_factor_graph km jm
  obtain ⟨T,t⟩ := actual_weak_packed_rank_tree M π K O E Ω
  exact ⟨D,W,O,E,T,om,em,o,e,t⟩

end IU13B1.NativeProjection
