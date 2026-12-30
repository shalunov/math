import SharpActualEMSilverJoint
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

/-- Choose an external family of pairwise separated intervals. If the
starts were bounded, at most one interval could reach across the bound.
A new start beyond that interval would contradict maximality. -/
theorem sharp_actual_em_sparse_starts {V : ZFCModel.{0}} (t : V.obj → V.obj)
    (ord : ∀ r, V.Ordinal r → V.Ordinal (t r))
    (gt : ∀ r, V.Ordinal r → V.mem r (t r)) :
    ∃ R : V.obj → Prop, (∀ r, R r → V.Ordinal r) ∧
      (∀ k, V.Ordinal k → ∃ r, R r ∧ V.mem k r) ∧
      ∀ r s, R r → R s → r = s ∨ V.mem (t r) s ∨ V.mem (t s) r := by
  let S : Set (Set V.obj) := {R | (∀ r, r ∈ R → V.Ordinal r) ∧
    ∀ r s, r ∈ R → s ∈ R → r = s ∨ V.mem (t r) s ∨ V.mem (t s) r}
  have chain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → ∃ ub ∈ S, ∀ Y ∈ c, Y ⊆ ub := by
    intro c cs ch
    refine ⟨⋃₀ c,⟨?_,?_⟩,fun Y yc _ ry => Set.mem_sUnion.mpr ⟨Y,yc,ry⟩⟩
    · intro r hr
      obtain ⟨Y,yc,ry⟩ := Set.mem_sUnion.mp hr
      exact (cs yc).1 r ry
    · intro r s hr hs
      obtain ⟨Y,yc,ry⟩ := Set.mem_sUnion.mp hr
      obtain ⟨Z,zc,sz⟩ := Set.mem_sUnion.mp hs
      rcases ch.total yc zc with yz|zy
      · exact (cs zc).2 r s (yz ry) sz
      · exact (cs yc).2 r s ry (zy sz)
  obtain ⟨R,valid,maximal⟩ := zorn_subset S chain
  obtain ⟨ro,sep⟩ := valid
  refine ⟨fun r => r ∈ R,ro,?_,sep⟩
  intro k ok
  apply Classical.byContradiction
  intro bounded
  have ot := ord k ok
  have kt := gt k ok
  have below (r : V.obj) (hr : r ∈ R) : V.mem r (t k) := by
    rcases sharp_actual_em_receiver_compare (ro r hr) ok with rfl|rk|kr
    · exact kt
    · exact ot.1 _ kt _ rk
    · exact (bounded ⟨r,hr,kr⟩).elim
  have room : ∃ u, V.Ordinal u ∧ V.mem k u ∧ ∀ r, r ∈ R → V.mem (t r) u := by
    by_cases inside : ∀ r, r ∈ R → V.mem (t r) (t k)
    · exact ⟨_,ot,kt,inside⟩
    obtain ⟨r,hr,outside⟩ := Classical.byContradiction
      (fun no : ¬ ∃ r, r ∈ R ∧ ¬ V.mem (t r) (t k) =>
        inside fun r hr => Classical.byContradiction fun out => no ⟨r,hr,out⟩)
    have otr := ord r (ro r hr)
    have ktr : V.mem k (t r) := by
      rcases sharp_actual_em_receiver_compare otr ot with eq|lt|tr
      · rw [eq]
        exact kt
      · exact (outside lt).elim
      · exact otr.1 _ tr _ kt
    have ou := ord _ otr
    have tru := gt _ otr
    refine ⟨_,ou,ou.1 _ tru _ ktr,?_⟩
    intro s hs
    rcases sep r s hr hs with rfl|trs|tsr
    · exact tru
    · exact (outside (ot.1 _ (below s hs) _ trs)).elim
    · exact ou.1 _ tru _ (otr.1 _ (gt r (ro r hr)) _ tsr)
  obtain ⟨u,ou,ku,after⟩ := room
  have extend : insert u R ∈ S := by
    constructor
    · intro r hr
      rcases Set.mem_insert_iff.mp hr with rfl|hr
      · exact ou
      · exact ro r hr
    · intro r s hr hs
      rcases Set.mem_insert_iff.mp hr with rfl|rr <;>
        rcases Set.mem_insert_iff.mp hs with rfl|sr
      · exact .inl rfl
      · exact .inr (.inr (after _ sr))
      · exact .inr (.inl (after _ rr))
      · exact sep _ _ rr sr
  have sub : insert u R ⊆ R := maximal extend (Set.subset_insert u R)
  exact bounded ⟨u,sub (Set.mem_insert _ _),ku⟩

end IU13B2.Dyadic.InternalTree.Loom
