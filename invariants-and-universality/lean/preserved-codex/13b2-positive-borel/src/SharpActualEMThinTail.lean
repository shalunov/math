import SharpActualEMIntervals
import SharpActualEMSparsity
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 25000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {I J P : V.obj → Prop} {β : V.obj}

/-- Reserve gaps before complete internal blocks. Disjointness is external,
while the block witnesses used for both classes are internal to V. -/
theorem sharp_actual_em_reserve (tail : forcingTail V I J P β)
    (h : V.obj → V.obj) (ho : ∀ r, V.Ordinal r → V.Ordinal (h r) ∧ V.mem r (h r)) :
    ∃ H R : V.obj → Prop, (∀ i, H i → J i) ∧ forcingTail V I H P β ∧
      (∀ r, R r → V.Ordinal r) ∧ (∀ k, V.Ordinal k → ∃ r, R r ∧ V.mem k r) ∧
      ∀ r i, R r → V.mem r i → V.mem i (h r) → ¬ H i := by
  have ord := fun r u => (tail.ord r u).1
  have existsEnd (r : V.obj) : ∃ t, V.Ordinal r → sharpEMInterval V J r (h r) t := by
    by_cases orr : V.Ordinal r
    · obtain ⟨t,tt⟩ := sharp_actual_em_interval ord tail.blocks orr (ho _ orr).1
      exact ⟨t,fun _ => tt⟩
    exact ⟨r,fun o => (orr o).elim⟩
  let t := fun r => Classical.choose (existsEnd r)
  have data (r : V.obj) := Classical.choose_spec (existsEnd r)
  have to' (r : V.obj) (o : V.Ordinal r) : V.Ordinal (t r) := (data r o).1
  have rt (r : V.obj) (o : V.Ordinal r) : V.mem r (t r) :=
    (to' r o).1 _ (data _ o).2.1 _ (ho _ o).2
  obtain ⟨R,ro,cof,sep⟩ := sharp_actual_em_sparse_starts t to' rt
  let H := fun i => J i ∧ ∃ r, R r ∧ V.mem (h r) i ∧ V.mem i (t r)
  have big : longBlocks V H := sharp_actual_em_interval_blocks ord cof
    (fun _ rr => ⟨ro _ rr,(ho _ (ro _ rr)).1,((ho _ (ro _ rr)).1).1 _ (ho _ (ro _ rr)).2,data _ (ro _ rr)⟩)
  have sub : ∀ i, H i → J i := fun _ hi => hi.1
  refine ⟨H,R,sub,sharp_actual_em_thin_tail tail sub big,ro,cof,?_⟩
  rintro r i rr ri ihr ⟨ji,s,ss,hsi,its⟩
  have oi := ord _ ji
  have si := oi.1 _ hsi _ (ho _ (ro _ ss)).2
  have itr := (to' _ (ro _ rr)).1 _ (data _ (ro _ rr)).2.1 _ ihr
  apply IU16410.not_self V i
  rcases sep _ _ rr ss with eq|trs|tsr
  · subst s
    exact oi.1 _ hsi _ ihr
  · exact oi.1 _ si _ ((ro _ ss).1 _ trs _ itr)
  · exact oi.1 _ ri _ ((ro _ rr).1 _ tsr _ its)

end IU13B2.Dyadic.InternalTree.Loom
