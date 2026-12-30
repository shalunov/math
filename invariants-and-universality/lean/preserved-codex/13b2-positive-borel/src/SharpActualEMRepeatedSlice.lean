import SharpActualEMCutSlice
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {B w K i j d b : V.obj}
  {P : ∀ M : ZFCModel.{0}, M.obj → M.obj → M.obj → Prop}

def sharpEMRestrict (P : ∀ M : ZFCModel.{0}, M.obj → M.obj → M.obj → Prop)
    (V : ZFCModel.{0}) (B q i : V.obj) :=
  ∃ w z K d, q = V.ordered w z ∧ z = V.ordered K d ∧ P V B w i ∧ sharpEMCutSlice V B K i d

theorem sharp_actual_em_uniform_restrict
    (pd : ∀ b w i, sharpEMUniform (fun M s => P M (s b) (s w) (s i))) (b q i : Nat) :
    sharpEMUniform (fun M s => sharpEMRestrict P M (s b) (s q) (s i)) := by
  unfold sharpEMRestrict
  repeat first | apply pd | apply sharp_actual_em_uniform_slice | apply sharpEMUniform.orderedEq
               | apply sharpEMUniform.both | apply sharpEMUniform.some

theorem sharp_actual_em_restrict_exact :
    sharpEMRestrict P V B (V.ordered w (V.ordered K d)) i ↔
      P V B w i ∧ sharpEMCutSlice V B K i d := by
  constructor
  · rintro ⟨_,_,_,_,a,b,h⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) a
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) b
    exact h
  · exact fun h => ⟨_,_,_,_,rfl,rfl,h⟩

/-- There is one threshold for all patterns on K. Every pattern seen
above that threshold on the given class has blocks of every length in
that same class. No syntactic standardness predicate occurs here. -/
theorem sharp_actual_em_repeated_slice (B w K : V.obj)
    (pd : ∀ b w i, sharpEMUniform (fun M s => P M (s b) (s w) (s i))) :
    ∃ k, V.Ordinal k ∧ ∀ i d, P V B w i → sharpEMCutSlice V B K i d → V.mem k i →
      longBlocks V (fun j => P V B w j ∧ sharpEMCutSlice V B K j d) := by
  obtain ⟨X,pool⟩ := sharp_actual_em_slice_pool V K
  let Q (d i : V.obj) := P V B w i ∧ sharpEMCutSlice V B K i d
  have defQ : ∃ (φ : Formula) (s : Nat → V.obj), ∀ d i, φ.holds V.mem (push i (push d s)) ↔ Q d i := by
    obtain ⟨φ,sat⟩ := (pd 2 3 0).both (sharp_actual_em_uniform_slice 2 4 0 1)
    exact ⟨φ,push B (push w (V.env K)),fun d i => sat V (push i (push d (push B (push w (V.env K)))))⟩
  obtain ⟨k,ok,bound⟩ := sharp_actual_em_pigeonhole_bound X defQ
  have ord (i d : V.obj) (q : sharpEMCutSlice V B K i d) : V.Ordinal i := by
    obtain ⟨_,_,_,_,_,_,f,_⟩ := q
    exact f.1.1
  refine ⟨k,ok,fun i d pi q ki =>
    sharp_actual_em_unbounded_blocks_two B (V.ordered w (V.ordered K d))
      (P := sharpEMRestrict P V) ?_ (fun _ => sharp_actual_em_restrict_exact.symm)
      (fun _ h => ord _ _ h.2) (bound _ _ (pool _ _ _ q) ⟨pi,q⟩ (ord _ _ q) ki)⟩
  intro a z r
  obtain ⟨φ,sat⟩ := sharp_actual_em_uniform_restrict pd a z r
  exact ⟨φ,sat V⟩

theorem sharp_actual_em_above_of_blocks {J : V.obj → Prop} (h : longBlocks V J)
    (ob : V.Ordinal b) : ∃ i, J i ∧ V.mem b i := by
  obtain ⟨_,_,_,grow,_⟩ := h V.omega b V.omega_ord ob
  exact ⟨_,grow _ V.laws.infinity.1.1⟩

/-- A common literal diagram on *all* assignments into an arbitrary
prescribed marked level. Both compared frames lie at selected points
themselves, not at their higher generation caps. -/
theorem sharp_actual_em_common_slice
    (pd : ∀ b w i, sharpEMUniform (fun M s => P M (s b) (s w) (s i)))
    (ord : ∀ i, P V B w i → V.Ordinal i) (blocks : longBlocks V (P V B w))
    (ob : V.Ordinal b) (level : relativeLast V (sharpMarkedDefBase V B) b K) :
    ∃ d, longBlocks V (fun j => P V B w j ∧ sharpEMCutSlice V B K j d) ∧
      ∀ i j U O C E S W Q D F T,
        sharpEMCutSlice V B K i d → sharpEMCutSlice V B K j d →
        sharpEMCutFrame V B i U O C E S → sharpEMCutFrame V B j W Q D F T →
        ∀ c a, V.mem c C → V.Map a V.omega K → (V.atPair S c a ↔ V.atPair T c a) := by
  obtain ⟨k,ok,repeat'⟩ := sharp_actual_em_repeated_slice B w K pd
  have high : ∃ i, P V B w i ∧ V.mem k i ∧ V.mem b i := by
    rcases sharp_actual_em_receiver_compare ok ob with eq|lt|gt
    · obtain ⟨i,pi,bi⟩ := sharp_actual_em_above_of_blocks blocks ob
      exact ⟨i,pi,eq.symm ▸ bi,bi⟩
    · obtain ⟨i,pi,bi⟩ := sharp_actual_em_above_of_blocks blocks ob
      exact ⟨i,pi,(ord _ pi).1 _ bi _ lt,bi⟩
    · obtain ⟨i,pi,ki⟩ := sharp_actual_em_above_of_blocks blocks ok
      exact ⟨i,pi,ki,(ord _ pi).1 _ ki _ gt⟩
  obtain ⟨i,pi,ki,bi⟩ := high
  obtain ⟨_,_,_,_,_,f⟩ := sharp_actual_em_cut_at B (ord _ pi)
  obtain ⟨d,q⟩ := sharp_actual_em_slice_at f
    (sharp_actual_em_canonical_initial f.1.1 f.1.2 ob (.inr bi) level).1
  exact ⟨d,repeat' i d pi q ki,fun _ _ _ _ _ _ _ _ _ _ _ _ h r s t =>
    sharp_actual_em_slice_agreement s t h r⟩

end IU13B2.Dyadic.InternalTree.Loom
