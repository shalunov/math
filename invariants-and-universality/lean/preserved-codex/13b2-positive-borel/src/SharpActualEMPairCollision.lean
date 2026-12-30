import SharpActualEMSliceSelectors
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

variable {V : ZFCModel.{0}} {J : V.obj → Prop} {A b K h : V.obj}

/-- Work inside one increasing block longer than the pool of slices.
Only the block graph and slice test occur in the internal relation,
so the class of allowed points need not be definable. -/
theorem sharp_actual_em_pair_collision_above
    (ord : ∀ i, J i → V.Ordinal i) (blocks : longBlocks V J)
    (ob : V.Ordinal b) (level : relativeLast V (sharpMarkedDefBase V A) b K)
    (oh : V.Ordinal h) :
    ∃ i j d, J i ∧ J j ∧ V.mem b i ∧ V.mem h i ∧ V.mem i j ∧
      sharpEMCutSlice V A K i d ∧ sharpEMCutSlice V A K j d := by
  obtain ⟨X,pool⟩ := sharp_actual_em_slice_pool V K
  obtain ⟨δ,oδ,large⟩ := sharp_actual_em_hartogs V X
  obtain ⟨F,Y,fm,point,inc⟩ := sharp_actual_em_high_blocks ord blocks oh δ b oδ ob
  have test : sharpEMUniform (fun M s => ∃ i, M.atPair (s 5) (s 0) i ∧
      sharpEMCutSlice M (s 6) (s 7) i (s 1)) := by
    apply sharpEMUniform.some
    exact (sharpEMUniform.atPair 6 1 0).both (sharp_actual_em_uniform_slice 7 8 0 2)
  obtain ⟨φ,sat⟩ := test
  obtain ⟨R,rel⟩ := V.relate δ X (push F (push A (V.env K)))
    (fun s => ∃ i, V.atPair (s 2) (s 0) i ∧ sharpEMCutSlice V (s 3) (s 4) i (s 1))
    ⟨φ,sat V⟩
  change V.Rel δ X R (fun r d => ∃ i, V.atPair F r i ∧ sharpEMCutSlice V A K i d) at rel
  apply Classical.byContradiction
  intro none
  apply large
  apply disjoint_codes rel
  · intro r rd
    obtain ⟨⟨jr,_⟩,br⟩ := point r rd
    obtain ⟨_,_,_,_,_,cut⟩ := sharp_actual_em_cut_at A (ord _ jr)
    obtain ⟨d,sd⟩ := sharp_actual_em_slice_at cut
      (sharp_actual_em_canonical_initial cut.1.1 cut.1.2 ob (.inr br) level).1
    exact ⟨d,pool _ _ _ sd,_,(fm.2 _ rd).2,sd⟩
  · rintro r t d rd td _ ⟨i,ri,si⟩ ⟨j,tj,sj⟩
    rw [← map_at fm ri] at si
    rw [← map_at fm tj] at sj
    obtain ⟨⟨jr,hr⟩,br⟩ := point r rd
    obtain ⟨⟨jt,ht⟩,bt⟩ := point t td
    rcases oδ.2.2 _ _ rd td with eq|rt|tr
    · exact eq
    · exact (none ⟨_,_,d,jr,jt,br,hr,inc _ _ rd td rt,si,sj⟩).elim
    · exact (none ⟨_,_,d,jt,jr,bt,ht,inc _ _ td rd tr,sj,si⟩).elim

theorem sharp_actual_em_pair_collision
    (ord : ∀ i, J i → V.Ordinal i) (blocks : longBlocks V J)
    (ob : V.Ordinal b) (level : relativeLast V (sharpMarkedDefBase V A) b K) :
    ∃ i j d, J i ∧ J j ∧ V.mem b i ∧ V.mem i j ∧
      sharpEMCutSlice V A K i d ∧ sharpEMCutSlice V A K j d := by
  obtain ⟨i,j,d,ji,jj,bi,_,ij,si,sj⟩ :=
    sharp_actual_em_pair_collision_above ord blocks ob level ob
  exact ⟨i,j,d,ji,jj,bi,ij,si,sj⟩

end IU13B2.Dyadic.InternalTree.Loom
