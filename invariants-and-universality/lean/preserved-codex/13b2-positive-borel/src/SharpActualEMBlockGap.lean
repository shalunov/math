import SharpActualEMGap
import SharpActualEMIntervals
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {r : V.obj}

/-- An ordinary formula tests the interval, reading the graph only
at indices in its domain, including all nonstandard indices. -/
theorem sharp_actual_em_uniform_interval
    {J : ∀ M : ZFCModel.{0}, M.obj → M.obj → M.obj → Prop}
    (jd : ∀ x w i : Nat, sharpEMUniform (fun M s => J M (s x) (s w) (s i)))
    (x w d h t : Nat) :
    sharpEMUniform (fun M s => sharpEMInterval M (J M (s x) (s w)) (s d) (s h) (s t)) := by
  have test : sharpEMUniform (fun M s =>
      M.Ordinal (s t) ∧ M.mem (s h) (s t) ∧ ∃ F X, M.Map F (s d) X ∧
      (∀ i u, M.mem i (s d) → M.atPair F i u →
        J M (s x) (s w) u ∧ M.mem (s h) u ∧ M.mem u (s t)) ∧
      ∀ i j u v, M.mem i (s d) → M.mem j (s d) → M.mem i j →
        M.atPair F i u → M.atPair F j v → M.mem u v) := by
    repeat first | apply jd | apply sharpEMUniform.ordinal | apply sharpEMUniform.graph
                 | apply sharpEMUniform.atom | apply sharpEMUniform.atPair
                 | apply sharpEMUniform.both | apply sharpEMUniform.imp
                 | apply sharpEMUniform.some | apply sharpEMUniform.every
  apply test.congr
  intro M s
  unfold sharpEMInterval
  refine and_congr Iff.rfl (and_congr Iff.rfl (exists_congr fun F => exists_congr fun X =>
    and_congr_right fun m => and_congr ?_ ?_))
  · constructor
    · exact fun a i hi => a i _ hi (m.2 _ hi).2
    · intro a i u hi iu
      rw [← map_at m iu]
      exact a i hi
  · constructor
    · exact fun a i j hi hj ij => a i j _ _ hi hj ij (m.2 _ hi).2 (m.2 _ hj).2
    · intro a i j u v hi hj ij iu jv
      rw [← map_at m iu,← map_at m jv]
      exact a i j hi hj ij

/-- A single interval above r contains a full increasing r-block
for every pooled mark and word witness admitting long blocks. -/
theorem sharp_actual_em_block_gap (orr : V.Ordinal r) :
    ∃ h, V.Ordinal h ∧ V.mem r h ∧ ∀ A γ σ τ L R,
      V.sub A r → V.mem γ r →
      longBlocks V (sharpEMWordPoint V A (sharpEMWordWitness V γ σ τ L R)) →
      sharpEMInterval V (sharpEMWordPoint V A (sharpEMWordWitness V γ σ τ L R)) r r h := by
  obtain ⟨D,pool⟩ := sharp_actual_em_gap_pool orr
  let P (d i : V.obj) := ¬∃ A w t, d = V.ordered A w ∧ V.mem t i ∧
    sharpEMInterval V (sharpEMWordPoint V A w) r r t
  have pd : ∃ (φ : Formula) (s : Nat → V.obj), ∀ d i,
      φ.holds V.mem (push i (push d s)) ↔ P d i := by
    have test : sharpEMUniform (fun M s => ¬∃ A w t, s 1 = M.ordered A w ∧ M.mem t (s 0) ∧
        sharpEMInterval M (sharpEMWordPoint M A w) (s 2) (s 2) t) := by
      apply sharpEMUniform.neg
      apply sharpEMUniform.some
      apply sharpEMUniform.some
      apply sharpEMUniform.some
      exact (sharpEMUniform.orderedEq 4 2 1).both ((sharpEMUniform.atom 0 3).both
        (sharp_actual_em_uniform_interval (J := sharpEMWordPoint)
          sharp_actual_em_uniform_word_point 2 1 5 5 0))
    obtain ⟨φ,sat⟩ := test
    exact ⟨φ,V.env r,fun d i => sat V (push i (push d (V.env r)))⟩
  obtain ⟨k,ok,late⟩ := sharp_actual_em_pigeonhole_bound D pd
  obtain ⟨h,oh,rh,kh⟩ := sharp_actual_em_receiver_above_two (J := V.Ordinal)
    (fun _ o => o) (fun b ob => ⟨V.succ b,sharp_em_succ_ordinal ob,
      (V.mem_succ _ _).mpr (.inr rfl)⟩) orr ok
  refine ⟨h,oh,rh,?_⟩
  intro A γ σ τ L R ar gr blocks
  let w := sharpEMWordWitness V γ σ τ L R
  have ord (j) (pj : sharpEMWordPoint V A w j) :=
    (sharp_actual_em_point_above (sharp_actual_em_word_point_left pj)).2.2.1
  obtain ⟨G,_,_,pts,_⟩ := blocks (V.succ r) r (sharp_em_succ_ordinal orr) orr
  have small := pool _ _ _ _ _ _ _ ar gr (pts r ((V.mem_succ _ _).mpr (.inr rfl))).1
  obtain ⟨t,row⟩ := sharp_actual_em_interval ord blocks orr orr
  apply Classical.byContradiction
  intro none
  have clear : P (V.ordered A w) h := by
    rintro ⟨A',w',u,e,uh,_,_,F,X,fm,each,inc⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
    refine none ⟨oh,rh,F,X,fm,?_,inc⟩
    intro i ir
    obtain ⟨pi,ri,iu⟩ := each i ir
    exact ⟨pi,ri,oh.1 _ uh _ iu⟩
  obtain ⟨j,miss,tj⟩ := late _ h small clear oh kh t row.1
  exact miss ⟨A,w,t,rfl,tj,row⟩

end IU13B2.Dyadic.InternalTree.Loom
