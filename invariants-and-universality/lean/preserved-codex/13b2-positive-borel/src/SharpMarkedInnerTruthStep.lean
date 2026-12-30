import SharpMarkedInnerStock
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {I : V.obj → Prop}

def sharpBTruthStep (D A L R Q H P i : Nat) : SharpBoundedFormula :=
  (SharpBoundedFormula.mem i A).or
    ((SharpBoundedFormula.someMem D (.someMem (D+1)
      ((sharpBAtPair (L+2) (i+2) 1).and ((sharpBAtPair (R+2) (i+2) 0).and
        (.imp (.mem 1 (P+2)) (.mem 0 (P+2))))))).or
      ((SharpBoundedFormula.mem i Q).and
        (.allMem D (.imp (sharpBAtPair (H+1) (i+1) 0) (.mem 0 (P+1))))))

theorem sharp_btruth_step_sat (s : Nat → V.obj) (D A L R Q H P i : Nat)
    (il : ∀ j, V.atPair (s L) (s i) j → V.mem j (s D))
    (ir : ∀ j, V.atPair (s R) (s i) j → V.mem j (s D))
    (ih : ∀ j, V.atPair (s H) (s i) j → V.mem j (s D)) :
    (sharpBTruthStep D A L R Q H P i).sat V s ↔
      sharpTruthStep V (s A) (s L) (s R) (s Q) (s H) (s P) (s i) := by
  unfold sharpBTruthStep sharpTruthStep
  have xx (a b : V.obj) :
      ((sharpBAtPair (L+2) (i+2) 1).and ((sharpBAtPair (R+2) (i+2) 0).and
        (SharpBoundedFormula.imp (.mem 1 (P+2)) (.mem 0 (P+2))))).sat V (push b (push a s)) ↔
      V.atPair (s L) (s i) a ∧ V.atPair (s R) (s i) b ∧ (V.mem a (s P) → V.mem b (s P)) := by
    rw [SharpBoundedFormula.sat_and,SharpBoundedFormula.sat_and,sharp_bat_pair_sat,sharp_bat_pair_sat]
    rfl
  rw [SharpBoundedFormula.sat_or,SharpBoundedFormula.sat_or,SharpBoundedFormula.sat_and,
    SharpBoundedFormula.sat_someMem]
  refine or_congr Iff.rfl (or_congr ?_ ?_)
  · constructor
    · rintro ⟨a,_,h⟩
      obtain ⟨b,_,e⟩ := (SharpBoundedFormula.sat_someMem _ _ _).mp h
      exact ⟨a,b,(xx a b).mp e⟩
    · rintro ⟨a,b,la,rb,t⟩
      exact ⟨a,il a la,(SharpBoundedFormula.sat_someMem _ _ _).mpr ⟨b,ir b rb,(xx a b).mpr ⟨la,rb,t⟩⟩⟩
  · refine and_congr_right fun _ => ?_
    change (∀ j, V.mem j (s D) → (sharpBAtPair (H+1) (i+1) 0).sat V (push j s) →
      V.mem j (s P)) ↔ _
    exact ⟨fun h j hj => h j (ih j hj) ((sharp_bat_pair_sat (push j s) (H+1) (i+1) 0).mpr hj),
      fun h j _ hj => h j ((sharp_bat_pair_sat (push j s) (H+1) (i+1) 0).mp hj)⟩

theorem sharp_inner_truth_step (Z : SharpActualInnerZF V I)
    {D A L R Q H P : V.obj} (dc : I D) (ac : I A) (lc : I L) (rc : I R) (qc : I Q)
    (hc : I H) (pc : I P)
    (bounded : ∀ i j, V.mem i D → (V.atPair L i j ∨ V.atPair R i j ∨ V.atPair H i j) → V.mem j D) :
    ∃ F, I F ∧ ∀ i, V.mem i F ↔ V.mem i D ∧ sharpTruthStep V A L R Q H P i := by
  let w := push D (push A (push L (push R (push Q (push H (V.env P))))))
  have wc (n : Nat) : I (w n) := by
    rcases n with _|_|_|_|_|_|n
    · exact dc
    · exact ac
    · exact lc
    · exact rc
    · exact qc
    · exact hc
    · exact pc
  obtain ⟨F,fc,hf⟩ := sharp_inner_bounded_separation Z dc (sharpBTruthStep 1 2 3 4 5 6 7 0) w wc
  exact ⟨F,fc,fun i => (hf i).trans (and_congr_right fun hi =>
    sharp_btruth_step_sat _ _ _ _ _ _ _ _ _ (fun j l => bounded i j hi (.inl l))
      (fun j r => bounded i j hi (.inr (.inl r))) (fun j h => bounded i j hi (.inr (.inr h))))⟩

end IU13B2.Dyadic.InternalTree.Loom
