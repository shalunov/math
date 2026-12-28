import SharpTruthStability
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {D A L R Q H K : V.obj}

/-- Internal Tarski table on an actual ranked coded syntax/assignment
graph. The result is one set whose evaluations satisfy all clauses
at once, even if the model's omega is externally nonstandard. -/
theorem sharp_internal_tarski (rank : V.Map K D V.omega)
    (children : sharpChildren V D K L R H) :
    ∃ S, ∀ i, V.mem i S ↔ V.mem i D ∧ sharpTruthStep V A L R Q H S i := by
  obtain ⟨f,hf,hstep⟩ := sharp_truth_operator V D A L R Q H
  have emp : V.mem V.empty (V.power D) :=
    (V.laws.power_spec _ _).mpr (fun i h => (V.laws.empty_spec i h).elim)
  obtain ⟨u,hu,hr⟩ := V.iterate hf emp
  obtain ⟨S,hS⟩ := V.cut D (push K (V.env u))
    (fun s => ∃ n m P, V.atPair (s 1) (s 0) n ∧ m = V.succ n ∧
      V.atPair (s 2) m P ∧ V.mem (s 0) P)
    (by
      apply ZFCModel.D.some
      apply ZFCModel.D.some
      apply ZFCModel.D.some
      exact (ZFCModel.D.atPair V 4 3 2).both ((ZFCModel.D.succEq V 1 2).both
        ((ZFCModel.D.atPair V 5 1 0).both (ZFCModel.D.atom V 3 0))))
  change ∀ i, V.mem i S ↔ V.mem i D ∧ (∃ n m P, V.atPair K i n ∧ m = V.succ n ∧
    V.atPair u m P ∧ V.mem i P) at hS
  have sn (j : V.obj) (hj : V.mem j D) : V.mem (V.succ (V.app K j)) V.omega :=
    V.laws.infinity.1.2 _ (rank.2 j hj).1
  have eval (j : V.obj) (hj : V.mem j D) :
      V.mem j S ↔ V.mem j (V.app u (V.succ (V.app K j))) := by
    constructor
    · intro w
      obtain ⟨_,n,m,P,nd,rfl,up,e⟩ := (hS _).mp w
      rw [map_at rank nd,map_at hu up]
      exact e
    · intro e
      exact (hS _).mpr ⟨hj,_,_,_,(rank.2 j hj).2,rfl,(hu.2 _ (sn j hj)).2,e⟩
  refine ⟨S,?_⟩
  intro i
  by_cases hi : V.mem i D
  · have near (j : V.obj) (ch : V.atPair L i j ∨ V.atPair R i j ∨ V.atPair H i j) :
        V.mem j (V.app u (V.app K i)) ↔ V.mem j S := by
      obtain ⟨dj,sm⟩ := children i j hi ch
      exact (sharp_truth_stability rank children hf hu hr hstep
        j (V.app K i) (V.succ (V.app K j)) dj (rank.2 i hi).1 (sn j dj)
        sm ((V.mem_succ _ _).mpr (.inr rfl))).trans (eval j dj).symm
    rw [eval i hi,V.run_eval hf hu hr _ (rank.2 i hi).1,hstep _ (hu.2 _ (rank.2 i hi).1).1]
    apply and_congr Iff.rfl
    unfold sharpTruthStep
    apply or_congr Iff.rfl
    apply or_congr
    · apply exists_congr
      intro a
      apply exists_congr
      intro b
      constructor
      · rintro ⟨ha,hb,e⟩
        exact ⟨ha,hb,(imp_congr (near a (.inl ha)) (near b (.inr (.inl hb)))).mp e⟩
      · rintro ⟨ha,hb,e⟩
        exact ⟨ha,hb,(imp_congr (near a (.inl ha)) (near b (.inr (.inl hb)))).mpr e⟩
    · apply and_congr Iff.rfl
      constructor
      · intro e j hj
        exact (near j (.inr (.inr hj))).mp (e j hj)
      · intro e j hj
        exact (near j (.inr (.inr hj))).mpr (e j hj)
  · exact ⟨fun h => (hi ((hS i).mp h).1).elim,fun h => (hi h.1).elim⟩

end IU13B2.Dyadic.InternalTree.Loom
