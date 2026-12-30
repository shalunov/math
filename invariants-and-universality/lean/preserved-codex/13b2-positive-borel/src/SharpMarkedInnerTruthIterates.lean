import SharpMarkedInnerTruthStep
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {I : V.obj → Prop}

theorem sharp_inner_original_truth_iterates (Z : SharpActualInnerZF V I)
    (φ : Formula) (p q : V.obj) (code : ∀ x, φ.holds V.mem (push x (push p (V.env q))) ↔ I x)
    {D A L R Q H f u : V.obj} (dc : I D) (ac : I A) (lc : I L) (rc : I R)
    (qc : I Q) (hc : I H)
    (bounded : ∀ i j, V.mem i D → (V.atPair L i j ∨ V.atPair R i j ∨ V.atPair H i j) → V.mem j D)
    (hf : V.Map f (V.power D) (V.power D)) (hu : V.Map u V.omega (V.power D))
    (hr : V.Runs f u V.empty)
    (hstep : ∀ P, V.mem P (V.power D) → ∀ i,
      V.mem i (V.app f P) ↔ V.mem i D ∧ sharpTruthStep V A L R Q H P i) :
    ∀ i, V.mem i V.omega → I (V.app u i) := by
  let J (x p q : V.obj) := φ.holds V.mem (push x (push p (V.env q)))
  have dj : V.D (fun s => J (s 0) (s 3) (s 4)) := by
    refine ⟨sharpRename (push 0 (push 3 (fun _ => 4))) φ,fun s => ?_⟩
    have e : s ∘ push 0 (push 3 (fun _ => 4)) = push (s 0) (push (s 3) (V.env (s 4))) := by
      funext n; rcases n with _|_|n <;> rfl
    exact (sharp_rename _ _ _ _).trans (e ▸ Iff.rfl)
  obtain ⟨Bad,rBad⟩ := V.cut V.omega (push u (push p (V.env q)))
    (fun s => ∃ F, V.atPair (s 1) (s 0) F ∧ ¬ J F (s 2) (s 3))
    (ZFCModel.D.some ((ZFCModel.D.atPair V 2 1 0).both dj.neg))
  have rb (n : V.obj) : V.mem n Bad ↔ V.mem n V.omega ∧
      ∃ F, V.atPair u n F ∧ ¬ I F := by
    have rd : V.mem n Bad ↔ V.mem n V.omega ∧ ∃ F, V.atPair u n F ∧ ¬ J F p q := rBad n
    simpa only [J,code] using rd
  intro i io
  by_contra no
  have ib := (rb i).mpr ⟨io,_,(hu.2 _ io).2,no⟩
  obtain ⟨j,jb,min⟩ := V.laws.foundation Bad (nonempty_set ib)
  obtain ⟨jo,F,atF,nF⟩ := (rb j).mp jb
  have eqF := map_at hu atF
  apply nF
  rw [← eqF]
  rcases V.pred j jo with rfl|⟨k,ko,rfl⟩
  · have e : V.app u V.empty = V.empty := map_at hu hr.1
    exact e.symm ▸ Z.zero
  · have kI : I (V.app u k) := Classical.byContradiction fun h =>
      min k ((V.mem_succ _ _).mpr (.inr rfl)) ((rb k).mpr ⟨ko,_,(hu.2 _ ko).2,h⟩)
    obtain ⟨next,nextI,nextRule⟩ := sharp_inner_truth_step Z dc ac lc rc qc hc kI bounded
    have eq : next = V.app u (V.succ k) := by
      rw [V.run_eval hf hu hr _ ko]
      exact V.laws.ext _ _ fun i => (nextRule i).trans (hstep _ (hu.2 _ ko).1 i).symm
    exact eq ▸ nextI

end IU13B2.Dyadic.InternalTree.Loom
