import SharpMarkedInnerTruthRun
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 17000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {I : V.obj → Prop}

def sharpBTruthRead : SharpBoundedFormula :=
  .someMem 3 (.someMem 4 (.someMem 6 ((sharpBAtPair 4 3 2).and
    ((sharpBSucc 1 2).and ((sharpBAtPair 5 1 0).and (.mem 3 0))))))

theorem sharp_btruth_read_sat (K u W i : V.obj) :
    sharpBTruthRead.sat V (push i (push K (push u (push V.omega (V.env W))))) ↔
      ∃ n m P, V.mem n V.omega ∧ V.mem m V.omega ∧ V.mem P W ∧
        V.atPair K i n ∧ m = V.succ n ∧ V.atPair u m P ∧ V.mem i P := by
  unfold sharpBTruthRead
  simp only [SharpBoundedFormula.sat_someMem,SharpBoundedFormula.sat_and,
    sharp_bat_pair_sat,sharp_bsucc_sat,SharpBoundedFormula.sat]
  exact ⟨fun ⟨n,nn,m,mm,P,pp,k,s,u,y⟩ => ⟨n,m,P,nn,mm,pp,k,s,u,y⟩,
    fun ⟨n,m,P,nn,mm,pp,k,s,u,y⟩ => ⟨n,nn,m,mm,P,pp,k,s,u,y⟩⟩

theorem sharp_inner_original_tarski (Z : SharpActualInnerZF V I)
    (φ : Formula) (p q : V.obj) (code : ∀ x, φ.holds V.mem (push x (push p (V.env q))) ↔ I x)
    {D A L R Q H K : V.obj} (dc : I D) (ac : I A) (lc : I L) (rc : I R)
    (qc : I Q) (hc : I H) (kc : I K) (rank : V.Map K D V.omega)
    (children : sharpChildren V D K L R H) :
    ∃ S, I S ∧ ∀ i, V.mem i S ↔ V.mem i D ∧ sharpTruthStep V A L R Q H S i := by
  obtain ⟨f,hf,hstep⟩ := sharp_truth_operator V D A L R Q H
  have emp : V.mem V.empty (V.power D) :=
    (V.laws.power_spec _ _).mpr (fun i h => (V.laws.empty_spec i h).elim)
  obtain ⟨u,hu,hr⟩ := V.iterate hf emp
  have bound (i j : V.obj) (hi : V.mem i D) (rel : V.atPair L i j ∨ V.atPair R i j ∨ V.atPair H i j) :=
    (children i j hi rel).1
  have uc := sharp_inner_original_truth_run Z φ p q code dc ac lc rc qc hc bound hf hu hr hstep
  obtain ⟨W,wc,rw⟩ := Z.power D dc
  let w := push K (push u (push V.omega (V.env W)))
  have wC (n : Nat) : I (w n) := by
    rcases n with _|_|_|n
    · exact kc
    · exact uc
    · exact Z.ordinals _ V.omega_ord
    · exact wc
  obtain ⟨S,Sc,hh⟩ := sharp_inner_bounded_separation Z dc sharpBTruthRead w wC
  have hS (i : V.obj) : V.mem i S ↔ V.mem i D ∧ (∃ n m P, V.atPair K i n ∧ m = V.succ n ∧
    V.atPair u m P ∧ V.mem i P) := by
    refine (hh i).trans (and_congr_right fun _ => (sharp_btruth_read_sat K u W i).trans ?_)
    constructor
    · rintro ⟨n,m,P,_,_,_,k,e,u,h⟩
      exact ⟨n,m,P,k,e,u,h⟩
    · rintro ⟨n,m,P,k,e,t,h⟩
      have nn := (pair_domain rank k).2
      have mm := (pair_domain hu t).1
      have Pc := sharp_inner_original_truth_iterates Z φ p q code dc ac lc rc qc hc bound hf hu hr hstep m mm
      exact ⟨n,m,P,nn,mm,(rw _).mpr
        ⟨map_at hu t ▸ Pc,(V.laws.power_spec _ _).mp (pair_domain hu t).2⟩,k,e,t,h⟩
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
  refine ⟨S,Sc,?_⟩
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
