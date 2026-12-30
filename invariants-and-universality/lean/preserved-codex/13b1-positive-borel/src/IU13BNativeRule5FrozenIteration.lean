import IU13BNativeRule5FrozenGlobal

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 50000000
set_option maxRecDepth 8000

open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5.Scope
variable {V : ZFCModel.{0}}

open HistoryMark
/- The internal iteration from SharpTruthSchedule, SharpTruthStability
and SharpTruthTable at e6547f07c0a1db313632dc46dc61242e8cc46272,
using the identical truth step from the history marker. -/
/-- Build the actual step operator on the internal powerset. -/
theorem sharp_truth_operator (V : ZFCModel.{0}) (D A L R Q H : V.obj) :
    ∃ f, V.Map f (V.power D) (V.power D) ∧
      ∀ P, V.mem P (V.power D) → ∀ i,
        V.mem i (V.app f P) ↔ V.mem i D ∧ sharpTruthStep V A L R Q H P i := by
  let s := push D (push A (push L (push R (push Q (V.env H)))))
  obtain ⟨f,z⟩ := V.relate (V.power D) (V.power D) s
    (fun u => ∀ i, V.mem i (u 1) ↔ V.mem i (u 2) ∧
      sharpTruthStep V (u 3) (u 4) (u 5) (u 6) (u 7) (u 0) i)
    (by unfold sharpTruthStep; int16410)
  change V.Rel (V.power D) (V.power D) f (fun P W => ∀ i, V.mem i W ↔
    V.mem i D ∧ sharpTruthStep V A L R Q H P i) at z
  refine ⟨f,z.map (fun P _ => ?_)⟩
  obtain ⟨W,b⟩ := V.cut D (push A (push L (push R (push Q (push H (V.env P))))))
    (fun u => sharpTruthStep V (u 1) (u 2) (u 3) (u 4) (u 5) (u 6) (u 0))
    (by unfold sharpTruthStep; int16410)
  change ∀ i, V.mem i W ↔ V.mem i D ∧ sharpTruthStep V A L R Q H P i at b
  exact ⟨W,(V.laws.power_spec _ _).mpr (fun i h => ((b i).mp h).1),b,
    fun Z _ c => V.laws.ext _ _ (fun i => (c i).trans (b i).symm)⟩

variable {D A L R Q H K f u : V.obj}

/-- Real syntax/assignment nodes carry a finite *internal* rank.
All child readings, including every instance under universal
quantification, have strictly smaller rank. -/
def sharpChildren (V : ZFCModel.{0}) (D K L R H : V.obj) : Prop :=
  ∀ i j, V.mem i D → (V.atPair L i j ∨ V.atPair R i j ∨ V.atPair H i j) →
    V.mem j D ∧ V.mem (V.app K j) (V.app K i)

theorem sharp_truth_stability (rank : V.Map K D V.omega)
    (child : sharpChildren V D K L R H)
    (hf : V.Map f (V.power D) (V.power D))
    (hu : V.Map u V.omega (V.power D)) (hr : V.Runs f u V.empty)
    (hstep : ∀ P, V.mem P (V.power D) → ∀ i,
      V.mem i (V.app f P) ↔ V.mem i D ∧ sharpTruthStep V A L R Q H P i) :
    ∀ i n m, V.mem i D → V.mem n V.omega → V.mem m V.omega →
      V.mem (V.app K i) n → V.mem (V.app K i) m →
      (V.mem i (V.app u n) ↔ V.mem i (V.app u m)) := by
  let bad (r : V.obj) := ∃ i n m F G,
    V.mem i D ∧ V.atPair K i r ∧ V.mem n V.omega ∧ V.mem m V.omega ∧
      V.mem r n ∧ V.mem r m ∧ V.atPair u n F ∧ V.atPair u m G ∧
      ¬ (V.mem i F ↔ V.mem i G)
  obtain ⟨B,hB⟩ := V.cut V.omega (push D (push K (push V.omega (V.env u))))
    (fun s => ∃ i n m F G, V.mem i (s 1) ∧ V.atPair (s 2) i (s 0) ∧
      V.mem n (s 3) ∧ V.mem m (s 3) ∧ V.mem (s 0) n ∧ V.mem (s 0) m ∧
      V.atPair (s 4) n F ∧ V.atPair (s 4) m G ∧ ¬ (V.mem i F ↔ V.mem i G))
    (by int16410)
  change ∀ r, V.mem r B ↔ V.mem r V.omega ∧ bad r at hB
  intro i n m hi hn hm rn rm
  apply Classical.byContradiction
  intro fail
  have hne : B ≠ V.empty := nonempty_set ((hB _).mpr
    ⟨(rank.2 i hi).1,i,n,m,_,_,hi,(rank.2 i hi).2,hn,hm,rn,rm,(hu.2 n hn).2,(hu.2 m hm).2,fail⟩)
  obtain ⟨r,rB,first⟩ := V.laws.foundation B hne
  obtain ⟨_,i,n,m,F,G,hi,ki,hn,hm,rn,rm,un,um,fail⟩ := (hB r).mp rB
  have ri := map_at rank ki
  have eF := map_at hu un
  have eG := map_at hu um
  subst r F G
  have ps (x : V.obj) (hx : V.mem x V.omega) (h : V.mem (V.app K i) x) :
      ∃ y, V.mem y V.omega ∧ x = V.succ y := by
    rcases V.pred x hx with rfl|z
    · exact (V.laws.empty_spec _ h).elim
    · exact z
  obtain ⟨n₀,hn₀,rfl⟩ := ps n hn rn
  obtain ⟨m₀,hm₀,rfl⟩ := ps m hm rm
  have stable (j : V.obj) (hj : V.atPair L i j ∨ V.atPair R i j ∨ V.atPair H i j) :
      V.mem j (V.app u n₀) ↔ V.mem j (V.app u m₀) := by
    obtain ⟨hjD,small⟩ := child i j hi hj
    have lt (z : V.obj) (hz : V.mem z V.omega) (rid : V.mem (V.app K i) (V.succ z)) :
        V.mem (V.app K j) z := by
      rcases (V.mem_succ z _).mp rid with h|h
      · exact V.omega_ord.2.1 _ hz _ h _ small
      · exact h ▸ small
    apply Classical.byContradiction
    intro neg
    exact first _ small ((hB _).mpr ⟨(rank.2 j hjD).1,j,n₀,m₀,_,_,hjD,
      (rank.2 j hjD).2,hn₀,hm₀,lt n₀ hn₀ rn,lt m₀ hm₀ rm,(hu.2 n₀ hn₀).2,(hu.2 m₀ hm₀).2,neg⟩)
  apply fail
  rw [V.run_eval hf hu hr _ hn₀,V.run_eval hf hu hr _ hm₀,
    hstep _ (hu.2 _ hn₀).1,hstep _ (hu.2 _ hm₀).1]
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
      exact ⟨ha,hb,(imp_congr (stable a (.inl ha)) (stable b (.inr (.inl hb)))).mp e⟩
    · rintro ⟨ha,hb,e⟩
      exact ⟨ha,hb,(imp_congr (stable a (.inl ha)) (stable b (.inr (.inl hb)))).mpr e⟩
  · apply and_congr Iff.rfl
    constructor
    · intro e j hj
      exact (stable j (.inr (.inr hj))).mp (e j hj)
    · intro e j hj
      exact (stable j (.inr (.inr hj))).mpr (e j hj)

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
    (by sets16410)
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


end IU13B1.RankClock.Rule5.Scope
