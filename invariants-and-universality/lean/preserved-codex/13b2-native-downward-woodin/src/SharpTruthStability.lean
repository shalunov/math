import SharpTruthSchedule
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {D A L R Q H K f u : V.obj}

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

end IU13B2.Dyadic.InternalTree.Loom
