import SharpTruthTable
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {D A L R Q H K S T : V.obj}

/-- Exact extensional uniqueness of the full internal Tarski table.
Foundation is applied to a real internal set of disagreement ranks. -/
theorem sharp_tarski_unique (rank : V.Map K D V.omega)
    (children : sharpChildren V D K L R H)
    (hs : ∀ i, V.mem i S ↔ V.mem i D ∧ sharpTruthStep V A L R Q H S i)
    (ht : ∀ i, V.mem i T ↔ V.mem i D ∧ sharpTruthStep V A L R Q H T i) :
    S = T := by
  obtain ⟨B,hB⟩ := V.cut V.omega (push D (push K (push S (V.env T))))
    (fun s => ∃ i, V.mem i (s 1) ∧ V.atPair (s 2) i (s 0) ∧
      ¬ (V.mem i (s 3) ↔ V.mem i (s 4))) (by int16410)
  change ∀ r, V.mem r B ↔ V.mem r V.omega ∧
    (∃ i, V.mem i D ∧ V.atPair K i r ∧ ¬ (V.mem i S ↔ V.mem i T)) at hB
  apply V.laws.ext
  intro i
  apply Classical.byContradiction
  intro diff
  have hi : V.mem i D := by
    apply Classical.byContradiction
    intro no
    exact diff ⟨fun s => (no ((hs i).mp s).1).elim,fun t => (no ((ht i).mp t).1).elim⟩
  have exists_bad := (hB _).mpr ⟨(rank.2 i hi).1,i,hi,(rank.2 i hi).2,diff⟩
  obtain ⟨r,br,min⟩ := V.laws.foundation B (nonempty_set exists_bad)
  obtain ⟨_,j,hj,rj,diffj⟩ := (hB r).mp br
  have near (k : V.obj) (e : V.atPair L j k ∨ V.atPair R j k ∨ V.atPair H j k) :
      V.mem k S ↔ V.mem k T := by
    obtain ⟨hk,less⟩ := children j k hj e
    rw [map_at rank rj] at less
    apply Classical.byContradiction
    intro conflict
    exact min _ less ((hB _).mpr ⟨(rank.2 k hk).1,k,hk,(rank.2 k hk).2,conflict⟩)
  apply diffj
  rw [hs,ht]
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
    · intro e k hk
      exact (near k (.inr (.inr hk))).mp (e k hk)
    · intro e k hk
      exact (near k (.inr (.inr hk))).mpr (e k hk)

end IU13B2.Dyadic.InternalTree.Loom
