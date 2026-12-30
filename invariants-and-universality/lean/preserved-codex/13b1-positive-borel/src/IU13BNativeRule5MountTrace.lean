import IU13BNativeRule5BranchGame

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000

open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.RankClock.Rule5
namespace IU13B1.NativeProjection
variable {V : ZFCModel.{0}} {δ κ f : V.obj}

/-- Relabel all indices of the trace at once, breaking ties by the index.
Every strict comparison of the original ordinal entries survives. -/
theorem narrow_ordinal_trace
    (d : Inaccessible V δ) (ok : V.Ordinal κ) (dk : V.mem δ κ)
    (fm : V.Map f V.omega κ) :
    ∃ u, V.Map u V.omega δ ∧ ∀ i j, V.mem i V.omega → V.mem j V.omega →
      V.mem (V.app f i) (V.app f j) → V.mem (V.app u i) (V.app u j) := by
  obtain ⟨a,am,aid⟩ := Frame.identity_exists V
  have ak : V.Map a V.omega κ :=
    ⟨am.1,fun i iw => ⟨ok.1 _ (ok.1 _ dk _ d.2.1) _ (am.2 i iw).1,(am.2 i iw).2⟩⟩
  obtain ⟨r,well,read⟩ := lex_order ok fm ak ak
    (fun i j iw jw eq _ => (aid i iw).symm.trans (eq.trans (aid j jw)))
  obtain ⟨u,label⟩ := Labels.initial_labels well d.1.1
    (fun _ _ _ sub _ big => smaller d.1 d.2.1 (trans big (sub_bound sub)))
  have um := label.2.1
  have inj := label.inj well
  refine ⟨u,um,?_⟩
  intro i j iw jw lt
  rcases d.1.1.2.2 _ _ (um.2 i iw).1 (um.2 j jw).1 with eq|ij|ji
  · have e := inj _ _ iw jw eq
    subst j
    exact (not_self V _ lt).elim
  · exact ij
  · obtain ⟨k,ki,ku⟩ := (label.2.2 _ _ (um.2 _ iw).2).2 _ ji
    have e := inj _ _ (pair_domain um ku).1 jw (map_at um ku)
    subst k
    rcases read _ _ jw iw ki with same|rev
    · rw [same] at lt
      exact (not_self V _ lt).elim
    · exact (not_self V _ (ok.2.1 _ (fm.2 _ jw).1 _ lt _ rev)).elim

end IU13B1.NativeProjection
