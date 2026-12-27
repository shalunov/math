import IU13BEmitClosed

/-! Projection to the two output tapes. Failure to produce *any*
output is a countable union of closed bounded-emission conditions. -/
namespace IU13B.ModelBT.Wadge.Projective
open IU16410 IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}} {e u v a b n : M.obj}

theorem output_iff (he : real M e) (hu : real M u) (hv : real M v)
    (ha : real M a) (hb : real M b) :
    output M M.omega e u v a b ↔ ∃ f, M.Map f M.omega M.omega ∧
      ∀ n, M.mem n M.omega → Stage M e u v a b f n := by
  constructor
  · rintro ⟨f,p,r,s⟩
    exact ⟨f,⟨p.1.1,fun _ hi => ⟨(M.laws.power_spec _ _).mp he _ (p.1.2 _ hi).1,
      (p.1.2 _ hi).2⟩⟩,fun _ hn => stage_of p r s hn⟩
  · rintro ⟨f,m,t⟩
    exact ⟨f,(schedule_reads_iff he hu hv ha hb m).mpr t⟩

theorem output_exists (he : real M e) (u v : M.obj) :
    (∃ a b, output M M.omega e u v a b) ↔ frequent M e := by
  constructor
  · rintro ⟨_,_,_,p,_⟩
    exact p.frequent he
  · intro q
    obtain ⟨f,p⟩ := schedule_of_frequent he q
    obtain ⟨a,r⟩ := make_read M p u
    obtain ⟨b,s⟩ := make_read M p v
    exact ⟨a,b,f,p,r,s⟩

theorem no_output_iff (he : real M e) (u v : M.obj) :
    (¬ ∃ a b, output M M.omega e u v a b) ↔
      ∃ n, M.mem n M.omega ∧ ∀ j, M.mem j e → ¬ M.mem n j := by
  rw [output_exists he u v]
  constructor
  · intro no
    apply Classical.byContradiction
    intro h
    apply no
    intro n hn
    exact Classical.byContradiction fun bad =>
      h ⟨n,hn,fun j m l => bad ⟨j,m,l⟩⟩
  · rintro ⟨n,hn,h⟩ q
    obtain ⟨j,m,l⟩ := q _ hn
    exact h j m l

theorem bounded_closed (he : real M e) (bad : ¬ ∀ j, M.mem j e → ¬M.mem n j) :
    ∃ k, M.mem k M.omega ∧ ∀ d, same M k e d → ¬ ∀ j, M.mem j d → ¬M.mem n j := by
  have hit : ∃ j, M.mem j e ∧ M.mem n j :=
    Classical.byContradiction fun no => bad fun j m t => no ⟨j,m,t⟩
  obtain ⟨j,m,p⟩ := hit
  exact ⟨_,M.laws.infinity.1.2 _ ((M.laws.power_spec _ _).mp he _ m),
    fun _ h k => k j ((h _ ((M.mem_succ _ _).mpr (.inr rfl))).mp m) p⟩

end IU13B.ModelBT.Wadge.Projective
