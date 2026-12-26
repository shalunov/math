import IU822Sim

namespace IU822Internal
open FirstOrder FirstOrder.Language StrategyCoding
universe u
variable {M : Type u} [L.Structure M]

theorem winsI.tail (h : M ⊨ zf) {A r s w : M} (hw : winsI A r s)
    (hc : strategyCode s w) {d : M} (hd : degree d) (ha : above d w) : row A r d := by
  obtain ⟨x,hxd,hx⟩ := ha
  have hx' := hx.2.1
  obtain ⟨z,hz,hf,hr⟩ := zf_playAgainstI h hc.1 (hx'.baire h)
  obtain ⟨y,hy,_⟩ := zf_decode h hz
  have red := Sim.simulate (who := true) h hc hx hz ⟨hf,hr⟩ hy
  have hxdeg := hd.representative hxd
  have hydeg := hxdeg.changeRepresentative ((hxdeg.2 y).mpr
    ⟨red,hy.recover h hx' (.inr hr)⟩)
  exact (sectionWin_iff h hy hydeg A r).mp (hw z hz hf)

theorem winsII.tail (h : M ⊨ zf) {A r s w : M} (hw : winsII A r s)
    (hc : strategyCode s w) {d : M} (hd : degree d) (ha : above d w) : ¬row A r d := by
  obtain ⟨x,hxd,hx⟩ := ha
  have hx' := hx.2.1
  obtain ⟨z,hz,hf,hr⟩ := zf_playAgainstII h hc.1 (hx'.baire h)
  obtain ⟨y,hy,_⟩ := zf_decode h hz
  have red := Sim.simulate (who := false) h hc hx hz ⟨hf,hr⟩ hy
  have hxdeg := hd.representative hxd
  have hydeg := hxdeg.changeRepresentative ((hxdeg.2 y).mpr
    ⟨red,hy.recover h hx' (.inl hr)⟩)
  exact fun e => hw z hz hf ((sectionWin_iff h hy hydeg A r).mpr e)

/-- All quotient degrees above the record agree with the cone test. -/
theorem winningCode.tail (h : M ⊨ zf) {A r w : M} (hw : winningCode A r w)
    {d : M} (hd : degree d) (ha : above d w) : row A r d ↔ coneRow A r := by
  obtain ⟨_,s,hc,hi | hii⟩ := hw
  · exact ⟨fun _ => ⟨w,hc.2.1,fun _ => hi.tail h hc⟩,fun _ => hi.tail h hc hd ha⟩
  · exact iff_of_false (hii.tail h hc hd ha) (zf_negative_side h hc.1 hii)

theorem lookupDomain.diagonal (h : M ⊨ zf) {A H c r : M} (ht : coneTest A H)
    (hr : lookupDomain A c r) : good A H c r := by
  intro d hd ha
  obtain ⟨x,hx⟩ := hd
  obtain ⟨w,hw,hrw⟩ := hr.at_degree h hx ha
  exact (hw.tail h ⟨x,hx⟩ ((hx.above_iff w).mpr hrw)).trans
    ((ht r).trans (and_iff_right hw.1)).symm

/-- Inside ZF + AD the row records are a member relation with total domain.
The evaluation equivalence is simultaneous in all degrees, at every oracle
and every point with a record readable from its join. -/
theorem internal_records_and_diagonal (h : M ⊨ zf) (had : internalAD M) (A : M) :
    ∃ H R : M, coneTest A H ∧ rowRecords A R ∧
      (∀ r w, app R r w → binary r ∧ binary w) ∧
      (∀ r, binary r → ∃ w, app R r w) ∧
      ∀ c : M, ∃ E : M, lookupSet A c E ∧
        ∀ r d : M, mem r E → degree d → aboveJoin d c r → (row A r d ↔ mem r H) := by
  obtain ⟨H,ht,_⟩ := zf_coneTest h A
  obtain ⟨R,hR,hb,hdom⟩ := ad_internal_records h had A
  refine ⟨H,R,ht,hR,hb,hdom,fun c => ?_⟩
  obtain ⟨E,hE,_⟩ := zf_lookupSet h A c
  exact ⟨E,hE,fun r d hr => ((hE r).mp hr).2.diagonal h ht d⟩

end IU822Internal
