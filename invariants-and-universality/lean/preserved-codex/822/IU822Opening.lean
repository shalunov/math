import IU822Round
import IU822Baire

/-! Meet all reply requirements inside the cylinder fixed by the opening
move of the first player. The opening history is empty in every play. -/
namespace IU822Internal
open FirstOrder FirstOrder.Language DiagProb
universe u
variable {M : Type u} [L.Structure M]

theorem categoryWins.opening (h : M ⊨ zf) {A s b : M} (hw : categoryWins A s b)
    (hs : strategy s) (hb : zero b) : ∃ r, regularInput s r ∧ openingFits s b r := by
  obtain ⟨z, hz, fi, fii⟩ := zf_play h hs hs
  have hown : owns b b := ⟨b, b, zf_add_zero h (hb.nat h) hb, .inl ⟨hb, rfl⟩⟩
  have hl := hw.legal_on_play h hz (fun _ => fi) (fun _ => fii) hown
    (fun j hj => (hb j hj).elim)
  obtain ⟨p, n, c, hp, _⟩ := hl
  obtain ⟨x, hx, hxp⟩ := hp.1.extend h
  obtain ⟨F, Y, hf, hu⟩ := zf_offSeq h s
  obtain ⟨r, hr, hrx, meet⟩ := zf_meet_dense h hf
    (fun k U hk ha => offGraph.dense h ((hu k U hk).mp ha)) hx hp.1.length
  refine ⟨r, ⟨hr, fun k hk => ?_⟩, ?_⟩
  · obtain ⟨U, hU, _⟩ := zf_off h s k
    exact (hU r).mp (meet k U hk ((hu k U hk).mpr hU))
  · intro y i hy hi _ hyi
    have e := zf_zero_unique h hi hb
    subst i
    obtain ⟨q, a, hq, ha, hza⟩ := Continue.on_turn h (fun _ => fi) (fun _ => fii) hown
    have hfii : ¬zero b → followsII y s := fun hn => (hn hb).elim
    obtain ⟨t, d, ht, hd, hyd⟩ := Continue.on_turn h (fun _ => hyi) hfii hown
    have eq := CodeChoice.prefix_eq h (fun j hj => (hb j hj).elim) hq ht
    subst t
    have ea := (hs.eval hq.1).unique ha hd
    subst d
    have hpy := hp.transfer (z := y) (fun v => (hz.sameAt hy hza hyd v).mp)
    have hly := hw.legal_on_play h hy (fun _ => hyi) hfii hown
      (fun j hj => (hb j hj).elim)
    exact safeAt.mk h hy hly hpy ⟨hxp.1, fun j hj v =>
      (hxp.2 j hj v).trans (hrx j hj v).symm⟩

end IU822Internal
