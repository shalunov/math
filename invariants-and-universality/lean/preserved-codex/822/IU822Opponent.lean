import IU822Records
import IU822Split
namespace IU822Internal
open FirstOrder FirstOrder.Language Oracle StrategyCoding
universe u
variable {M : Type u} [L.Structure M]

theorem decode.bit_column (h : M ⊨ zf) {z x y i k : M} (hy : decode z y) (hx : binary x)
    (hi : nat i) (hk : nat k) (he : ∀ b, app z i b ↔ app x k b) (b : M) :
    app y i b ↔ app x k b := by
  rw [hy.2, (decode_self h hx).2]
  exact ⟨fun ⟨_,hb,a,ha,hz⟩ => ⟨hk,hb,a,(he _).mp ha,hz⟩,
    fun ⟨_,hb,a,ha,hz⟩ => ⟨hi,hb,a,(he _).mpr ha,hz⟩⟩

theorem decode.even (h : M ⊨ zf) {z x y : M} (hy : decode z y) (hx : binary x)
    (hr : readsI z x) : readsI y x := by
  intro k hk
  obtain ⟨i,hi,he⟩ := hr k hk
  exact ⟨i,hi,hy.bit_column h hx hi.nat.2.2 hk he⟩

theorem decode.odd (h : M ⊨ zf) {z x y : M} (hy : decode z y) (hx : binary x)
    (hr : readsII z x) : readsII y x := by
  intro k hk
  obtain ⟨i,j,hi,hj,he⟩ := hr k hk
  exact ⟨i,j,hi,hj,hy.bit_column h hx (hi.nat.2.2.succ h hj) hk he⟩

theorem decode.recover (h : M ⊨ zf) {z x y : M} (hy : decode z y) (hx : binary x)
    (hr : readsI z x ∨ readsII z x) : turingLe x y := by
  obtain ⟨a,b,e⟩ := zf_split h hy.1
  rcases hr with hr | hr
  · have eq := (e.readsI_iff h hx).mp (hy.even h hx hr)
    exact eq.symm ▸ e.left h
  · have eq := (e.readsII_iff h hx).mp (hy.odd h hx hr)
    exact eq.symm ▸ e.right h

theorem zf_above_two (h : M ⊨ zf) {x y : M} (hx : binary x) (hy : binary y) :
    ∃ d, degree d ∧ above d x ∧ above d y := by
  obtain ⟨j,hj⟩ := zf_interleave h hx hy
  obtain ⟨d,hd,_⟩ := zf_degreeOf h hj.1
  exact ⟨d,⟨j,hd⟩,(hd.above_iff x).mpr (hj.left h),(hd.above_iff y).mpr (hj.right h)⟩

theorem zf_positive_side_cone (h : M ⊨ zf) {A r s : M} (hs : strategy s)
    (hw : winsI A r s) {b : M} (hb : binary b) :
    ∃ d, degree d ∧ above d b ∧ row A r d := by
  obtain ⟨z,hz,hf,hr⟩ := zf_playAgainstI h hs (hb.baire h)
  obtain ⟨y,hy,_⟩ := zf_decode h hz
  obtain ⟨d,hd,_⟩ := zf_degreeOf h hy.1
  exact ⟨d,⟨y,hd⟩,(hd.above_iff b).mpr (hy.recover h hb (.inr hr)),
    (sectionWin_iff h hy hd A r).mp (hw z hz hf)⟩

theorem zf_negative_side (h : M ⊨ zf) {A r s : M} (hs : strategy s)
    (hw : winsII A r s) : ¬ coneRow A r := by
  rintro ⟨b,hb,hcone⟩
  obtain ⟨z,hz,hf,hr⟩ := zf_playAgainstII h hs (hb.baire h)
  obtain ⟨y,hy,_⟩ := zf_decode h hz
  obtain ⟨d,hd,_⟩ := zf_degreeOf h hy.1
  have hbd := (hd.above_iff b).mpr (hy.recover h hb (.inl hr))
  exact hw z hz hf ((sectionWin_iff h hy hd A r).mpr (hcone d ⟨y,hd⟩ hbd))

theorem coneRow.winningSide (h : M ⊨ zf) {A r s : M} (hc : coneRow A r)
    (hs : winner A r s) : winsI A r s :=
  hs.2.resolve_right (fun w => zf_negative_side h hs.1 w hc)

end IU822Internal
