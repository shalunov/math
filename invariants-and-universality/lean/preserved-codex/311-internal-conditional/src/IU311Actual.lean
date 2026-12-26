import IU311Chart
open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 2800

variable {q a b c d f L e g R u : M.obj}

structure Streams (M : Model.{u}) (d layout : M.obj) : Prop where
  number : ∃ t, On M d t ∧ Injects M d t ∧ ∀ i, M.mem i d → M.mem (read M t i) M.omega
  rich : Rich M d layout
  regular : ∀ u, Mark M d u → CategoryRules M d u
  bp : ∀ u, Mark M d u → MarkedBP M d u

structure StreamTable (M : Model.{u}) (d L : M.obj) : Prop where
  list : BoardList M d L
  table : ∃ layout n H, Streams M d layout ∧
    ∀ x, ArrayOn M d x → read M L x = observed M n H d layout x

theorem selected_labels (ad : AD M) (s : StreamTable M d L) (hm : Mark M d u) :
    Xh M (Labels M d u L) := by
  obtain ⟨_,_,_,h,_⟩ := s.table
  obtain ⟨_,_,fi,fn'⟩ := h.number
  exact labels_countable (h.regular _ hm) hm s.list (actual_selection ad hm fi fn' (h.bp _ hm))

theorem stream_decided (s : StreamTable M d L) (hm : Mark M d u) : Decided M d u L := by
  obtain ⟨_,_,_,h,he⟩ := s.table
  exact decided_observed (h.regular _ hm) (movable hm h.rich) he
    (fun _ _ => ⟨h.bp _ hm _ (by obj311),h.bp _ hm _ (by obj311)⟩)

theorem pins (ad : AD M) (s : StreamTable M d L) (loc : Locations M q a d f)
    (inter : ∀ p, ArrayOn M q p → OmegaMeet M q (fixSlots M a p))
    (ku : FromSlices M q a) : PinRules M q a d f L := by
  obtain ⟨_,_,_,h,_⟩ := s.table
  obtain ⟨_,_,fi,fn'⟩ := h.number
  exact ⟨loc,s.list,fun _ hp => h.regular _ (marked_place loc hp),
    fun _ hp => actual_selection ad (marked_place loc hp) fi fn'
      (h.bp _ (marked_place loc hp)),inter,ku⟩

theorem shrink_mark (h : Locations M q a d f) {p : M.obj} (hp : ArrayOn M q p)
    (hc : M.sub c a) : Mark M d (place M d c f p) := by
  have sub : M.sub (place M d c f p) (place M d a f p) := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := (shared_place h hp hc _).mp hz
    exact (place_iff h hp _).mpr ⟨i,hc _ hi,rfl⟩
  obtain ⟨hs,x,hx,he⟩ := marked_place h hp
  exact ⟨hs.subset sub,x,hx,fun _ hz => he _ (sub _ hz)⟩

theorem actual_cross (ad : AD M) (l : StreamTable M d L) (r : StreamTable M e R)
    (la : Locations M q a d f) (lb : Locations M q b e g)
    (hc : ∀ i, M.mem i c ↔ M.mem i a ∧ M.mem i b)
    (ia : ∀ p, ArrayOn M q p → OmegaMeet M q (fixSlots M a p))
    (ib : ∀ p, ArrayOn M q p → OmegaMeet M q (fixSlots M b p))
    (ka : FromSlices M q a) (kb : FromSlices M q b)
    (ku : ToSlices M q a b c e g) (ku' : ToSlices M q b a c d f) :
    Residual M q M.empty (fun p => ¬ M.mem p (BadCross M q a b c d f L e g R)) :=
  cross_residual (pins ad l la ia ka) (pins ad r lb ib kb) hc ku ku'
    (fun _ hp => stream_decided l (shrink_mark la hp (fun i hi => ((hc i).mp hi).1)))
    (fun _ hp => stream_decided r (shrink_mark lb hp (fun i hi => ((hc i).mp hi).2)))

theorem actual_sufficiency (ad : AD M) (s : StreamTable M d L)
    (inter : OmegaMeet M d M.empty) (ku : ∀ a, Small M a → M.sub a d → FromSlices M d a) :
    Residual M d M.empty (FromLabel M d L) := by
  obtain ⟨_,_,_,h,_⟩ := s.table
  obtain ⟨_,_,fi,fn'⟩ := h.number
  obtain ⟨W,hw⟩ := slot_windows fi fn'
  exact labels_suffice ⟨inter,ku,h.regular,fun _ hm =>
    actual_selection ad hm fi fn' (h.bp _ hm)⟩ s.list hw

end IU311Internal
