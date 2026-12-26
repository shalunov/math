import IU311InternalOrbitSupply

open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 7900

variable {d h n t' layout E G : M.obj}

/-- The same internally definable least-code machinery realizes
arbitrary true local growth, even if the preserved requirements are
not globally open or dense before a separately coded restriction. -/
theorem schedule_from_true_growth
    (fi : Injects M d h) (fn' : ∀ i, M.mem i d → M.mem (read M h i) M.omega)
    (nonempty : ∀ i, M.mem i d → read M layout i ≠ M.empty)
    (enum : ∀ v, Seen M n t' v → ∃ k : N M, read M E k.v = v)
    (extend : ∀ a x, ColoredMark M d n t' layout a x → ∀ j : N M,
      ∃ b y, ColoredMark M d n t' layout b y ∧ M.sub a b ∧ M.sub x y ∧ StageCoverage M d h n t' E G j b y) :
    ∃ x, RealizesBoard M d n t' layout G x := by
  let w := schedule M d h n t' layout E G
  have w0 : w 0 = cp 0 0 := iter_zero _ scheduleStep_def
  have wS (j : N M) : w (S j) = scheduleStep M d h n t' layout E G j (w j) :=
    iter_succ _ scheduleStep_def _
  have δ : D (base M) (fun i => ColoredMark M d n t' layout
      (markDomain M d h (w (asN M i))) (markGraph M d h E (w (asN M i)))) :=
    dColoredMark (V.const d) (V.const n) (V.const t') (V.const layout)
      (vMarkDomain (schedule_num (Num.norm (V.root M)))) (vMarkGraph (schedule_num (Num.norm (V.root M))))
  have helper (j : N M) (hmark : ColoredMark M d n t' layout (markDomain M d h (w j))
      (markGraph M d h E (w j))) :
      ScheduleEdge M d h n t' layout E G j (w j) (w (S j)) := by
    rw [wS]
    obtain ⟨b,y,fits,ab,xy,coverage⟩ := extend _ _ hmark j
    have numbered (i) (hi : M.mem i b) : ∃ k : N M, read M E k.v = read M y i :=
      enum _ (seen_of_color (nonempty _ (fits.slots _ hi)) (fits.color _ hi))
    obtain ⟨v,ed,eg⟩ := encode_finite_mark fi fn' fits.small fits.slots fits.array numbered
    apply (IU622F.least_spec (dScheduleEdge (Num.const j) (Num.const (w j)) (Num.norm (V.root M)))
      ⟨v,?_⟩).1
    dsimp only [ScheduleEdge]
    rw [ed,eg]
    exact ⟨fits,ab,xy,coverage⟩
  have mark (j : N M) : ColoredMark M d n t' layout (markDomain M d h (w j))
      (markGraph M d h E (w j)) := by
    apply D.ind (r:=fun j => ColoredMark M d n t' layout (markDomain M d h (w j))
      (markGraph M d h E (w j))) δ _ _ j
    · rw [w0,zero_domain,zero_graph]
      exact empty_colored _ _ _ _
    · exact fun j mark => (helper j mark).1
  have ok : ScheduleCorrect M d h n t' layout E G :=
    ⟨mark,fun j => (helper j (mark j)).2.2.1,fun j => (helper j (mark j)).2.2.2⟩
  exact ⟨_,limit_realizes ok fn' nonempty enum⟩

theorem realization_has_presentation {layout x src : M.obj} (_hs : ArrayOn M d src)
    (e : RealizesBoard M d n (presented M n d layout src) layout G x) :
    presented M n d layout x = presented M n d layout src :=
  presented_exact (enumeration_of_realization e)
    (tab_spec _ (vGather (V.const d) (V.const layout) (V.const src) (V.root M))).1

theorem vector_presentation {layout x : M.obj} (_hn : M.mem n M.omega)
    (fi : Injects M d h) (fn' : ∀ i, M.mem i d → M.mem (read M h i) M.omega)
    (hx : ArrayOn M d x) :
    Vector M n (presented M n d layout x) := by
  have on := (tab_spec n (vGather (V.const d) (V.const layout) (V.const x) (V.root M))).1
  refine ⟨on,fun i hi => ?_⟩
  let sel (k : M.obj) := slotInverse M d h (asN M k)
  let value (k : M.obj) :=
    if M.mem (sel k) d ∧ M.mem i (read M layout (sel k)) then read M x (sel k) else blank M
  have vSel : V (base M) sel := vSlotInverse (Num.norm (V.root M))
  have valV : V (base M) value := V.ite
    ((vSel.mem (V.const d)).and ((V.const i).mem ((V.const layout).rd vSel)))
    ((V.const x).rd vSel) (V.const _)
  obtain ⟨p,onP,ep⟩ := map_exists M.omega valV
  refine ⟨p,⟨onP,fun k hk => ?_⟩,fun z => ?_⟩
  · rw [ep k hk]
    unfold value
    split
    · rename_i e
      exact (letter_iff _ _).mpr (.inl (hx.2 _ e.1))
    · exact (letter_iff _ _).mpr (.inr rfl)
  · rw [presentation_spec hx hi]
    constructor
    · rintro ⟨k,kd,cl,rfl⟩
      let q : N M := ⟨read M h k,fn' _ kd⟩
      have sel' : sel q.v = k := slotInverse_value fi kd (fn' _ kd)
      refine ⟨hx.2 _ kd,q,?_⟩
      rw [ep _ q.ok]
      unfold value
      rw [sel',ite_eq_left (show M.mem k d ∧ M.mem i (read M layout k) from ⟨kd,cl⟩)]
    · rintro ⟨real,j,eq⟩
      rw [ep _ j.ok] at eq
      by_cases hit : M.mem (sel j.v) d ∧ M.mem i (read M layout (sel j.v))
      · exact ⟨_,hit.1,hit.2,(ite_eq_left hit).symm.trans eq⟩
      · rw [show value j.v = blank M from ite_eq_right hit] at eq
        exact (blank_invalid M (eq.symm ▸ real)).elim

end IU311Internal

#print axioms IU311Internal.schedule_from_true_growth
#print axioms IU311Internal.vector_presentation
