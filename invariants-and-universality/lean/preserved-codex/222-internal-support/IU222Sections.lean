import IU222Conditional
open IU16410 IU823FO IU823FO.Machine
noncomputable section
namespace IU222FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ}

variable {I J U i a H r : M.obj}

theorem typical_congr {P Q : M.obj → Prop} (h : ∀ r, Rows M I r → (P r ↔ Q r)) :
    Typical M I P ↔ Typical M I Q :=
  ⟨fun t => t.imp (fun r hr => (h r hr).mp),fun t => t.imp (fun r hr => (h r hr).mpr)⟩

/-- The Fubini inlet concerns only coded events, with the same cover notion
    on each factor and the same internal splicing operation. -/
def Sections (M : Model.{u}) :=
  ∀ I J U, CountableIn M I → M.sub J I → Complement M I J U →
    ∀ E, Typical M I (fun r => M.mem r E) ↔
      Typical M J (fun r => Typical M U (fun t => M.mem (splice M I J r t) E))

theorem section_iff (f : Sections M) (c : CountableIn M I)
    (j : M.sub J I) (h : Complement M I J U)
    {P : M.obj → Prop} (p : D (base M) P) :
    Typical M I P ↔ Typical M J (fun r => Typical M U (fun t => P (splice M I J r t))) := by
  obtain ⟨E,e⟩ := event_set I p
  refine Iff.trans ?_ ((f I J U c j h E).trans ?_)
  · exact typical_congr (fun r hr => ((e r).trans (and_iff_right hr)).symm)
  · apply typical_congr
    intro r _
    exact typical_congr (fun t _ => (e _).trans (and_iff_right (spliced _ _ _ _ _)))

theorem retained (h : Complement M I (single M i) J) : M.sub J I :=
  fun _ hz => ((h _).mp hz).1

theorem omitted (hi : M.mem i I) (h : Complement M I (single M i) J) :
    Complement M I J (single M i) := by
  intro j
  rw [h,single_mem]
  constructor
  · rintro rfl
    exact ⟨hi,fun p => p.2 rfl⟩
  · rintro ⟨hj,u⟩
    exact byContradiction (fun n => u ⟨hj,n⟩)

theorem redraw_splice (h : Complement M I (single M i) J) (r t : M.obj) :
    splice M I J r t = redraw M I r i (row M t i) := by
  apply rows_eq (spliced _ _ _ _ _) (redrawn _ _ _ _ _)
  intro j hj
  rw [splice_at hj,redraw_at hj,h,single_mem]
  by_cases e : j = i
  · subst j; simp
  · simp [e,hj]

theorem keep_draw (j : M.sub J I) (r t a : M.obj) :
    draw M J a (splice M I J r t) = draw M J a r := by
  apply draw_congr
  intro i hi
  rw [splice_at (j _ hi),ite_eq_left hi]

def CanDelete (M : Model.{u}) (I J i a H r : M.obj) :=
  ∀ d, M.mem d (Output M I a H r) → ¬ Cone M (X M a r i) d →
    Conditional M I J (single M i) a H (draw M J a r) d

/-- The finite part is shared by every label of the frozen section.  No
    measurable choice of the finite parts as a function of the head is used. -/
theorem frozen_delete (s : FiniteSlices M) (hi : M.mem i I)
    (j : Complement M I (single M i) J) (h : FiniteOutput M I H) (a r : M.obj) :
    Typical M (single M i) (fun t => CanDelete M I J i a H (splice M I J r t)) := by
  obtain ⟨q,hq,e⟩ := slice_graph h a r i
  obtain ⟨K,_,_,good⟩ := s q hq (row M a i) i
  have agree (t) : Output M I a H (splice M I J r t) =
      read M q (degree (join (row M a i) (row M t i))) := by
    rw [Output,redraw_splice j,draw_redraw,e]
  apply good.imp
  intro t _ u d hd hn
  rw [agree] at hd
  have hx : X M a (splice M I J r t) i = join (row M a i) (row M t i) := by
    rw [X,redraw_splice j,redraw_at hi,ite_eq_left rfl]
  rw [hx] at hn
  have hk : M.mem d K := byContradiction (fun n => hn (u.2 d hd n))
  rw [keep_draw (retained j),conditional_iff]
  apply good.imp
  intro y _ hy
  rw [agree]
  exact hy.1 d hk

theorem delete_row (s : FiniteSlices M) (f : Sections M) (c : CountableIn M I)
    (hi : M.mem i I) (j : Complement M I (single M i) J)
    (h : FiniteOutput M I H) (a : M.obj) :
    Typical M I (CanDelete M I J i a H) := by
  apply (section_iff f c (retained j) (omitted hi j) (P:=CanDelete M I J i a H)
    (by unfold CanDelete Output X row single; fs222)).mpr
  exact typical_all (fun r _ => frozen_delete s hi j h _ _)

theorem omitted_row (f : Sections M) (c : CountableIn M I)
    (j : M.sub J I) (h : Complement M I J U) (hi : M.mem i U)
    (a B : M.obj) (b : FiniteOutput M J B) :
    Typical M I (fun r => ∀ d, M.mem d (Output M J a B r) → ¬ Cone M (X M a r i) d) := by
  apply (section_iff f c j h (P:=fun r => ∀ d, M.mem d (Output M J a B r) →
      ¬ Cone M (X M a r i) d) (by unfold Output X row; fs222)).mpr
  apply typical_all
  intro r _
  obtain ⟨p,q⟩ := b _ (draw_degrees M J a r)
  apply (frozen_diffuse hi (row M a i) p q).subset
  intro t _ hn
  apply byContradiction
  intro ne
  apply hn
  intro d hd he
  obtain ⟨y,rfl,hy⟩ := he
  rw [Output,keep_draw j] at hd
  obtain ⟨hi',ni⟩ := (h i).mp hi
  rw [X,splice_at hi',ite_eq_right ni] at hy
  exact ne ⟨y,hd,hy⟩

theorem delete_event (M : Model.{u}) (I J i a H : M.obj) :
    ∃ E, ∀ r, M.mem r E ↔ Rows M I r ∧ CanDelete M I J i a H r :=
  event_set I (by unfold CanDelete Output X row single; fs222)

end IU222FO
