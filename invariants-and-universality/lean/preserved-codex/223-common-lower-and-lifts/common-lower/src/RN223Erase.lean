import RN223Events

/-! If a second observation omits a row, its countably many lower reals
are fixed on a typical section in that row. A positive conditional event
for a common lower real therefore survives removing that coordinate. -/
open IU16410 IU823FO.Machine IU222FO
open IU823FO hiding row
noncomputable section
namespace IU223FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
variable {Γ : Type u} {A : Ctx M Γ}
variable {I J F G i j k a Y W H r d U : M.obj}

theorem const_on {B : M.obj} (u : M.sub G F) (v : M.sub G I)
    (t : M.obj) : Output M G a B (splice M I F r t) = Output M G a B r := by
  unfold Output
  apply congrArg (read M B)
  apply draw_congr
  intro z hz
  rw [splice_at (v _ hz),ite_eq_left (u _ hz)]

theorem fixed_on (sec : Sections M) (c : CountableIn M I) (w : OneOutput M I W)
    (s : Reads M I G a W) (inc : M.sub G F) (sub : M.sub F I)
    (part : Complement M I F U) :
    Typical M F (fun r => ∃ d, (∃ z : Real M, degree z = d) ∧
      Typical M U (fun t => Output M I a W (splice M I F r t) = d)) := by
  obtain ⟨g,B,b⟩ := s
  have k := (section_iff sec c sub part (P:=fun r =>
    Exact M I G a r (Output M I a W r) ∧
    ∀ z, M.mem z (Output M G a B r) ↔ z = Output M I a W r)
      (by unfold Exact Output X row; rn223)).mp b
  apply k.imp
  intro r _ h
  obtain ⟨t,_,v⟩ := witness (countable_sub c (fun z hz => ((part z).mp hz).1)) h
  refine ⟨_,w _ (draw_degrees M I a (splice M I F r t)),h.imp ?_⟩
  intro b _ q
  apply (v.2 _).mp
  rw [const_on inc g.1,← const_on (a:=a) (B:=B) (r:=r) inc g.1 b]
  exact (q.2 _).mpr rfl

def Begin (M : Model.{u}) (I F a Y r : M.obj) :=
  ∀ x : Real M, Cone M x (Output M I a Y r) → May M I F a Y r x

theorem start (sec : Sections M) (c : CountableIn M I) (y : OneOutput M I Y)
    (s : Reads M I F a Y) : Typical M I (Begin M I F a Y) := by
  apply (section_iff sec c s.1.1 (diff_spec M I F) (P:=Begin M I F a Y)
    (by unfold Begin Output; rn223)).mpr
  apply (fixed_on sec c y s (fun _ u => u) s.1.1 (diff_spec M I F)).imp
  rintro b _ ⟨z,_,h⟩
  apply h.imp
  intro t _ e x p
  rw [e] at p
  apply tpPos (tail_count c F)
  apply h.imp
  intro q _ v
  have eq : splice M I F (splice M I F b t) q = splice M I F b q := by
    apply rows_eq (spliced _ _ _ _ _) (spliced _ _ _ _ _)
    intro j hj
    rw [splice_at hj,splice_at hj]
    split
    next u => rw [splice_at hj,ite_eq_left u]
    next => rfl
  rw [eq,v]
  exact p

theorem swap_part (sub : M.sub F I) (p : Complement M I F U) :
    Complement M I U F := by
  intro z
  rw [p]
  exact ⟨fun h => ⟨sub z h,fun k => k.2 h⟩,
    fun h => byContradiction (fun n => h.2 ⟨h.1,n⟩)⟩

theorem erase_join (I : M.obj) (hi : M.mem i F) (b t u : M.obj) :
    splice M I F (splice M I (erase M I i) b t) u =
    splice M I (erase M F i) b (splice M (diff M I (erase M F i)) (single M i) t u) := by
  apply rows_eq (spliced _ _ _ _ _) (spliced _ _ _ _ _)
  intro z hz
  rw [splice_at hz,splice_at hz]
  by_cases q : z=i
  · subst z
    have n : ¬ M.mem i (erase M F i) := fun h => ((erase_spec _ _ _ _).mp h).2 rfl
    have e : ¬ M.mem i (erase M I i) := fun h => ((erase_spec _ _ _ _).mp h).2 rfl
    rw [ite_eq_left hi,splice_at hz,ite_eq_right e,ite_eq_right n,
      splice_at ((diff_spec _ _ _ _).mpr ⟨hz,n⟩),ite_eq_left (single_mem.mpr rfl)]
  by_cases e : M.mem z F
  · rw [ite_eq_left e,splice_at hz,ite_eq_left ((erase_spec _ _ _ _).mpr ⟨hz,q⟩),
      ite_eq_left ((erase_spec _ _ _ _).mpr ⟨e,q⟩)]
  · have n : ¬ M.mem z (erase M F i) := fun h => e ((erase_spec _ _ _ _).mp h).1
    rw [ite_eq_right e,ite_eq_right n,splice_at ((diff_spec _ _ _ _).mpr ⟨hz,n⟩),
      ite_eq_right (fun hb => q (single_mem.mp hb))]

theorem decrease (sec : Sections M) (c : CountableIn M I) (f : Head M I F)
    (hi : M.mem i F) (b t : M.obj) (x : Real M)
    (p : Positive M (single M i) (fun v => May M I F a Y (splice M I (erase M I i) b v) x)) :
    May M I (erase M F i) a Y (splice M I (erase M I i) b t) x := by
  obtain ⟨u,v⟩ := erase_partition f hi
  have d := swap_part u v
  have sub : M.sub (single M i) (diff M I (erase M F i)) :=
    fun z h => ((v _).mp h).1
  intro n
  apply (pos_iff.mp p)
  have l : Typical M (diff M I (erase M F i)) (fun y => ¬ Cone M x
      (Output M I a Y (splice M I (erase M F i) (splice M I (erase M I i) b t) y))) :=
    n.subset (fun _ _ h => byContradiction h)
  have m := (section_iff sec (tail_count c _) sub d (P:=fun y => ¬ Cone M x
    (Output M I a Y (splice M I (erase M F i) (splice M I (erase M I i) b t) y)))
    (by unfold Output erase single; rn223)).mp l
  apply m.imp
  intro s _ k h
  apply pos_iff.mp h
  apply k.imp
  intro z _ e
  have eq : splice M I (erase M F i) (splice M I (erase M I i) b t)
      (splice M (diff M I (erase M F i)) (single M i) s z) =
      splice M I F (splice M I (erase M I i) b s) z := by
    rw [erase_join I hi b s z]
    apply rows_eq (spliced _ _ _ _ _) (spliced _ _ _ _ _)
    intro j hj
    rw [splice_at hj,splice_at hj]
    split
    next l =>
      rw [splice_at hj,ite_eq_left ((erase_spec _ _ _ _).mpr
        ⟨hj,((erase_spec _ _ _ _).mp l).2⟩)]
    next => rfl
  rwa [eq] at e

def Remove (M : Model.{u}) (I F i a Y W r : M.obj) :=
  ∀ x : Real M, Cone M x (Output M I a W r) →
    May M I F a Y r x → May M I (erase M F i) a Y r x

theorem remove_one (ad : AD M) (sec : Sections M) (c : CountableIn M I)
    (w : OneOutput M I W) (s : Reads M I G a W)
    (f : Head M I F) (hi : M.mem i F) (n : ¬ M.mem i G) (Y : M.obj) :
    Typical M I (Remove M I F i a Y W) := by
  have part := omitted (f.1 _ hi) (show Complement M I (single M i) (erase M I i) from diff_spec _ _ _)
  have sub : M.sub (erase M I i) I := fun _ h => ((erase_spec _ _ _ _).mp h).1
  have inc : M.sub G (erase M I i) := fun z h =>
    (erase_spec _ _ _ _).mpr ⟨s.1.1 _ h,fun e => n (e ▸ h)⟩
  apply (section_iff sec c sub part (P:=Remove M I F i a Y W)
    (by unfold Remove Output erase single; rn223)).mpr
  apply (fixed_on sec c w s inc sub part).imp
  rintro b _ ⟨d,hd,k⟩
  let Q := fun x t => May M I F a Y (splice M I (erase M I i) b t) x
  have ev : Typical M (single M i) (fun t => ∀ x, Cone M x d →
      Q x t → Positive M (single M i) (Q x)) := by
    apply cone_all ad (finite_countable (single_fin _ _)) hd
      (fun x t => Q x t → Positive M (single M i) (Q x))
    · intro g
      unfold Q Positive erase single
      rn223
    intro x _
    by_cases e : Positive M (single M i) (Q x)
    · exact typical_all fun _ _ _ => e
    · exact Null.subset (byContradiction e : Null M (single M i) (Q x))
        (fun _ _ h => byContradiction fun v => h (fun q => (v q).elim))
  apply (typical_pair k ev).imp
  intro t _ h x q p
  rw [h.1] at q
  exact decrease sec c f hi b t x (h.2 x q p)

end IU223FO
