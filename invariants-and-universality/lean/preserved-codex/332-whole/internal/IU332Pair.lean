import IU332Layer
open IU16410 IU823FO IU311Internal
noncomputable section
namespace IU332AD
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000

abbrev two (M : Model.{u}) := (S (1 : N M)).v
theorem zi (M : Model.{u}) : M.mem M.empty (two M) := (ltS (a:=0) (b:=(1 : N M))).mpr (.inr (iz M))
theorem oi (M : Model.{u}) : M.mem (one M) (two M) := next (1 : N M)
theorem onz (M : Model.{u}) : one M ≠ M.empty :=
  fun e => M.empty_spec _ ((congrArg (M.mem M.empty) e).mp (iz M))
theorem idx {x : M.obj} (h : M.mem x (two M)) : x = M.empty ∨ x = one M :=
  ((mem_succ 1 _).mp h).imp_left (one_index M)

def duo (M : Model.{u}) (s t : M.obj) :=
  tab M (two M) fun i => if i = M.empty then s else t
theorem duo_read (s t : M.obj) : On M (two M) (duo M s t) ∧
    read M (duo M s t) M.empty = s ∧ read M (duo M s t) (one M) = t := by
  have p := tab_spec (M:=M) (two M) (f:=fun i => if i = M.empty then s else t) (by adfo)
  exact ⟨p.1,(p.2 _ (zi M)).trans (ite_eq_left rfl),(p.2 _ (oi M)).trans (ite_eq_right (onz M))⟩

variable {s t u v x y : M.obj}
theorem duoVec (hs : Xh M s) (ht : Xh M t) : Vector M (two M) (duo M s t) := by
  obtain ⟨p,q,r⟩ := duo_read s t
  refine ⟨p,fun i hi => ?_⟩
  rcases idx hi with rfl|rfl
  · exact q.symm ▸ hs
  · exact r.symm ▸ ht

theorem duoInj (ne : s ≠ t) : Injects M (two M) (duo M s t) := by
  obtain ⟨_,q,r⟩ := duo_read s t
  intro i j hi hj e
  rcases idx hi with rfl|rfl <;> rcases idx hj with rfl|rfl
  · rfl
  · exact (ne (q.symm.trans (e.trans r))).elim
  · exact (ne (q.symm.trans (e.symm.trans r))).elim
  · rfl

theorem actInput {e l n g : M.obj} (c : Copy M e l) (p : Vector M n g)
    (d : Injects M n g) : Input M n (act M e n g) := by
  obtain ⟨o,b⟩ := act_spec e n g
  refine ⟨o,?_,fun i hi => by rw [b _ hi]; exact c.2.2.1 _ (p.2 _ hi)⟩
  intro i j hi hj eq
  rw [b _ hi,b _ hj] at eq
  exact d _ _ hi hj (c.2.1 _ _ ((mem_setsH _ _).mpr (p.2 _ hi))
    ((mem_setsH _ _).mpr (p.2 _ hj)) eq)

theorem oneSide {d c : M.obj} (p : Meet M (two M) (duo M s t) d c) :
    (M.mem M.empty c ↔ M.sub d s) ∧ (M.mem (one M) c ↔ M.sub d t) := by
  obtain ⟨_,q,r⟩ := duo_read s t
  rw [p,p,q,r]
  exact ⟨⟨And.right,fun h => ⟨zi _,h⟩⟩,⟨And.right,fun h => ⟨oi _,h⟩⟩⟩

theorem nsub (h : ¬M.sub s t) : ∃ r, M.mem r s ∧ ¬M.mem r t :=
  byContradiction fun n => h fun r m => byContradiction fun k => n ⟨r,m,k⟩

theorem sendShape (hu : Xh M u) (hv : Xh M v) (a : M.sub u v → M.sub s t)
    (b : M.sub v u → M.sub t s) {c : M.obj} :
    Shape M (two M) (duo M s t) c → Shape M (two M) (duo M u v) c := by
  rintro (rfl|⟨d,_,_,p⟩)
  · exact .inl rfl
  obtain ⟨r,l⟩ := oneSide p
  have transfer (F) (ok : Win M F) (h : M.mem M.empty c ↔ M.sub F u)
      (k : M.mem (one M) c ↔ M.sub F v) : Shape M (two M) (duo M u v) c := by
    refine .inr ⟨F,ok.1,ok.2,fun i => ?_⟩
    have go (hi : M.mem i (two M)) :
        M.mem i c ↔ M.sub F (read M (duo M u v) i) := by
      rcases idx hi with rfl|rfl
      · rw [(duo_read _ _).2.1]; exact h
      · rw [(duo_read _ _).2.2]; exact k
    exact ⟨fun m => ⟨((p i).mp m).1,(go ((p i).mp m).1).mp m⟩,
      fun z => (go z.1).mpr z.2⟩
  by_cases h : M.mem M.empty c <;> by_cases k : M.mem (one M) c
  · apply transfer _ ⟨small_empty _,fun i hi => (M.empty_spec i hi).elim⟩
    · exact iff_of_true h (fun i hi => (M.empty_spec i hi).elim)
    · exact iff_of_true k (fun i hi => (M.empty_spec i hi).elim)
  · obtain ⟨w,m,n⟩ := nsub (show ¬ M.sub u v from fun z =>
      k (l.mpr fun _ j => a z _ (r.mp h _ j)))
    exact transfer _ (sole (hu.sub _ m))
      (iff_of_true h fun _ e => ((singleton_iff _ _).mp e).symm ▸ m)
      (iff_of_false k fun sub => n (sub _ ((singleton_iff _ _).mpr rfl)))
  · obtain ⟨w,m,n⟩ := nsub (show ¬ M.sub v u from fun z =>
      h (r.mpr fun _ j => b z _ (l.mp k _ j)))
    exact transfer _ (sole (hv.sub _ m))
      (iff_of_false h fun sub => n (sub _ ((singleton_iff _ _).mpr rfl)))
      (iff_of_true k fun _ e => ((singleton_iff _ _).mp e).symm ▸ m)
  · left
    apply M.ext
    intro i
    refine ⟨fun hi => ?_,fun e => (M.empty_spec _ e).elim⟩
    rcases idx ((p _).mp hi).1 with rfl|rfl
    · exact (h hi).elim
    · exact (k hi).elim

theorem pair_shape (hs : Xh M s) (ht : Xh M t) (hu : Xh M u) (hv : Xh M v)
    (a : M.sub s t ↔ M.sub u v) (b : M.sub t s ↔ M.sub v u) :
    EqualShape M (two M) (duo M s t) (duo M u v) :=
  fun _ => ⟨sendShape hu hv a.mpr b.mpr,sendShape hs ht a.mp b.mp⟩

end IU332AD
