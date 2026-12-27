import DefRecursion16410
/-! The hierarchy inside the given set-sized model, with membership,
transitivity, successor, and size theorems for arbitrary internal ordinals. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
noncomputable section
namespace IU16410.Construct
open ZFCModel Stage
variable {M : ZFCModel.{0}} {X : Type} {C : M.Ctx X}
  {a : X → M.obj} {A B k x : M.obj}

theorem trans_df (u : DF C a) : DP C (fun z => M.isTrans (a z)) :=
  DP.every ((DP.mem (DF.here _) u.up).imp (DP.sub (DF.here _) u.up))

theorem ord_df (u : DF C a) : DP C (fun z => M.Ordinal (a z)) := by
  have m := u.up.up
  unfold Sets.Ordinal
  refine DP.both (trans_df u) (DP.both (DP.every
    ((DP.mem (DF.here _) u.up).imp (trans_df (DF.here _)))) ?_)
  stage16410

open Classical in
def L (M : ZFCModel.{0}) (A : M.obj) :=
  if h : M.Ordinal A then (exists_level h).exists.choose else M.empty

theorem level_ok (h : M.Ordinal A) : Level M A (L M A) := by
  rw [L,dite_eq_left h]; exact (exists_level h).exists.choose_spec

theorem L_df (u : DF C a) : DF C (fun z => L M (a z)) := by
  apply DF.graph
  have d := ((ord_df u.up).both (level_df u.up (DF.here _))).either
    ((ord_df u.up).neg.both (DP.eq (DF.here _) (DF.const _ M.empty)))
  apply d.congr
  intro z
  by_cases h : M.Ordinal (a z.1)
  · exact ⟨fun t => level_unique h.1 (t.resolve_right fun n => n.1 h).2 (level_ok h),
      fun e => .inl ⟨h,e.symm ▸ level_ok h⟩⟩
  simp [L,h]

theorem mem_L (h : M.Ordinal A) (x : M.obj) :
    M.mem x (L M A) ↔ ∃ i, M.mem i A ∧ M.mem x (nextLevel M (L M i)) := by
  obtain ⟨f,p,q⟩ := level_ok h
  apply (q x).trans
  refine exists_congr fun i => and_congr_right fun hi => ?_
  obtain ⟨g,u,v⟩ := level_ok (ord_mem h hi)
  have e := body_unique (p.2 _ hi) v (fun j hj =>
    agree h.1 (h.2.1 i hi) p u j (h.1 i hi j hj) hj)
  rw [e]

theorem L_subset (h : M.Ordinal A) (w : M.Ordinal B) (u : M.sub A B) :
    M.sub (L M A) (L M B) := by
  intro x hx
  obtain ⟨i,a,t⟩ := (mem_L h _).mp hx
  exact (mem_L w _).mpr ⟨i,u _ a,t⟩

theorem L_trans (h : M.Ordinal A) : M.isTrans (L M A) := by
  intro x hx
  obtain ⟨i,a,t⟩ := (mem_L h _).mp hx
  exact fun y hy => L_subset (ord_mem h a) h (h.1 i a) y (nextLevel_sub t _ hy)

theorem L_mem (h : M.Ordinal A) (w : M.mem B A) : M.mem (L M B) (L M A) :=
  (mem_L h _).mpr ⟨B,w,self_mem M _⟩

theorem successor_ord (h : M.Ordinal A) : M.Ordinal (M.succ A) := by
  refine ⟨?_,?_,?_⟩
  · intro i hi j hj
    apply (M.mem_succ _ _).mpr; left
    rcases (M.mem_succ _ _).mp hi with m|rfl
    · exact h.1 _ m _ hj
    exact hj
  · intro i hi
    rcases (M.mem_succ _ _).mp hi with m|rfl
    · exact h.2.1 _ m
    exact h.1
  intro i j hi hj
  rcases (M.mem_succ _ _).mp hi with m|rfl <;> rcases (M.mem_succ _ _).mp hj with n|rfl
  · exact h.2.2 _ _ m n
  · exact .inr (.inl m)
  · exact .inr (.inr n)
  exact .inl rfl

theorem L_succ (h : M.Ordinal A) : L M (M.succ A)=nextLevel M (L M A) := by
  apply M.laws.ext
  intro x
  rw [mem_L (successor_ord h)]
  constructor
  · rintro ⟨i,w,p⟩
    rcases (M.mem_succ _ _).mp w with m|rfl
    · exact sub_next (L_trans h) _ ((mem_L h _).mpr ⟨i,m,p⟩)
    exact p
  exact fun w => ⟨A,(M.mem_succ _ _).mpr (.inr rfl),w⟩

theorem L_bound (h : M.Ordinal A) (w : M.InfiniteCard k) (u : M.AtMost A k) :
    M.AtMost (L M A) k := by
  have step (i) (a : M.Ordinal i) (b : M.AtMost i k)
      (ih : ∀ j, M.mem j i → M.AtMost (L M j) k) : M.AtMost (L M i) k := by
    obtain ⟨r,d⟩ := M.defineRel i (L M i) (fun j y => M.mem y (nextLevel M (L M j)))
      (DP.mem (DF.here _) (nextLevel_df (L_df DF.here1)))
    apply cover_bound (r := r) w b
    · intro y hy
      obtain ⟨j,hj,t⟩ := (mem_L a y).mp hy
      exact ⟨_,hj,(d.2 _ _ hj hy).mpr t⟩
    intro j hj B e
    exact ZFCModel.trans (sub_bound (fun y hy =>
      (d.2 _ _ hj ((e y).mp hy).1).mp ((e y).mp hy).2)) (nextLevel_bound w (ih j hj))
  exact step A h u (induct (fun i => M.AtMost (L M i) k)
    (DP.bound (L_df (DF.input M)) (DF.const _ _)) h.1 (fun i hi =>
      step i (ord_mem h hi) (ZFCModel.trans (sub_bound (h.1 i hi)) u)))

theorem L_comprehension (h : M.Ordinal A) (p : Formula) (v : Nat → M.obj)
    (u : ∀ i, M.mem (v i) (L M A)) :
    ∃ R, M.mem R (L M (M.succ A)) ∧ ∀ x,
      (M.mem x R ↔ M.mem x (L M A) ∧ relHolds M (L M A) (push x v) p) := by
  rw [L_succ h]; exact relative_comprehension p v u
end IU16410.Construct
