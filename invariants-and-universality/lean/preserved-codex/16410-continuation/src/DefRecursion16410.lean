import DefTruth16410
/-! Internal replacement and transfinite induction for definable predicates.
No external well-foundedness of the model is used. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
noncomputable section
namespace IU16410.Construct
open ZFCModel Stage
variable {M : ZFCModel.{0}} {X : Type} {C : M.Ctx X}
  {a b c : X → M.obj} {A B Y : M.obj}

theorem replace (R : M.obj → M.obj → Prop)
    (h : DP (bindC (bindC (singleC M))) (fun x => R x.1.2 x.2))
    (u : ∀ x, M.mem x A → ∃! y, R x y) :
    ∃ B, ∀ y, M.mem y B ↔ ∃ x, M.mem x A ∧ R x y := by
  classical
  obtain ⟨l,d⟩ := h
  obtain ⟨p,e⟩ := d (fun c => l.idxOf c + 2) (push 0 (fun _ => 1))
  let v := fun i : Nat => l[i]?.getD M.empty
  have equiv (x y) : p.holds M.mem (push y (push x v)) ↔ R x y := by
    refine e ((x,x),y) _ ⟨fun c hc => ?_,?_⟩
    · change l[l.idxOf c]?.getD _ = c
      have t := List.idxOf_lt_length_of_mem hc
      rw [List.getElem?_eq_getElem t,List.getElem_idxOf t]; rfl
    rintro (_|_|_) <;> rfl
  obtain ⟨B,q⟩ := M.laws.replacement p v A (by
    intro x hx
    obtain ⟨y,w,m⟩ := u x hx
    exact ⟨y,(equiv _ _).mpr w,fun z a => m z ((equiv _ _).mp a)⟩)
  exact ⟨B,fun y => (q y).trans (exists_congr fun x => and_congr_right fun _ => equiv x y)⟩

theorem induct (P : M.obj → Prop) (h : DP (singleC M) P) (a : M.isTrans A)
    (s : ∀ i, M.mem i A → (∀ j, M.mem j i → P j) → P i) : ∀ i, M.mem i A → P i := by
  intro i hi
  by_contra bad
  obtain ⟨B,w⟩ := M.defineSet A (fun j => ¬ P j) h.neg
  obtain ⟨j,m,p⟩ := M.laws.foundation B (nonempty_set ((w i).mpr ⟨hi,bad⟩))
  obtain ⟨l,v⟩ := (w j).mp m
  apply v; apply s _ l
  intro k hk
  by_contra n
  exact p k hk ((w k).mpr ⟨a _ l _ hk,n⟩)

def Body (M : ZFCModel.{0}) (i f y : M.obj) :=
  ∀ x, M.mem x y ↔ ∃ j, M.mem j i ∧ M.mem x (nextLevel M (M.ev f j))

theorem body_df (i : DF C a) (f : DF C b) (y : DF C c) :
    DP C (fun z => Body M (a z) (b z) (c z)) :=
  DP.every ((DP.mem (DF.here _) y.up).iff (DP.some ((DP.mem (DF.here _) i.up.up).both
    (DP.mem DF.here1 (nextLevel_df (f.up.up.ev (DF.here _)))))))

def Run (M : ZFCModel.{0}) (i f : M.obj) :=
  (∃ B, M.Map f i B) ∧ ∀ j, M.mem j i → Body M j f (M.ev f j)

def Level (M : ZFCModel.{0}) (i y : M.obj) := ∃ f, Run M i f ∧ Body M i f y

theorem run_df (i : DF C a) (f : DF C b) :
    DP C (fun z => Run M (a z) (b z)) := by
  unfold Run; apply DP.both
  · apply DP.some; exact DP.graph f.up i.up (DF.here _)
  apply DP.every; apply DP.imp (DP.mem (DF.here _) i.up)
  exact body_df (DF.here _) f.up (f.up.ev (DF.here _))

theorem level_df (i : DF C a) (y : DF C b) :
    DP C (fun z => Level M (a z) (b z)) :=
  DP.some ((run_df i.up (DF.here _)).both (body_df i.up (DF.here _) y.up))

theorem body_unique {f g} (h : Body M A f B) (u : Body M A g Y)
    (v : ∀ j, M.mem j A → M.ev f j=M.ev g j) : B=Y := by
  refine M.laws.ext _ _ fun x => (h x).trans (Iff.trans ?_ (u x).symm)
  exact exists_congr fun j => and_congr_right fun hj => by rw [v _ hj]

theorem agree {f g} (a : M.isTrans A) (b : M.isTrans B)
    (h : Run M A f) (u : Run M B g) :
    ∀ i, M.mem i A → M.mem i B → M.ev f i=M.ev g i := by
  refine induct (fun i => M.mem i B → M.ev f i=M.ev g i) (by stage16410) a ?_
  intro i hi ih w
  exact body_unique (h.2 i hi) (u.2 i w) (fun j p => ih j p (b _ w _ p))

theorem level_unique (a : M.isTrans A) (h : Level M A B) (u : Level M A Y) : B=Y := by
  obtain ⟨f,r,s⟩ := h
  obtain ⟨g,p,q⟩ := u
  exact body_unique s q (fun j w => agree a a r p j w w)

theorem build (a : M.Ordinal A) (w : ∀ i, M.mem i A → ∃ y, Level M i y) :
    ∃ y, Level M A y := by
  have d : DP (bindC (bindC (singleC M))) (fun z => Level M z.1.2 z.2) :=
    level_df DF.here1 (DF.here _)
  obtain ⟨B,b⟩ := replace (A := A) (Level M) d (by
    intro i hi
    obtain ⟨y,m⟩ := w i hi
    exact ⟨y,m,fun _ t => level_unique (a.2.1 i hi) t m⟩)
  obtain ⟨r,l⟩ := M.defineRel A B (Level M) d
  obtain ⟨f,m,u⟩ := select l (by
    intro i hi
    obtain ⟨y,p⟩ := w i hi
    exact ⟨y,(b y).mpr ⟨i,hi,p⟩,p⟩)
  have valf (i) (hi : M.mem i A) : Level M i (M.ev f i) := by
    rw [ev_map m hi]; exact u _ hi
  have run : Run M A f := by
    refine ⟨⟨B,m⟩,fun i hi x => ?_⟩
    obtain ⟨g,p,q⟩ := valf i hi
    apply (q x).trans
    refine exists_congr fun j => and_congr_right fun hj => ?_
    obtain ⟨k,s,t⟩ := valf j (a.1 _ hi _ hj)
    have eq := body_unique (p.2 j hj) t
      (fun z hz => agree (a.2.1 _ hi) (a.2.1 _ (a.1 _ hi _ hj)) p s z
        (a.2.1 _ hi _ hj _ hz) hz)
    rw [eq]
  obtain ⟨D,e⟩ := replace (A := A) (fun i y => y=nextLevel M (M.ev f i))
    (DP.eq (DF.here _) (nextLevel_df ((DF.const _ _).ev DF.here1)))
    (fun i _ => ⟨_,rfl,fun _ z => z⟩)
  refine ⟨M.sUnion D,f,run,fun x => (M.laws.union_spec _ _).trans ?_⟩
  constructor
  · rintro ⟨y,hy,h⟩
    obtain ⟨j,hj,rfl⟩ := (e _).mp hy
    exact ⟨j,hj,h⟩
  rintro ⟨j,hj,v⟩
  exact ⟨_,(e _).mpr ⟨j,hj,rfl⟩,v⟩

theorem exists_level (a : M.Ordinal A) : ∃! y, Level M A y := by
  obtain ⟨y,p⟩ := build a (induct (fun i => ∃ y, Level M i y)
    (DP.some (level_df DF.input1 (DF.here _))) a.1
    (fun i hi => build (ord_mem a hi)))
  exact ⟨y,p,fun _ q => level_unique a.1 q p⟩
end IU16410.Construct
