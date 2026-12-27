import Levels16410
/-! Least ordinal witnesses, collection of ranks, and bounds for
sets of constructible objects. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
noncomputable section
namespace IU16410.Construct
open ZFCModel Stage
variable {M : ZFCModel.{0}} {X : Type} {C : M.Ctx X}
  {a b : X → M.obj} {A B x : M.obj}

def Pred (M : ZFCModel.{0}) (P : M.obj → Prop) :=
  ∀ {Y : Type} {D : M.Ctx Y} {f}, DF D f → DP D (fun y => P (f y))
def Binary (M : ZFCModel.{0}) (P : M.obj → M.obj → Prop) :=
  ∀ {Y : Type} {D : M.Ctx Y} {f g}, DF D f → DF D g → DP D (fun y => P (f y) (g y))

def Least (M : ZFCModel.{0}) (P : M.obj → Prop) (i : M.obj) :=
  M.Ordinal i ∧ P i ∧ ∀ j, M.mem j i → ¬P j

theorem least_df {P} (d : Binary M P) (u : DF C a) (v : DF C b) :
    DP C (fun z => Least M (P (a z)) (b z)) := by
  unfold Least
  refine DP.both (ord_df v) (DP.both (d u v) ?_)
  apply DP.every; exact (DP.mem (DF.here _) v.up).imp (d u.up (DF.here _)).neg

theorem least_ord {P} (d : DP (singleC M) P) (u : ∃ i, M.Ordinal i ∧ P i) :
    ∃! i, Least M P i := by
  obtain ⟨i,h,t⟩ := u
  obtain ⟨Z,e⟩ := M.defineSet (M.succ i) P d
  obtain ⟨j,m,v⟩ := M.laws.foundation Z
    (nonempty_set ((e i).mpr ⟨(M.mem_succ _ _).mpr (.inr rfl),t⟩))
  obtain ⟨w,p⟩ := (e j).mp m
  have l : Least M P j := ⟨ord_mem (successor_ord h) w,p,fun k b y =>
    v _ b ((e _).mpr ⟨(successor_ord h).1 _ w _ b,y⟩)⟩
  refine ⟨j,l,fun k z => ?_⟩
  rcases compare_ord z.1 l.1 with r|r|r
  · exact r
  · exact (l.2.2 _ r z.2.1).elim
  exact (z.2.2 _ r l.2.1).elim

theorem union_ord (u : ∀ i, M.mem i A → M.Ordinal i) : M.Ordinal (M.sUnion A) := by
  have o (i) (m : M.mem i (M.sUnion A)) : M.Ordinal i := by
    obtain ⟨j,w,p⟩ := (M.laws.union_spec _ _).mp m
    exact ord_mem (u j w) p
  refine ⟨?_,fun i m => (o i m).1,fun i j h k => compare_ord (o i h) (o j k)⟩
  intro i m x w
  obtain ⟨j,b,p⟩ := (M.laws.union_spec _ _).mp m
  exact (M.laws.union_spec _ _).mpr ⟨_,b,(u _ b).1 _ p _ w⟩

theorem larger (h : M.Ordinal A) (w : M.Ordinal B) :
    ∃ j, M.Ordinal j ∧ M.sub A j ∧ M.sub B j := by
  rcases compare_ord h w with e|a|b
  · subst B; exact ⟨_,h,fun _ m => m,fun _ m => m⟩
  · exact ⟨_,w,w.1 _ a,fun _ m => m⟩
  exact ⟨_,h,fun _ m => m,h.1 _ b⟩

theorem rank_bound {P} (d : Binary M P) (u : ∀ x, M.mem x A → ∃ i, M.Ordinal i ∧ P x i) :
    ∃ j, M.Ordinal j ∧ ∀ x, M.mem x A → ∃ i, M.Ordinal i ∧ M.sub i j ∧ P x i := by
  obtain ⟨Z,e⟩ := replace (A := A) (fun x => Least M (P x)) (least_df d DF.here1 (DF.here _))
    (fun x m => least_ord (d (DF.const _ x) (DF.input M)) (u x m))
  refine ⟨M.sUnion Z,union_ord ?_,?_⟩
  · intro i m; obtain ⟨_,_,l⟩ := (e i).mp m; exact l.1
  intro x m
  obtain ⟨i,l,_⟩ := least_ord (d (DF.const _ x) (DF.input M)) (u x m)
  exact ⟨i,l.1,fun y b => (M.laws.union_spec _ _).mpr ⟨i,(e _).mpr ⟨x,m,l⟩,b⟩,l.2.1⟩

def InL (M : ZFCModel.{0}) (x : M.obj) := ∃ i, M.Ordinal i ∧ M.mem x (L M i)

theorem inL_df (u : DF C a) : DP C (fun z => InL M (a z)) := by
  unfold InL; apply DP.some
  exact (ord_df (DF.here _)).both (DP.mem u.up (L_df (DF.here _)))

theorem inL_down (h : InL M A) (w : M.mem x A) : InL M x := by
  obtain ⟨i,m,v⟩ := h; exact ⟨i,m,L_trans m _ v _ w⟩

theorem inL_bound (h : ∀ x, M.mem x A → InL M x) :
    ∃ i, M.Ordinal i ∧ M.sub A (L M i) := by
  obtain ⟨j,w,u⟩ := rank_bound (P := fun x i => M.mem x (L M i))
    (fun a b => DP.mem a (L_df b)) h
  refine ⟨j,w,fun x hx => ?_⟩
  obtain ⟨i,l,b,p⟩ := u x hx
  exact L_subset l w b x p

theorem inL_level (h : M.Ordinal A) : InL M (L M A) :=
  ⟨M.succ A,successor_ord h,L_mem (successor_ord h) ((M.mem_succ _ _).mpr (.inr rfl))⟩

theorem inL_empty (M : ZFCModel.{0}) : InL M M.empty := by
  have o : M.Ordinal M.empty := ord_mem M.omega_ord M.laws.infinity.1.1
  have e : L M M.empty=M.empty := by
    refine M.laws.ext _ _ fun x => ⟨fun h => ?_,fun m => (M.laws.empty_spec _ m).elim⟩
    obtain ⟨_,m,_⟩ := (mem_L o x).mp h
    exact (M.laws.empty_spec _ m).elim
  exact e ▸ inL_level o
end IU16410.Construct
