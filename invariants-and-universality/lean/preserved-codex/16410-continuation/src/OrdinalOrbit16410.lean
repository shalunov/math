import OrdinalHull16410
/-! Ordinal closure points for definable class operations. An orbit is
constructed by replacement on omega, without a prior rank cutoff. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
noncomputable section
namespace IU16410.Construct
open ZFCModel Stage
variable {M : ZFCModel.{0}} {X : Type} {C : M.Ctx X}
  {a b c : X → M.obj} {F : M.obj → M.obj → Prop} {A n f y : M.obj}

theorem override (M : ZFCModel.{0}) (f i y : M.obj) :
    ∃ g, M.ev g i=y ∧ ∀ j, j≠i → M.ev g j=M.ev f j := by
  obtain ⟨B,b⟩ := M.defineSet f (fun p => ¬∃ z, p=M.ordered i z) (by stage16410)
  let g := join M B (M.singleton (M.ordered i y))
  have e (j z) : M.atPair g j z ↔ (M.atPair f j z ∧ j≠i) ∨ (j=i ∧ z=y) := by
    unfold Sets.atPair g
    rw [join_iff,b,M.singleton_iff_mem]
    have r : (∃ t, M.ordered j z=M.ordered i t) ↔ j=i :=
      ⟨fun ⟨_,u⟩ => (ordered_inj (M := M) u).1,fun h => ⟨z,by rw [h]⟩⟩
    rw [r]
    exact or_congr Iff.rfl ⟨ordered_inj,fun ⟨p,q⟩ => by rw [p,q]⟩
  have u : M.uniqueAt g i y := ⟨(e _ _).mpr (.inr ⟨rfl,rfl⟩),fun z h =>
    ((e _ _).mp h).elim (fun k => (k.2 rfl).elim) And.right⟩
  refine ⟨g,?_,fun j h => ?_⟩
  · have q : ∃ z, M.uniqueAt g i z := ⟨_,u⟩
    rw [ZFCModel.ev,dite_eq_left q]; exact u.2 _ q.choose_spec.1
  have same : ∀ z, M.atPair g j z ↔ M.atPair f j z := fun z => by simp [e,h]
  have t : M.uniqueAt g j = M.uniqueAt f j := by
    funext z; unfold uniqueAt; simp only [same]
  unfold ZFCModel.ev; rw [t]

def Trace (M : ZFCModel.{0}) (a : M.obj) (F : M.obj → M.obj → Prop) (n f : M.obj) :=
  M.ev f M.empty=a ∧ ∀ i, M.mem i n → F (M.ev f i) (M.ev f (M.succ i))

def Reach (M : ZFCModel.{0}) (a : M.obj) (F : M.obj → M.obj → Prop) (n y : M.obj) :=
  ∃ f, Trace M a F n f ∧ M.ev f n=y

theorem reach_df (A : M.obj) (d : Binary M F) (u : DF C a) (v : DF C b) :
    DP C (fun z => Reach M A F (a z) (b z)) := by
  unfold Reach Trace; apply DP.some; apply DP.both
  · apply DP.both
    · stage16410
    apply DP.every;apply DP.imp (DP.mem (DF.here _) u.up.up)
    exact d (DF.here1.ev (DF.here _)) (DF.here1.ev (DF.here _).succ)
  exact DP.eq ((DF.here _).ev u.up) v.up

theorem reach_step (hn : M.mem n M.omega) :
    Reach M A F (M.succ n) y ↔ ∃ z, Reach M A F n z ∧ F z y := by
  constructor
  · rintro ⟨f,⟨h,p⟩,rfl⟩
    exact ⟨_,⟨f,⟨h,fun i m => p _ ((M.mem_succ _ _).mpr (.inl m))⟩,rfl⟩,
      p _ ((M.mem_succ _ _).mpr (.inr rfl))⟩
  rintro ⟨_,⟨f,⟨e,p⟩,rfl⟩,q⟩
  obtain ⟨g,h,t⟩ := override M f (M.succ n) y
  refine ⟨g,⟨(t M.empty (Ne.symm (M.succ_ne _))).trans e,?_⟩,h⟩
  intro i hi
  rw [t i (by intro l; exact not_self M _ (by rw [l] at hi; exact hi : M.mem (M.succ n) (M.succ n)))]
  rcases (M.mem_succ _ _).mp hi with u|rfl
  · rw [t _ (by intro l; have a := M.succ_inj (M.omega_ord.1 _ hn _ u) hn l; rw [a] at u;exact not_self M _ u)]
    exact p _ u
  rw [h];exact q

theorem all_reach (d : Binary M F) (o : M.Ordinal A)
    (s : ∀ i, M.Ordinal i → ∃! j, F i j) (r : ∀ i j, M.Ordinal i → F i j → M.Ordinal j) :
    ∀ n, M.mem n M.omega → ∃ y, Reach M A F n y ∧ M.Ordinal y ∧ ∀ z, Reach M A F n z → z=y := by
  refine induct (fun n => ∃ y, Reach M A F n y ∧ M.Ordinal y ∧ ∀ z, Reach M A F n z → z=y)
    ?_ M.omega_ord.1 ?_
  · apply DP.some;apply DP.both (reach_df _ d DF.input1 (DF.here _))
    apply DP.both (ord_df (DF.here _)); apply DP.every
    exact (reach_df _ d DF.input2 (DF.here _)).imp (DP.eq (DF.here _) DF.here1)
  intro n hn ih
  rcases M.pred n hn with e|⟨i,m,e⟩
  · subst n
    obtain ⟨g,h,_⟩ := override M M.empty M.empty A
    refine ⟨A,⟨g,⟨h,fun j b => (M.laws.empty_spec _ b).elim⟩,h⟩,o,?_⟩
    rintro _ ⟨_,u,rfl⟩;exact u.1
  subst n
  obtain ⟨x,h,p,q⟩ := ih i ((M.mem_succ _ _).mpr (.inr rfl))
  obtain ⟨y,l,t⟩ := s x p
  refine ⟨y,(reach_step m).mpr ⟨x,h,l⟩,r x y p l,?_⟩
  intro z hz
  obtain ⟨w,u,v⟩ := (reach_step m).mp hz
  exact t z (q w u ▸ v)

theorem orbit (d : Binary M F) (o : M.Ordinal A)
    (s : ∀ i, M.Ordinal i → ∃! j, F i j)
    (r : ∀ i j, M.Ordinal i → F i j → M.Ordinal j) :
    ∃ R, M.mem A R ∧ (∀ i, M.mem i R → M.Ordinal i) ∧
      ∀ i, M.mem i R → ∃ j, M.mem j R ∧ F i j := by
  have u := all_reach d o s r
  obtain ⟨R,v⟩ := replace (A := M.omega) (Reach M A F) (reach_df _ d DF.here1 (DF.here _))
    (by intro n hn;obtain ⟨y,h,_,l⟩ := u _ hn; exact ⟨y,h,l⟩)
  have ord (i) (h : M.mem i R) : M.Ordinal i := by
    obtain ⟨n,m,w⟩ := (v _).mp h
    obtain ⟨y,_,p,e⟩ := u n m
    rw [e i w];exact p
  refine ⟨R,?_,ord,?_⟩
  · obtain ⟨g,h,_⟩ := override M M.empty M.empty A
    exact (v _).mpr ⟨_,M.laws.infinity.1.1,g,⟨h,fun j b => (M.laws.empty_spec _ b).elim⟩,h⟩
  intro i hi
  obtain ⟨n,m,w⟩ := (v _).mp hi
  obtain ⟨j,h,_⟩ := s _ (ord i hi)
  exact ⟨j,(v _).mpr ⟨_,M.laws.infinity.1.2 n m,(reach_step m).mpr ⟨_,w,h⟩⟩,h⟩
end IU16410.Construct
