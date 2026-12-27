import Reflection16410

/-! A set-coded Skolem domain for an arbitrary internal set structure.
Use the parameter-free cylinder algebra with the model's own countable
bound. Parameters are supplied by internally coded assignments. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5200000
noncomputable section
namespace IU16410.Construct.Condense
open ZFCModel Stage
variable {M : ZFCModel.{0}} {H D R F G A B S T x y t : M.obj}

def codes (M : ZFCModel.{0}) (A : M.obj) := alg M M.empty (seq M A)

theorem codes_countable (M : ZFCModel.{0}) (A : M.obj) :
    M.AtMost (codes M A) M.omega :=
  alg_bound ⟨M.omega_card,.inl rfl⟩ (finite_low M.finite_empty ⟨M.omega_card,.inl rfl⟩)

def Ternary (M : ZFCModel.{0}) (P : M.obj → M.obj → M.obj → Prop) :=
  ∀ {X : Type} {C : M.Ctx X} {a b c}, DF C a → DF C b → DF C c →
    DP C (fun z => P (a z) (b z) (c z))

def eval2 (M : ZFCModel.{0}) (f x y : M.obj) := M.ev f (M.ordered x y)

theorem eval2_bin (M : ZFCModel.{0}) (f) : Bin M (eval2 M f) :=
  fun a b => (DF.const _ _).ev (a.ordered b)

theorem selector {P : M.obj → M.obj → M.obj → Prop} (d : Ternary M P)
    (seed : M.mem x S) :
    ∃ f B, M.Product S S B ∧ M.Map f B S ∧ ∀ i j, M.mem i S → M.mem j S →
      (∃ y, M.mem y S ∧ P i j y) → P i j (eval2 M f i j) := by
  obtain ⟨B,m⟩ := M.cartesian S S
  let Q := fun i y => P (part M true i) (part M false i) y
  obtain ⟨r,s⟩ := M.defineRel B S (fun i y => (∃ z, M.mem z S ∧ Q i z) → Q i y) (by
    apply DP.imp
    · apply DP.some; apply DP.both (DP.mem (DF.here _) (DF.const _ _))
      exact d (part_df true DF.here2) (part_df false DF.here2) (DF.here _)
    exact d (part_df true DF.here1) (part_df false DF.here1) (DF.here _))
  obtain ⟨f,g,w⟩ := select s (by
    intro i _
    by_cases h : ∃ y, M.mem y S ∧ Q i y
    · obtain ⟨y,k,v⟩ := h
      exact ⟨y,k,fun _ => v⟩
    exact ⟨x,seed,fun e => (h e).elim⟩)
  refine ⟨f,B,m,g,?_⟩
  intro i j hi hj
  have u := (m _).mpr ⟨i,j,hi,hj,rfl⟩
  unfold eval2
  rw [ev_map g u]
  simpa only [Q,part_ok,ite_true,Bool.false_eq_true,ite_false] using w _ u

def Cons (M : ZFCModel.{0}) (A s x q : M.obj) :=
  M.mem q (seq M A) ∧ M.ev q M.empty = x ∧ shift M s q

def Counter (M : ZFCModel.{0}) (A s R x : M.obj) :=
  M.mem x A ∧ ∃ q, Cons M A s x q ∧ ¬ M.mem q R

theorem cons_def (M : ZFCModel.{0}) (A) : Ternary M (Cons M A) := by
  intro X C a b c h u w
  unfold Cons shift
  have hs := h.up
  have ws := w.up
  stage16410

theorem counter_def (M : ZFCModel.{0}) (A) : Ternary M (Counter M A) := by
  intro X C a b c h u w
  exact (DP.mem w (DF.const _ A)).both (DP.some
    (((cons_def M A) h.up w.up (DF.here _)).both (DP.mem (DF.here _) u.up).neg))

structure Skolem (M : ZFCModel.{0}) (A H T : M.obj) : Prop where
  inside : M.sub H A
  start : ∃ s, M.mem s T ∧ M.mem s (seq M A)
  extend : ∀ s, M.mem s T → M.mem s (seq M A) → ∀ x, M.mem x H →
    ∃ q, M.mem q T ∧ Cons M A s x q
  witness : ∀ s, M.mem s T → M.mem s (seq M A) → ∀ R, M.mem R (codes M A) →
    (∃ x, Counter M A s R x) → ∃ y, M.mem y H ∧ Counter M A s R y

theorem skolem_exists (ht : M.InfiniteCard t) (sub : M.sub B A) (seed : M.mem x B)
    (size : M.AtMost B t) :
    ∃ H T, Skolem M A H T ∧ M.sub B H ∧ M.AtMost H t ∧ M.AtMost T t := by
  let S := join M A (join M (seq M A) (codes M A))
  have ai : M.sub A S := fun _ h => (join_iff M _ _ _).mpr (.inl h)
  have si : M.sub (seq M A) S :=
    fun _ h => (join_iff M _ _ _).mpr (.inr ((join_iff M _ _ _).mpr (.inl h)))
  have ci : M.sub (codes M A) S :=
    fun _ h => (join_iff M _ _ _).mpr (.inr ((join_iff M _ _ _).mpr (.inr h)))
  obtain ⟨s,hs,_⟩ := simple (sub _ seed)
  obtain ⟨f,_,_,_,cons⟩ := selector (cons_def M A) (si _ hs)
  obtain ⟨g,_,_,_,counter⟩ := selector (counter_def M A) (si _ hs)
  let I := join M B (join M (M.singleton s) (codes M A))
  have isub : M.sub I S := by
    intro z hz
    rcases (join_iff M _ _ _).mp hz with a|a
    · exact ai _ (sub _ a)
    rcases (join_iff M _ _ _).mp a with u|u
    · rw [(M.singleton_iff_mem _ _).mp u]; exact si _ hs
    exact ci _ u
  have bound : M.AtMost I t := join_bound ht size (join_bound ht (finite_low (M.finite_single _) ht)
    (ZFCModel.trans (codes_countable M A) (sub_bound (inf_sub ht))))
  obtain ⟨T,ts,inc,cl,small⟩ := small_closure (eval2_bin M f) (eval2_bin M g) isub ht bound
  obtain ⟨H,h⟩ := M.defineSet T (fun y => M.mem y A) (by stage16410)
  have st : M.mem s T := inc _ ((join_iff M _ _ _).mpr (.inr
    ((join_iff M _ _ _).mpr (.inl ((M.singleton_iff_mem _ _).mpr rfl)))))
  refine ⟨H,T,⟨fun _ v => ((h _).mp v).2,⟨s,st,hs⟩,?_,?_⟩,?_,
    ZFCModel.trans (sub_bound (fun _ v => ((h _).mp v).1)) small,small⟩
  · intro u ut us y yh
    obtain ⟨yt,ya⟩ := (h y).mp yh
    obtain ⟨q,w,v⟩ := extend_seq us ya
    have step := cons u y (ts _ ut) (ts _ yt) ⟨q,si _ w,w,v⟩
    refine ⟨_,cl _ ?_,step⟩
    exact (join_iff M _ _ _).mpr (.inr ((join_iff M _ _ _).mpr (.inl
      ((image_iff (eval2_bin M f) _).mpr ⟨si _ step.1,u,y,ut,yt,rfl⟩))))
  · intro u ut _ p hp ex
    obtain ⟨y,w⟩ := ex
    have pt := inc p ((join_iff M _ _ _).mpr (.inr ((join_iff M _ _ _).mpr (.inr hp))))
    have hit := counter u p (ts _ ut) (ci _ hp) ⟨y,ai _ w.1,w⟩
    refine ⟨_,(h _).mpr ⟨cl _ ?_,hit.1⟩,hit⟩
    exact (join_iff M _ _ _).mpr (.inr ((join_iff M _ _ _).mpr (.inr
      ((image_iff (eval2_bin M g) _).mpr ⟨ai _ hit.1,u,p,ut,pt,rfl⟩))))
  exact fun _ m => (h _).mpr ⟨inc _ ((join_iff M _ _ _).mpr (.inl m)),sub _ m⟩

end IU16410.Construct.Condense
