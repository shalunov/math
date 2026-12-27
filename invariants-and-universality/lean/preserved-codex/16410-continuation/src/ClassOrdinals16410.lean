import ClassSet16410
/-! The ordinals of L_a are exactly the members of a. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
noncomputable section
namespace IU16410.Construct
open ZFCModel Stage
variable {M : ZFCModel.{0}} {A S x : M.obj}

def disj (p q : Formula) := Formula.imp (.imp p .bot) q
def transF := Formula.all (.imp (.mem 0 1) (.all (.imp (.mem 0 1) (.mem 0 2))))
def ordF := conj transF (conj (.all (.imp (.mem 0 1) transF))
  (.all (.all (.imp (.mem 1 2) (.imp (.mem 0 2)
    (disj (.eq 1 0) (disj (.mem 1 0) (.mem 0 1))))))))

theorem rel_conj (M : ZFCModel.{0}) (S v p q) :
    relHolds M S v (conj p q) ↔ relHolds M S v p ∧ relHolds M S v q := by
  simp only [conj,relHolds];tauto

theorem rel_disj (M : ZFCModel.{0}) (S v p q) :
    relHolds M S v (disj p q) ↔ relHolds M S v p ∨ relHolds M S v q := by
  simp only [disj,relHolds];tauto

theorem rel_trans (u : M.isTrans S) (h : M.mem x S) (v : Nat → M.obj) :
    relHolds M S (push x v) transF ↔ M.isTrans x := by
  simp only [transF,relHolds,push]
  exact ⟨fun p i m y a => p i (u _ h _ m) m y (u _ (u _ h _ m) _ a) a,
    fun p i _ m y _ a => p i m y a⟩

theorem rel_ord (u : M.isTrans S) (h : M.mem x S) (v : Nat → M.obj) :
    relHolds M S (push x v) ordF ↔ M.Ordinal x := by
  rw [ordF,rel_conj,rel_trans u h,rel_conj]
  unfold Sets.Ordinal
  apply and_congr Iff.rfl;apply and_congr
  · simp only [relHolds,push]
    exact ⟨fun p i m => (rel_trans u (u _ h _ m) _).mp (p i (u _ h _ m) m),
      fun p i a m => (rel_trans u a _).mpr (p i m)⟩
  simp only [relHolds,rel_disj,push]
  exact ⟨fun p i j a b => p i (u _ h _ a) j (u _ h _ b) a b,fun p i _ j _ => p i j⟩

def Exact (M : ZFCModel.{0}) (a : M.obj) := ∀ i, M.mem i a ↔ M.mem i (L M a) ∧ M.Ordinal i

theorem exact_df (M : ZFCModel.{0}) : DP (singleC M) (Exact M) := by
  unfold Exact;apply DP.every
  exact (DP.mem (DF.here _) DF.input1).iff
    ((DP.mem (DF.here _) (L_df DF.input1)).both (ord_df (DF.here _)))

theorem level_above (a : M.Ordinal A) (h : Exact M A) : M.mem A (nextLevel M (L M A)) := by
  by_cases n : ∃ x, M.mem x (L M A)
  · obtain ⟨x,m⟩ := n
    obtain ⟨B,b,w⟩ := relative_comprehension ordF (fun _ => x) (fun _ => m)
    have e : A=B := by
      apply M.laws.ext; intro i;rw [h i,w]
      exact and_congr_right fun z => (rel_ord (L_trans a) z _).symm
    exact e.symm ▸ b
  have e : A=L M A := M.laws.ext _ _ fun i =>
    ⟨fun m => ((h _).mp m).1,fun m => (n ⟨i,m⟩).elim⟩
  exact Eq.mp (congrArg (fun y => M.mem y (nextLevel M (L M A))) e.symm) (self_mem M _)

theorem exact_step (a : M.Ordinal A) (ih : ∀ i, M.mem i A → Exact M i) : Exact M A := by
  intro x
  constructor
  · intro hx
    exact ⟨(mem_L a _).mpr ⟨x,hx,level_above (ord_mem a hx) (ih x hx)⟩,ord_mem a hx⟩
  rintro ⟨m,o⟩
  obtain ⟨i,hi,w⟩ := (mem_L a x).mp m
  rcases compare_ord o (ord_mem a hi) with rfl|q|q
  · exact hi
  · exact a.1 _ hi _ q
  exact (not_self M _ ((ih i hi i).mpr ⟨nextLevel_sub w _ q,ord_mem a hi⟩)).elim

theorem ordinals_at (a : M.Ordinal A) : Exact M A :=
  exact_step a (induct (Exact M) (exact_df M) a.1 (fun _ h => exact_step (ord_mem a h)))

theorem inL_ordinal (a : M.Ordinal A) : InL M A :=
  ⟨_,successor_ord a,((ordinals_at (successor_ord a) A).mp ((M.mem_succ _ _).mpr (.inr rfl))).1⟩
end IU16410.Construct
