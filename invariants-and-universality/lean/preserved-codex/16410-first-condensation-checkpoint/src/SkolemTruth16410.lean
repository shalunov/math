import SkolemClosure16410

/-! Parameter-free codes, Tarski–Vaught witnesses, and full satisfaction
for the given membership language. The indexed set of codes and the
assignment extensions are internal to the original model. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5200000
noncomputable section
namespace IU16410.Construct.Condense
open ZFCModel Stage
variable {M : ZFCModel.{0}} {H D R F G A B S T x y t : M.obj}

theorem read_extend {s q} (eq : M.ev q M.empty = x) (sh : shift M s q) :
    read M q = push x (read M s) := by
  funext n
  cases n with
  | zero => exact eq
  | succ n => exact sh _ (idx_nat M n)

theorem code_for (M : ZFCModel.{0}) (A : M.obj) (p : Formula) :
    ∃ R, M.mem R (codes M A) ∧ ∀ s, M.mem s (seq M A) →
      (M.mem s R ↔ relHolds M A (read M s) p) := by
  have term (i) := var_mem M.empty (idx_nat M i)
  induction p with
  | eq i j =>
    refine ⟨_,atom_mem _ true (term i) (term j),fun s h => ?_⟩
    simp only [atom_iff,h,true_and,ite_true,val_var,relHolds,read]
  | mem i j =>
    refine ⟨_,atom_mem _ false (term i) (term j),fun s h => ?_⟩
    simp only [atom_iff,h,true_and,Bool.false_eq_true,ite_false,val_var,relHolds,read]
  | bot =>
    exact ⟨_,empty_mem _ _ _,fun _ _ => ⟨fun h => (M.laws.empty_spec _ h).elim,False.elim⟩⟩
  | imp p q hp hq =>
    obtain ⟨u,a,b⟩ := hp
    obtain ⟨v,c,d⟩ := hq
    refine ⟨_,imp_mem a c,fun s h => ?_⟩
    rw [imp_iff,and_iff_right h,b _ h,d _ h,relHolds]
  | all p ih =>
    obtain ⟨u,a,b⟩ := ih
    refine ⟨_,quant_mem a,fun s h => ?_⟩
    rw [quant_iff,and_iff_right h,relHolds]
    constructor
    · intro pass x hx
      obtain ⟨q,hq,i,tail⟩ := extend_seq h hx
      rw [← read_extend i tail]
      exact (b _ hq).mp (pass _ hq tail)
    intro pass q hq tail
    rw [b q hq,read_extend (x := M.ev q M.empty) rfl tail]
    exact pass _ (ev_mem ((seq_iff _ _ _).mp hq) M.laws.infinity.1.1)

theorem rel_support (p : Formula) (e v : Nat → M.obj)
    (h : ∀ i, i < width p → e i = v i) : relHolds M A e p ↔ relHolds M A v p := by
  induction p generalizing e v with
  | eq i j =>
    simp only [width] at h
    exact iff_of_eq (congrArg₂ Eq (h i (Nat.lt_succ_of_le (le_max_left _ _)))
      (h j (Nat.lt_succ_of_le (le_max_right _ _))))
  | mem i j =>
    simp only [width] at h
    exact iff_of_eq (congrArg₂ M.mem (h i (Nat.lt_succ_of_le (le_max_left _ _)))
      (h j (Nat.lt_succ_of_le (le_max_right _ _))))
  | bot => exact Iff.rfl
  | imp p q u v' =>
    exact imp_congr (u e v fun i l => h i (lt_of_lt_of_le l (le_max_left _ _)))
      (v' e v fun i l => h i (lt_of_lt_of_le l (le_max_right _ _)))
  | all p ih =>
    rw [relHolds,relHolds]
    refine forall_congr' fun z => imp_congr Iff.rfl (ih _ _ ?_)
    rintro (_|n) hn
    · rfl
    exact h n (lt_trans (Nat.lt_succ_self n) hn)

def Elementary (M : ZFCModel.{0}) (H A : M.obj) : Prop :=
  ∀ p e, (∀ i, M.mem (e i) H) → (relHolds M H e p ↔ relHolds M A e p)

namespace Skolem
variable (h : Skolem M A H T)
include h

theorem finite_prefix (n : Nat) (e : Nat → M.obj) (d : ∀ i, M.mem (e i) H) :
    ∃ s, M.mem s T ∧ M.mem s (seq M A) ∧ ∀ i, i < n → read M s i = e i := by
  induction n generalizing e with
  | zero =>
    obtain ⟨s,a,b⟩ := h.start
    exact ⟨s,a,b,fun _ l => (Nat.not_lt_zero _ l).elim⟩
  | succ n ih =>
    obtain ⟨s,a,b,u⟩ := ih (fun k => e (k+1)) (fun _ => d _)
    obtain ⟨q,v,w,z,r⟩ := h.extend _ a b _ (d 0)
    refine ⟨q,v,w,?_⟩
    rw [read_extend z r]
    rintro (_|j) hj
    · rfl
    exact u _ (Nat.lt_of_succ_lt_succ hj)

theorem counterexample (p : Formula) (e : Nat → M.obj) (d : ∀ i, M.mem (e i) H)
    (failure : ∃ x, M.mem x A ∧ ¬ relHolds M A (push x e) p) :
    ∃ y, M.mem y H ∧ ¬ relHolds M A (push y e) p := by
  obtain ⟨s,a,b,w⟩ := h.finite_prefix (width p) e d
  obtain ⟨R,code,test⟩ := code_for M A p
  have ok (x q) (u : Cons M A s x q) : M.mem q R ↔ relHolds M A (push x e) p := by
    rw [test q u.1,read_extend u.2.1 u.2.2]
    apply rel_support
    rintro (_|j) hj
    · rfl
    exact w _ (lt_trans (Nat.lt_succ_self j) hj)
  obtain ⟨x,hx,no⟩ := failure
  obtain ⟨q,m,v⟩ := extend_seq b hx
  have c : Cons M A s x q := ⟨m,v⟩
  obtain ⟨y,k,_,r,z,l⟩ := h.witness s a b R code
    ⟨x,hx,q,c,fun yes => no ((ok _ _ c).mp yes)⟩
  exact ⟨y,k,fun yes => l ((ok _ _ z).mpr yes)⟩

theorem elementary : Elementary M H A := by
  intro p
  induction p with
  | imp p q u v => exact fun e k => imp_congr (u e k) (v e k)
  | all p ih =>
    intro e k
    have equiv (y) (hy : M.mem y H) := ih (push y e) (by
      rintro (_|j)
      · exact hy
      exact k j)
    rw [relHolds,relHolds]
    constructor
    · intro pass x hx
      by_contra bad
      obtain ⟨y,m,no⟩ := h.counterexample p e k ⟨x,hx,bad⟩
      exact no ((equiv y m).mp (pass y m))
    exact fun pass y hy => (equiv y hy).mpr (pass y (h.inside _ hy))
  | _ => exact fun _ _ => Iff.rfl

end Skolem
end IU16410.Construct.Condense
