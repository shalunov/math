import IU1083Interleave

/-! An explicit injection of b × ω into the infinite ordinal b. Pair the
finite tail with the new coordinate. If the result would leave b, send it
to a disjoint set of natural numbers. Only the final block can overflow. -/
noncomputable section
namespace IU1083.FO.Offsets
open IU1082 IUActualGroundForcing ZFSet Represented Numbers
variable {M a b c x y : Z} {n : ℕ}

def root (a : Z) := ¬ ∃ x ∈ a, a = insert x x
def climb (a : Z) : ℕ → Z
  | 0 => a
  | i+1 => insert (climb a i) (climb a i)

theorem up_ord (o : a.IsOrdinal) : (insert a a).IsOrdinal := by
  rw [← o.toZFSet_rank_eq,← Ordinal.toZFSet_add_one]
  exact isOrdinal_toZFSet _

theorem climb_ord (o : a.IsOrdinal) (i : ℕ) : (climb a i).IsOrdinal := by
  induction i with
  | zero => exact o
  | succ i ih => exact up_ord ih

theorem climb_strict (a : Z) : StrictMono (fun i => (climb a i).rank) :=
  strictMono_nat_of_lt_succ fun _ => rank_lt_of_mem (mem_insert _ _)

theorem under (o : a.IsOrdinal) (r : root b) (t : b.IsOrdinal) (h : a ∈ b) (i : ℕ) :
    climb a i ∈ b := by
  induction i with
  | zero => exact h
  | succ i ih =>
    rcases (climb_ord o (i+1)).mem_trichotomous t with e|e|e
    · exact e
    · exact (r ⟨_,ih,e.symm⟩).elim
    · rcases mem_insert_iff.mp e with eq|e
      · exact (mem_irrefl _ (eq ▸ ih : b ∈ b)).elim
      · exact ((rank_lt_of_mem ih).asymm (rank_lt_of_mem e)).elim

theorem decompose (x : Z) : ∃ a i, root a ∧ x = climb a i := by
  induction x using ZFSet.inductionOn with
  | _ x ih =>
    by_cases h : root x
    · exact ⟨x,0,h,rfl⟩
    obtain ⟨y,hy,e⟩ := not_not.mp h
    obtain ⟨a,i,k,rfl⟩ := ih y hy
    exact ⟨a,i+1,k,e⟩

theorem below (o : b.IsOrdinal) (h : climb a n ∈ b) : a ∈ b := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih (o.mem_trans (mem_insert _ _) h)

theorem unique {i j : ℕ} (o : a.IsOrdinal) (p : b.IsOrdinal)
    (r : root a) (s : root b) (e : climb a i = climb b j) : a = b ∧ i = j := by
  rcases o.mem_trichotomous p with h|rfl|h
  · have t := under o s p h i
    rw [e] at t
    exact (mem_irrefl _ (below p t)).elim
  · exact ⟨rfl,(climb_strict a).injective (congrArg ZFSet.rank e)⟩
  · have t := under p r o h j
    rw [← e] at t
    exact (mem_irrefl _ (below o t)).elim

theorem finite_in (o : b.IsOrdinal) (u : Infinite (↥b)) (i : ℕ) : nat i ∈ b := by
  rcases (isOrdinal_toZFSet (i : Ordinal.{0})).mem_or_subset o with h|h
  · exact h
  have t : Finite (↥b) := by
    apply Set.finite_coe_iff.mpr
    apply (Set.finite_range (fun j : Fin i => nat j.val)).subset
    intro z hz
    obtain ⟨j,hj,rfl⟩ := Text.in_nat (i := i) (h hz)
    exact ⟨⟨j,hj⟩,rfl⟩
  exact (u.not_finite t).elim

def index (a b : Z) (n : ℕ) :=
  open scoped Classical in
  if climb a (Nat.pair 0 n) ∈ b then climb a (Nat.pair 0 n) else nat (Nat.pair 1 n)

theorem climb_zero (n : ℕ) : climb (∅ : Z) n = nat n := by
  induction n with
  | zero => simp [climb,nat]
  | succ n ih => rw [climb,ih,Sentences.succ_eq]

theorem index_unique (o : b.IsOrdinal) (ha : a ∈ b) (hc : c ∈ b)
    (r : root a) (s : root c) {i j : ℕ} (e : index a b i = index c b j) :
    a = c ∧ i = j := by
  have oa := o.mem ha
  have oc := o.mem hc
  have re : root (∅ : Z) := by simp [root]
  unfold index at e
  split_ifs at e with h k k
  · obtain ⟨u,v⟩ := unique oa oc r s e
    exact ⟨u,(Nat.pair_eq_pair.mp v).2⟩
  · rw [← climb_zero] at e
    exact (Nat.zero_ne_one (Nat.pair_eq_pair.mp (unique oa isOrdinal_empty r re e).2).1).elim
  · rw [← climb_zero] at e
    exact (Nat.one_ne_zero (Nat.pair_eq_pair.mp (unique isOrdinal_empty oc re s e).2).1).elim
  · refine ⟨?_,(Nat.pair_eq_pair.mp (nat_injective e)).2⟩
    rcases oa.mem_trichotomous oc with p|p|p
    · exact (h (o.mem_trans (under oa s oc p _) hc)).elim
    · exact p
    · exact (k (o.mem_trans (under oc r oa p _) ha)).elim

theorem climb_mem (B : Basic M) (ha : a ∈ M) (i : ℕ) : climb a i ∈ M := by
  induction i with
  | zero => exact ha
  | succ i ih => exact Numbers.append B ih ih

def Offset (a i z : Z) := ∃ k, i = nat k ∧ z = climb a k

theorem offset_def (a i z : Fin n) :
    Represented (fun _ e => Offset (e a) (e i) (e z)) := by
  have h : Represented (fun M e => Number (e i) ∧
      Run M (e i) (e a) (e z) (fun u v => v = insert u u)) := by
    apply both (number_def _)
    exact run_def i a z (fun _ _ u v => v = insert u u) (fun _ => succ_def)
  refine h.change fun M B e he => ?_
  have k (m : ℕ) (y : Z) (hy : y ∈ M) :
      Run M (nat m) (e a) y (fun u v => v = insert u u) ↔ y = climb (e a) m := by
    rw [run_iff B hy]
    constructor
    · intro t
      generalize eq : e a = x at t
      clear hy
      induction t with
      | nil => rfl
      | snoc _ _ r ih => rw [r,ih eq]; rfl
    · rintro rfl
      clear hy
      induction m with
      | zero => exact .nil (he _)
      | succ m ih => exact .snoc ih (climb_mem B (he a) (m+1)) rfl
  constructor
  · rintro ⟨⟨m,r⟩,t⟩
    rw [← r] at t
    exact ⟨m,r.symm,(k _ _ (he z)).mp t⟩
  · rintro ⟨m,e,t⟩
    exact ⟨⟨m,e.symm⟩,by rw [e]; exact (k _ _ (he z)).mpr t⟩

end IU1083.FO.Offsets
