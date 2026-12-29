import RR.Closure
import RR.Tables
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.InvariantChoice.FiniteSlices
open RR.Transport RR.Enum
namespace RR.Words
noncomputable section
open scoped Classical
variable {S I X : Type} [Fintype S] [Fintype I]

def letter (s : S) : ℕ := (Fintype.equivFin S s).val
theorem letter_eq (s t : S) : letter s = letter t ↔ s = t :=
  ⟨fun e => (Fintype.equivFin S).injective (Fin.ext e),congrArg _⟩
def code : List S → ℕ
  | [] => 0
  | s :: g => Nat.pair (letter s) (code g) + 1

def triple (g d k : ℕ) := Nat.pair g (Nat.pair d k)
def read (R : Record) (g : ℕ) (A : Record) : Record :=
  {k | ∃ d, triple g d k ∈ R ∧ mask d ⊆ A}

theorem read_exact {F : Record → Record} (h : Operator F) {R : Record} {g : ℕ}
    (e : ∀ d k, triple g d k ∈ R ↔ k ∈ F (mask d)) (A : Record) : read R g A = F A := by
  ext k
  simp only [read,Set.mem_ofPred_eq,e]
  constructor
  · rintro ⟨_,p,u⟩
    exact h.mono u p
  intro p
  obtain ⟨w,u,v⟩ := h.1 k A p
  obtain ⟨d,t⟩ := finite_mask w
  exact ⟨d,v _ (by rw [t]),by rwa [t]⟩

def idx (p : ℕ) := p.unpair.1
def lab (p : ℕ) := (idx p - 1).unpair.1
def rest (p : ℕ) := (idx p - 1).unpair.2
def arg (p : ℕ) := p.unpair.2.unpair.1
def out (p : ℕ) := p.unpair.2.unpair.2

variable (a : Atlas X S I)
def child (s : S) (i : I) (R : Record) : Record :=
  {p | out p ∈ a.exit s i (read R (rest p) (a.enter i (mask (arg p))))}

def update (R : Record) : Record :=
  {p | (idx p = 0 ∧ out p ∈ mask (arg p)) ∨
      (idx p ≠ 0 ∧ ∃ s : S, lab p = letter s ∧ p ∈ majority (fun i => child a s i R))}

variable (en : ∀ i, Operator (a.enter i)) (ex : ∀ s i, Operator (a.exit s i))
include en ex

omit [Fintype S] in
theorem child_op (s : S) (i : I) : Operator (child a s i) := by
  change Test (fun R p => out p ∈ a.exit s i (read R (rest p) (a.enter i (mask (arg p)))))
  apply (ex s i).query (P:=fun R p j => j ∈ read R (rest p) (a.enter i (mask (arg p))))
    (fun _ => projR .right)
  simp only [read,Set.mem_ofPred_eq,Set.subset_def]
  apply test_ex
  apply Test.and (test_mem fun _ =>
    .pair (projR (.diff (projL (projL .left)) (.const 1))) (.pair .right (projR .left)))
  apply Test.small _ (fun _ => .right)
  apply (en i).query (P:=fun _ p j => j ∈ mask (arg p.unpair.1.unpair.1.unpair.1))
    (fun _ => .right)
  exact test_check fun _ => bit (projL (projR (projL (projL (projL .left))))) .right

theorem update_op : Operator (update a) := by
  change Test (fun R p => (idx p = 0 ∧ out p ∈ mask (arg p)) ∨
    (idx p ≠ 0 ∧ ∃ s : S, lab p = letter s ∧ p ∈ majority (fun i => child a s i R)))
  apply Test.or (test_check fun _ => (Check.eq .left (.const 0)).and
    (bit (projL .right) (projR .right)))
  apply Test.and (test_check fun _ => (Check.eq .left (.const 0)).not)
  apply Test.congr (Slice.test_exists_fin Finset.univ (fun s R p =>
    lab p = letter s ∧ p ∈ majority (fun i => child a s i R)) ?_)
  · simp
  intro s
  apply Test.and (test_check fun _ => Check.eq (projL (.diff .left (.const 1))) (.const _))
  exact vote_op (child_op a en ex s) (fun n => Fintype.card I < 2*n)
    (by intro u v h t; omega)

theorem word_table (g : List S) (d k : ℕ) :
    triple (code g) d k ∈ closure (update a) ↔ k ∈ a.transport g (mask d) := by
  induction g generalizing k d with
  | nil =>
    rw [← closure_fixed (update_op a en ex)]
    simp [update,idx,triple,code,out,arg,Atlas.transport]
  | cons s g ih =>
    rw [← closure_fixed (update_op a en ex)]
    have j := read_exact (word_op a en ex g) ih
    simp only [update,Set.mem_ofPred_eq,triple,idx,code,Nat.unpair_pair,Nat.succ_ne_zero,
      false_and,false_or,ne_eq,not_false_eq_true,true_and,lab,Nat.add_sub_cancel,letter_eq]
    rw [exists_eq_left']
    have c (i : I) :
        (Nat.pair (Nat.pair (letter s) (code g)+1) (Nat.pair d k)) ∈
          child a s i (closure (update a)) ↔
          k ∈ a.exit s i (a.transport g (a.enter i (mask d))) := by
      simp only [child,Set.mem_ofPred_eq,rest,idx,arg,out,Nat.unpair_pair,Nat.add_sub_cancel,j]
    simp only [Atlas.transport,majority,Set.mem_ofPred_eq,votes,count,c]

def bank (A : Record) : Record :=
  {p | p.unpair.2 ∈ read (closure (update a)) p.unpair.1 A}

theorem bank_op : Operator (bank a) := by
  change Test (fun A p => p.unpair.2 ∈ read (closure (update a)) p.unpair.1 A)
  simp only [read,Set.mem_ofPred_eq,Set.subset_def]
  apply test_ex
  apply Test.and ((closure_test (update_op a en ex)).sub fun _ =>
    .pair (projL .left) (.pair .right (projR .left)))
  apply Test.small _ (fun _ => .right)
  exact test_mem fun _ => .right

theorem bank_word (A : Record) (g : List S) (k : ℕ) :
    Nat.pair (code g) k ∈ bank a A ↔ k ∈ a.transport g A := by
  simp only [bank,Set.mem_ofPred_eq,Nat.unpair_pair]
  rw [read_exact (word_op a en ex g) (word_table a en ex g)]

/-- One c.e. list, chosen before the word and both endpoints. -/
theorem uniform_words : ∃ F, Listed F ∧ ∀ (g : List S) (v : X),
    v ∈ a.C → a.act g v ∈ a.C → ∀ k,
      Nat.pair (code g) k ∈ F (a.h v) ↔ k ∈ a.h (a.act g v) := by
  refine ⟨bank a,(listed_iff _).mpr (bank_op a en ex),fun g v h t k => ?_⟩
  rw [bank_word a en ex,a.two_endpoints g v h t]

end
end RR.Words
