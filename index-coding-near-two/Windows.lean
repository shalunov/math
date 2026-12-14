module

public import Threshold

/-! A polymatroid converse for finite zero-error index coding. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 860000
noncomputable section
namespace Index
open Real Finset
open scoped Classical
variable {I J : Type*} [DecidableEq I] {G : Graph I} {R : ℝ}

variable {i j k : I}

namespace Windows
variable {s d v n : ℕ}

def block (p : ℕ → I) (i : ℕ) : ℕ → Finset I
  | 0 => ∅
  | s+1 => insert (p i) (block p (i+1) s)

variable (p : ℕ → I)
lemma contains (i : ℕ) : ∀ {s j : ℕ}, j < s → p (i+j) ∈ block p i s := by
  intro s
  induction s generalizing i with
  | zero => intro j hj; omega
  | succ s ih =>
    intro j hj
    rw [block]
    cases j with
    | zero => exact mem_insert_self _ _
    | succ j =>
      rw [show i+(j+1) = i+1+j by omega]
      exact mem_insert_of_mem (ih _ (Nat.lt_of_succ_lt_succ hj))

lemma members (i : ℕ) : ∀ {s : ℕ} {x : I}, x ∈ block p i s → ∃ j < s, x = p (i+j) := by
  intro s
  induction s generalizing i with
  | zero => simp [block]
  | succ s ih =>
    intro x h
    rw [block,mem_insert] at h
    rcases h with he|h
    · exact ⟨0,by omega,he⟩
    · obtain ⟨j,hj,he⟩ := ih _ h
      exact ⟨j+1,by omega,he.trans (congrArg p (show i+1+j=i+(j+1) by omega))⟩

lemma nested (i s : ℕ) : block p i s ⊆ block p i (s+1) := by
  intro x h
  obtain ⟨j,hj,rfl⟩ := members p i h
  exact contains p i (Nat.lt_succ_of_lt hj)

lemma cycle (hper : ∀ i, p (i+n) = p i) (i s : ℕ) :
    block p (i+n) s = block p i s := by
  induction s generalizing i with
  | zero => simp only [block]
  | succ s ih =>
    rw [block,block,hper,show i+n+1=i+1+n by omega,ih]

variable (h : Resource G R)

def total (n s : ℕ) := ∑ i ∈ range n, h.val (block p i s)

lemma shifted (hper : ∀ i, p (i+n) = p i) (a s : ℕ) :
    ∑ i ∈ range n, h.val (block p (a+i) s) = total p h n s := by
  induction a with
  | zero => simp only [Nat.zero_add,total]
  | succ a ih =>
    let f (i : ℕ) := h.val (block p (a+i) s)
    have he := sum_range_succ' f n
    rw [sum_range_succ] at he
    have hm : f n = f 0 := congrArg h.val (cycle p hper a s)
    rw [hm] at he
    rw [← ih,add_right_cancel he]
    apply sum_congr rfl
    intro i _
    exact congrArg (fun k => h.val (block p k s)) (by omega : a+1+i = a+(i+1))

lemma concave (hper : ∀ i, p (i+n) = p i) (s : ℕ) :
    total p h n (s+2) + total p h n s ≤ total p h n (s+1) + total p h n (s+1) := by
  have he (i : ℕ) : h.val (block p i (s+2)) + h.val (block p (1+i) s) ≤
      h.val (block p i (s+1)) + h.val (block p (1+i) (s+1)) := by
    rw [Nat.add_comm 1 i]
    exact h.slide _ (nested p _ _)
  have hu := sum_le_sum (s:=range n) (fun i _ => he i)
  rw [sum_add_distrib,sum_add_distrib,shifted p h hper,shifted p h hper] at hu
  exact hu

end Windows
end Index
