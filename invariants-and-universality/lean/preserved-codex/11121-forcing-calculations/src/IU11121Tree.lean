import IU11121Creature

/-! Q4^mt, with order oriented so the left argument is stronger.
Nodes use level tags. Finite fronts are represented by a cut level bounding
them, and weighted values are computed down through that level. -/
open Set
namespace IU11121.Measured
noncomputable section
variable {d : Kind}
abbrev Node (d : Kind) := List (Σ n,Word d n)

def Proper (s : Node d) : Prop := ∀ i (h : i < s.length), (s[i]'h).1 = i

def next (s : Node d) (w : Word d s.length) := s ++ [⟨s.length,w⟩]

theorem Proper.next {s : Node d} (hs : Proper s) (w : Word d s.length) :
    Proper (Measured.next s w) := by
  intro i h
  by_cases hi : i < s.length
  · unfold Measured.next at h ⊢
    rw [List.getElem_append_left hi]
    exact hs i hi
  · have eq : i = s.length := by
      simp only [Measured.next,List.length_append,List.length_cons,List.length_nil] at h
      omega
    subst i
    simp [Measured.next]

theorem Proper.prefix {s t : Node d} (hs : Proper s) (ht : t <+: s) : Proper t := by
  obtain ⟨u,rfl⟩ := ht
  intro i hi
  have h := hs i (by simp; omega)
  rwa [List.getElem_append_left hi] at h

structure Tree (d : Kind) where
  root : Node d
  nodes : Set (Node d)
  creature : ∀ s : Node d, Creature d s.length
  rooted : root ∈ nodes
  proper : ∀ s ∈ nodes, Proper s
  after : ∀ s ∈ nodes, root <+: s
  down : ∀ s ∈ nodes, ∀ t, root <+: t → t <+: s → t ∈ nodes
  succ : ∀ s ∈ nodes, ∀ w, next s w ∈ nodes ↔ w ∈ (creature s).pos

def Front (T : Tree d) (A : Set (Node d)) (N : ℕ) : Prop :=
  A ⊆ T.nodes ∧ (∀ s ∈ A, s.length ≤ N) ∧
  (∀ s ∈ A, ∀ t ∈ A, s <+: t → s = t) ∧
  ∀ s ∈ T.nodes, N ≤ s.length → ∃ t ∈ A, t <+: s

def Growing (T : Tree d) : Prop :=
  ∀ n, ∃ A N, Front T A N ∧
    ∀ s ∈ A, ∀ t ∈ T.nodes, s <+: t → s ≠ t → n ≤ (T.creature t).n

open scoped Classical in
def cut (T : Tree d) (A : Set (Node d)) : ℕ → Node d → ℝ
  | 0,_ => 1
  | n+1,s => if s ∈ A then 1 else F (T.creature s) fun w => cut T A n (next s w)

def Positive (T : Tree d) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ A N, Front T A N → ε ≤ cut T A (N - T.root.length) T.root

structure Q (d : Kind) extends Tree d where
  norm : Growing toTree
  positive : Positive toTree

def refines (S T : Q d) : Prop :=
  S.nodes ⊆ T.nodes ∧ ∀ s ∈ S.nodes, Stronger (S.creature s) (T.creature s)

theorem refines.refl (T : Q d) : refines T T := ⟨Subset.rfl,fun _ _ => .refl _⟩
theorem refines.trans {R S T : Q d} (l : refines R S) (m : refines S T) : refines R T :=
  ⟨l.1.trans m.1,fun s h => (l.2 s h).trans (m.2 s (l.1 h))⟩

def allTree (d : Kind) : Tree d where
  root := []
  nodes := {s | Proper s}
  creature := fun s => full d s.length
  rooted := by intro _ h; exact (Nat.not_lt_zero _ h).elim
  proper := fun _ h => h
  after := fun _ _ => List.nil_prefix
  down := fun _ h _ _ u => Proper.prefix h u
  succ := fun _ h w => ⟨fun _ => Finset.mem_univ _,fun _ => Proper.next h w⟩

theorem allTree_norm (d : Kind) : Growing (allTree d) := by
  intro n
  let A := {s : Node d | Proper s ∧ s.length = n}
  refine ⟨A,n,⟨fun _ h => h.1,fun _ h => h.2.le,?_,?_⟩,?_⟩
  · rintro s ⟨_,hs⟩ t ⟨_,ht⟩ h
    exact h.eq_of_length (hs.trans ht.symm)
  · intro s hs h
    have u := List.take_prefix n s
    exact ⟨s.take n,⟨Proper.prefix hs u,by simp [min_eq_left h]⟩,u⟩
  · rintro s ⟨_,hs⟩ t _ h _
    exact hs ▸ h.length_le

theorem allTree_cut (d : Kind) (A : Set (Node d)) (n : ℕ) (s : Node d) :
    cut (allTree d) A n s = 1 := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [cut]
    split
    · rfl
    · simp only [ih]
      exact full_average _ _

def fullCondition (d : Kind) : Q d :=
  ⟨allTree d,allTree_norm d,1,zero_lt_one,fun A _ _ => (allTree_cut d A _ _).ge⟩

theorem toTop (T : Q d) : refines T (fullCondition d) := by
  refine ⟨fun _ h => T.proper _ h,?_⟩
  intro s _
  refine ⟨(T.creature s).bound,?_,Finset.subset_univ _⟩
  intro i b h
  cases h

theorem cut_bounds (T : Tree d) (A : Set (Node d)) (n : ℕ) (s : Node d) :
    0 ≤ cut T A n s ∧ cut T A n s ≤ 1 := by
  induction n generalizing s with
  | zero => exact ⟨zero_le_one,le_rfl⟩
  | succ n ih =>
    rw [cut]
    split
    · exact ⟨zero_le_one,le_rfl⟩
    · exact ⟨nonnegative _ (fun w _ => (ih _).1),at_most_one _ (fun w _ => (ih _).2)⟩

theorem cut_decreasing (T : Tree d) (A : Set (Node d)) (n : ℕ) (s : Node d) :
    cut T A (n+1) s ≤ cut T A n s := by
  induction n generalizing s with
  | zero => exact (cut_bounds T A 1 s).2
  | succ n ih =>
    conv => rhs; rw [cut]
    conv => lhs; rw [cut]
    split
    · exact le_rfl
    · exact mono _ fun _ _ => ih _

end
end IU11121.Measured
