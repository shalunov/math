import RR.Numbering
open RR.Transport RR.Enum
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.InvariantChoice.FiniteSlices
open scoped Classical
namespace RR.Separation
noncomputable section

def loc (i n j : ℕ) := Nat.pair i (Nat.pair n j)
def mark (s i n j : ℕ) := Nat.pair s (loc i n j)
def leftCode (p : ℕ) :=
  Nat.pair p.unpair.1 (mark 1 p.unpair.2.unpair.1 p.unpair.2.unpair.2.unpair.1
    p.unpair.2.unpair.2.unpair.2)
def rightCode (p : ℕ) :=
  Nat.pair p.unpair.1 (mark 0 p.unpair.2.unpair.1 p.unpair.2.unpair.2.unpair.1
    (p.unpair.2.unpair.2.unpair.2+1))

theorem left_num : Num leftCode := fun _ =>
  .pair .left (.pair (.const 1) (.pair (projL .right)
    (.pair (projL (projR .right)) (projR (projR .right)))))
theorem right_num : Num rightCode := fun _ =>
  .pair .left (.pair (.const 0) (.pair (projL .right)
    (.pair (projL (projR .right)) (.sum (projR (projR .right)) (.const 1)))))

def axis (p : ℕ) := p.unpair.2.unpair.1
def point (p : ℕ) := p.unpair.2.unpair.2.unpair.1
def level (p : ℕ) := p.unpair.2.unpair.2.unpair.2.unpair.1
def slot (p : ℕ) := p.unpair.2.unpair.2.unpair.2.unpair.2
def evenCode (p j : ℕ) := Nat.pair p.unpair.1 (mark (axis p) (point p) (level p - 1) j)
def midCode (p j : ℕ) := Nat.pair p.unpair.1 (loc (point p) (level p - 1) j)

theorem axis_num : Num axis := fun _ => projL .right
theorem point_num : Num point := fun _ => projL (projR .right)
theorem level_num : Num level := fun _ => projL (projR (projR .right))
theorem slot_num : Num slot := fun _ => projR (projR (projR .right))
theorem even_num : Num (fun q => evenCode q.unpair.1 q.unpair.2) := fun O =>
  .pair (projL .left) (.pair ((axis_num O).comp .left) (.pair ((point_num O).comp .left)
    (.pair (.diff ((level_num O).comp .left) (.const 1)) .right)))
theorem mid_num : Num (fun q => midCode q.unpair.1 q.unpair.2) := fun O =>
  .pair (projL .left) (.pair ((point_num O).comp .left)
    (.pair (.diff ((level_num O).comp .left) (.const 1)) .right))

abbrev Predicate := Record → ℕ → Prop
def refineStep (P N U L R : Predicate) (X : Record) (p : ℕ) :=
  (level p = 0 ∧ ((axis p = 0 ∧ slot p = 1 ∧ P X (point p)) ∨
    (axis p = 1 ∧ slot p = 0 ∧ N X (point p)))) ∨
  (level p ≠ 0 ∧ ∃ j, (slot p = j+j ∧ U X (evenCode p j)) ∨
    (slot p = j+j+1 ∧ ((axis p = 0 ∧ L X (midCode p j)) ∨ (axis p = 1 ∧ R X (midCode p j)))))

theorem step_test {P N U L R : Predicate} (p : Test P) (n : Test N) (u : Test U)
    (l : Test L) (r : Test R) : Test (refineStep P N U L R) := by
  unfold refineStep
  apply Test.or
  · apply Test.and (test_check fun O => Check.eq (level_num O) (.const 0))
    apply Test.or
    · exact (test_check fun O => Check.eq (axis_num O) (.const 0)).and
        ((test_check fun O => Check.eq (slot_num O) (.const 1)).and (p.sub point_num))
    exact (test_check fun O => Check.eq (axis_num O) (.const 1)).and
      ((test_check fun O => Check.eq (slot_num O) (.const 0)).and (n.sub point_num))
  apply Test.and (test_check fun O => (Check.eq (level_num O) (.const 0)).not)
  apply test_ex
  apply Test.or
  · exact (test_check fun O => Check.eq ((slot_num O).comp .left) (.sum .right .right)).and
      (u.sub even_num)
  apply Test.and (test_check fun O => Check.eq ((slot_num O).comp .left)
    (.sum (.sum .right .right) (.const 1)))
  exact ((test_check fun O => Check.eq ((axis_num O).comp .left) (.const 0)).and
    (l.sub mid_num)).or ((test_check fun O => Check.eq ((axis_num O).comp .left) (.const 1)).and
    (r.sub mid_num))

def Mesh (P N : Prop) (D : ℕ → ℕ → ℕ → Prop) :=
  (∀ s j, D s 0 j ↔ ((s = 0 ∧ j = 1 ∧ P) ∨ (s = 1 ∧ j = 0 ∧ N))) ∧
  (∀ s n j, D s (n+1) (j+j) ↔ D s n j) ∧
  (∀ n j, D 0 n (j+1) ∨ D 1 n j →
    (¬D 1 n j → D 0 (n+1) (j+j+1)) ∧
    (D 0 (n+1) (j+j+1) → ¬ D 1 (n+1) (j+j+1)) ∧
    (¬D 1 (n+1) (j+j+1) → D 0 n (j+1)))

theorem even_iff (j : ℕ) (A B : ℕ → Prop) :
    (∃ k, (j+j=k+k ∧ A k) ∨ (j+j=k+k+1 ∧ B k)) ↔ A j := by
  constructor
  · rintro ⟨k,⟨h,t⟩|⟨h,_⟩⟩
    · rwa [show j = k by omega]
    omega
  exact fun t => ⟨j,.inl ⟨rfl,t⟩⟩
theorem odd_iff (j : ℕ) (A B : ℕ → Prop) :
    (∃ k, (j+j+1=k+k ∧ A k) ∨ (j+j+1=k+k+1 ∧ B k)) ↔ B j := by
  constructor
  · rintro ⟨k,⟨h,_⟩|⟨h,t⟩⟩
    · omega
    rwa [show j = k by omega]
  exact fun t => ⟨j,.inr ⟨rfl,t⟩⟩

theorem subdivide {Θ Ψ : Record → Record} (ht : Operator Θ) (hp : Operator Ψ)
    {P N : Predicate} (p : Test P) (n : Test N) :
    ∃ D, Test D ∧ ∀ X, Good Θ Ψ X → ∀ i,
      Mesh (P X i) (N X i) (fun s l k => D X (mark s i l k)) := by
  apply diagonal
  intro U u
  obtain ⟨L,R,l,r,h⟩ := insert_at ht hp (u.sub right_num) (u.sub left_num)
  refine ⟨_,step_test p n u l r,fun e z X g i => ?_⟩
  have a (s j : ℕ) := z X (mark s i 0 j)
  have b (s d j : ℕ) := z X (mark s i (d+1) (j+j))
  have c (s d j : ℕ) := z X (mark s i (d+1) (j+j+1))
  simp only [refineStep,level,axis,point,slot,midCode,evenCode,mark,loc,Nat.unpair_pair,
    Nat.add_sub_cancel,ne_eq,not_true_eq_false,Nat.succ_ne_zero,not_false_eq_true,
    false_and,true_and,or_false,false_or,even_iff,odd_iff] at a b c
  refine ⟨a,b,fun d j t => ?_⟩
  have q := h X g (Nat.pair e (loc i d j))
  simp only [rightCode,leftCode,mark,loc,Nat.unpair_pair] at q
  simp only [mark,loc] at t ⊢
  rw [c,c]
  simpa using q t
end
end RR.Separation
