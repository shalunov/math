import RR.Brackets
import RR.Recovery
open RR.Transport RR.Enum RR.Cube RR.Slice
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.InvariantChoice.FiniteSlices
open scoped Classical
namespace RR.Separation
noncomputable section

def grid (D : Predicate) (X : Record) (i s n j : ℕ) := D X (mark s i n j)
def location (D : Predicate) (X : Record) : Cube.Point := fun i => Mesh.value (grid D X i)

def cutQuery (D : Predicate) (X : Record) (k : ℕ) :=
  (Cube.side k = 0 ∧ ∃ n j, Mesh.low (grid D X (ii k)) n j ∧
    uu k * 2^n < dd k * j + vv k * 2^n) ∨
  (Cube.side k ≠ 0 ∧ ∃ n j, Mesh.high (grid D X (ii k)) n j ∧
    dd k * j + vv k * 2^n < uu k * 2^n)

theorem cutQuery_test {D : Predicate} (u : Test D) : Test (cutQuery D) := by
  have c : Dec (fun k => Cube.side k = 0) := fun _ =>
    Check.eq (projR (projR (projR .right))) (.const 0)
  have left : Num (fun t => uu t.unpair.1.unpair.1 * 2^t.unpair.1.unpair.2) := fun _ =>
    product (projL (projR (projR (projL .left)))) (twoPow (projR .left))
  have right : Num (fun t => dd t.unpair.1.unpair.1 * t.unpair.2 +
      vv t.unpair.1.unpair.1 * 2^t.unpair.1.unpair.2) := fun _ =>
    .sum (product (projL (projR (projL .left))) .right)
      (product (projL (projR (projR (projR (projL .left))))) (twoPow (projR .left)))
  have loc_num (s : ℕ) : Num (fun t => mark s (ii t.unpair.1.unpair.1)
      t.unpair.1.unpair.2 t.unpair.2) := fun _ =>
    .pair (.const s) (.pair (projL (projL .left)) (.pair (projR .left) .right))
  have a : Test (fun _ (t : ℕ) => t.unpair.2 ≤ 2^t.unpair.1.unpair.2) := by
    apply Test.congr (test_check (p:=fun t => ¬ 2^t.unpair.1.unpair.2 < t.unpair.2)
      fun _ => (Check.lt (twoPow (projR .left)) .right).not)
    simp
  unfold cutQuery Mesh.low Mesh.high grid
  apply Test.or
  · apply Test.and (test_check c)
    apply test_ex
    apply test_ex
    exact (a.and ((test_check (fun _ => Check.eq .right (.const 0))).or
      (u.sub (loc_num 1)))).and (test_check fun O => Check.lt (left O) (right O))
  apply Test.and (test_check fun O => (c O).not)
  apply test_ex
  apply test_ex
  exact (a.and ((test_check (fun _ => Check.eq .right (twoPow (projR .left)))).or
    (u.sub (loc_num 0)))).and (test_check fun O => Check.lt (right O) (left O))

theorem cutQuery_exact {D : Predicate} {X : Record} {P N : ℕ → Prop}
    (g : ∀ i, Mesh (P i) (N i) (grid D X i)) (b : ∀ i, P i ∨ N i) (k : ℕ) :
    cutQuery D X k ↔ k ∈ cuts (location D X) := by
  simp only [cutQuery,cuts,Set.mem_ofPred_eq,Cube.gap,location,
    ← Mesh.lower_iff (g (ii k)) (b (ii k)),← Mesh.upper_iff (g (ii k)) (b (ii k))]
  by_cases t : Cube.side k = 0 <;> simp [t,sub_pos]

def recover (A : Record) (k : ℕ) := ∃ j, Cube.code (Nat.pair k j) 2 1 0 1 ∈ A
theorem recover_test : Test recover := by
  unfold recover
  apply test_ex
  exact test_mem fun _ =>
    .pair (.pair .left .right) (.pair (.const 2) (.pair (.const 1) (.pair (.const 0) (.const 1))))

theorem recover_iff (z : Point) (k : ℕ) : recover (cuts z) k ↔
    ∃ j, (z (Nat.pair k j)).val < 1/2 := by
  simp only [recover,bound_high]
  apply exists_congr
  intro i
  push_cast
  constructor <;> intro h <;> linarith

/-- The same two enumeration operators work on the entire good class. -/
theorem uniform_points {Θ Ψ : Record → Record} (ht : Operator Θ) (hp : Operator Ψ) :
    ∃ (z : Record → Point) (F : Record → Record), Operator F ∧
      ∀ X, Good Θ Ψ X → F X = cuts (z X) ∧ {k | recover (cuts (z X)) k} = X := by
  obtain ⟨U,V,_,v,e⟩ := separate ht hp (test_mem (f:=id) fun _ => .id)
  let P := fun (X : Record) (i : ℕ) => i.unpair.1 ∈ X
  obtain ⟨D,u,r⟩ := subdivide ht hp (P:=P) (test_mem fun _ => .left) v
  refine ⟨location D,_,cutQuery_test u,fun X h => ?_⟩
  have b (i : ℕ) : P X i ∨ V X i := by
    apply or_iff_not_imp_left.mpr
    intro y
    have t := (e X h i.unpair.1).2.2 y i.unpair.2
    rwa [Nat.pair_unpair] at t
  have g (i : ℕ) : Mesh (P X i) (V X i) (grid D X i) := r X h i
  refine ⟨Set.ext (cutQuery_exact g b),?_⟩
  ext k
  rw [Set.mem_ofPred_eq,recover_iff]
  constructor
  · rintro ⟨j,w⟩
    by_contra p
    have a : ¬P X (Nat.pair k j) := by simpa [P] using p
    exact not_lt_of_ge (Mesh.outside (g _) (b _) a) w
  intro p
  obtain ⟨j,l⟩ := (e X h k).1.mp p
  exact ⟨j,Mesh.inside (g _) (b _) ((e X h k).2.1 j l)⟩

theorem point_of_good {Θ Ψ : Record → Record} (ht : Operator Θ) (hp : Operator Ψ)
    {E : Record} (h : Good Θ Ψ E) :
    ∃ z : Point, Reduces E (cuts z) ∧ Reduces (cuts z) E := by
  obtain ⟨z,F,t,g⟩ := uniform_points ht hp
  exact ⟨z E,⟨_,recover_test,(g E h).2⟩,F,t,(g E h).1⟩
end
end RR.Separation
