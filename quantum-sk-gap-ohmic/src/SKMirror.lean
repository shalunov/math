module
public import SKRealization

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ}

open Matrix
variable (d : Cube n → ℝ) (Γ β : ℝ)

theorem marked_left (x u y : ℝ) (m : Plan n) :
    propM d Γ x u * markedM d Γ y u m = markedM d Γ y x m := by
  cases m with
  | nil => exact propM_join ..
  | cons a m => rw [markedM,markedM,←mul_assoc,propM_join]

theorem marked_split (x u y : ℝ) (m r : Plan n) :
    markedM d Γ y x (m++r) = markedM d Γ u x m * markedM d Γ y u r := by
  induction m generalizing x with
  | nil => rw [List.nil_append,markedM,marked_left]
  | cons a m ih => rw [List.cons_append,markedM,markedM,ih,mul_assoc,mul_assoc]

theorem order_split (x u y : ℝ) {m r : Plan n} (a : ordered u x m) (b : ordered y u r) :
    ordered y x (m++r) := by
  induction m generalizing x with
  | nil =>
    rw [List.nil_append]
    cases r with
    | nil => exact le_trans (show x ≤ u from a) b
    | cons p l => exact ⟨le_trans (show x ≤ u from a) b.1,b.2⟩
  | cons p m ih => exact ⟨a.1,ih p.1 a.2⟩

noncomputable def mirror (β : ℝ) : Plan n → Plan n
  | [] => []
  | (t,f)::m => mirror β m ++ [(β-t,fun i => star (f i))]

theorem mirror_order {x y : ℝ} {m : Plan n} (a : ordered y x m) :
    ordered (β-x) (β-y) (mirror β m) := by
  induction m generalizing x with
  | nil => exact sub_le_sub_left a _
  | cons p m ih =>
    rw [mirror]
    refine order_split _ (β-p.1) _ (ih a.2) ?_
    exact ⟨le_rfl,sub_le_sub_left a.1 _⟩

theorem mirror_prop (x y : ℝ) : propM d Γ (β-y) (β-x) = star (propM d Γ x y) := by
  have e : star (ham d Γ) = ham d Γ := Micro.hermitian d Γ
  rw [propM,propM,NormedSpace.star_exp,star_smul,star_trivial,e,show β-y-(β-x) = x-y by ring]

theorem mirror_matrix (x y : ℝ) (m : Plan n) :
    markedM d Γ (β-x) (β-y) (mirror β m) = star (markedM d Γ y x m) := by
  induction m generalizing x with
  | nil => exact mirror_prop ..
  | cons p m ih =>
    rw [mirror,marked_split d Γ _ (β-p.1),ih,markedM,propM_same,one_mul,
      markedM,mirror_prop,markedM,star_mul,star_mul,mul_assoc]
    congr 2
    ext i j
    by_cases h : i = j
    · subst i;simp
    simp [diagonal_apply_ne _ h,diagonal_apply_ne _ (Ne.symm h)]

theorem observe_append (f : ℝ → Cube n) (m r : Plan n) :
    observe f (m++r) = observe f m * observe f r := by
  induction m with
  | nil => simp [observe]
  | cons p m ih => rw [List.cons_append,observe,observe,ih,mul_assoc]

theorem observe_mirror (f : ℝ → Cube n) (m : Plan n) :
    observe f (mirror β m) = star (observe (fun t => f (β-t)) m) := by
  induction m with
  | nil => simp [mirror,observe]
  | cons p m ih => rw [mirror,observe_append,ih,observe,observe,mul_one,observe,star_mul]

-- REPORTS
end SK
end
end
#check SK.marked_left
#print axioms SK.marked_left
#check SK.marked_split
#print axioms SK.marked_split
#check SK.order_split
#print axioms SK.order_split
#check SK.mirror_order
#print axioms SK.mirror_order
#check SK.mirror_prop
#print axioms SK.mirror_prop
#check SK.mirror_matrix
#print axioms SK.mirror_matrix
#check SK.observe_append
#print axioms SK.observe_append
#check SK.observe_mirror
#print axioms SK.observe_mirror
