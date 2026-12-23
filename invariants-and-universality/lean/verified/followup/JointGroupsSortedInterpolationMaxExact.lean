module
public import JointGroupsSortedInterpolationUpperExact

@[expose] public section
open scoped Cardinal Classical
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

theorem joint_sorted_pure_finite_one {I : Type u} (J : ExceptionIdeal I)
    (P : I → SortedOperationSignature.{u}) [∀ i, Countable (P i).sorts] [∀ i, Countable (P i).Sym]
    {a b : I → Cardinal.{u}} (hb : ∀ i, ℵ₀ ≤ b i) {q : Cardinal.{u}} (hq : q < ℵ₀) :
    JointSortedPureCover J P a b q → JointSortedPureCover J P a b 1 := by
  rintro ⟨F,hF,h⟩
  let G (i : I) : SortedAddCode (P i) (b i) :=
    if hi : Nonempty (P i).sorts then
      letI : Nonempty (P i).sorts := hi
      poolSortedPureHost (fun x : F => x.val i) (hb i) (hF.trans ((hq.le).trans (hb i)))
    else
      letI : IsEmpty (P i).sorts := not_nonempty_iff.mp hi
      emptySortedAddCode (P i) (b i)
  refine ⟨{G},(Cardinal.mk_singleton G).le,fun A => ?_⟩
  obtain ⟨H,hH,hAH⟩ := h A
  refine ⟨G,rfl,outside_mono J (fun i hi => ?_) hAH⟩
  by_cases Hn : Nonempty (P i).sorts
  · simp only [G,dite_eq_left Hn]
    exact (poolSortedPureHost_receives (fun x : F => x.val i) (hb i) _ ⟨H,hH⟩).comp hi
  · simp only [G,dite_eq_right Hn]
    let : IsEmpty (P i).sorts := not_nonempty_iff.mp Hn
    exact emptySortedAddCode_receives (A i)

theorem joint_interpolation_max_upper {I : Type u} (J : ExceptionIdeal I)
    (P : I → SortedOperationSignature.{u}) [∀ i, Countable (P i).sorts] [∀ i, Countable (P i).Sym]
    {a b : I → Cardinal.{u}} (ha : ∀ i, ℵ₀ ≤ a i) (hab : ∀ i, a i ≤ b i)
    {p q : Cardinal.{u}} (h : JointSortedSetCover J P a b p)
    (hL : SetCover J (fun i => (b i ^ ℵ₀).ord.ToType) a b q) :
    JointSortedPureCover J P a b (max p q) := by
  have hP := joint_interpolation_product_upper J P ha hab h hL
  by_cases hmax : ℵ₀ ≤ max p q
  · exact cofinalAt_budget_mono ((mul_le_mul' (le_max_left p q) (le_max_right p q)).trans_eq
      (Cardinal.mul_eq_self hmax)) hP
  · have hpq : p*q < ℵ₀ := Cardinal.mul_lt_aleph0
      ((le_max_left p q).trans_lt (lt_of_not_ge hmax)) ((le_max_right p q).trans_lt (lt_of_not_ge hmax))
    have h1 := joint_sorted_pure_finite_one J P (fun i => (ha i).trans (hab i)) hpq hP
    have hq : 1 ≤ q := cofinalAt_one_le (fun i => (⟨∅,by simp⟩ : SmallSubset ((b i ^ ℵ₀).ord.ToType) (a i))) hL
    exact cofinalAt_budget_mono (hq.trans (le_max_right p q)) h1

#print axioms joint_interpolation_max_upper
end
end IU.Root.Ch17.JointGroups
