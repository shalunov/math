module
public import SKMRename

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK


variable {m n k l : ℕ} {E H : Type} [DecidableEq E] [DecidableEq H]
variable {d q L t : ℝ}

def beforeKey (c : Fin (m+1) → E) (i : Fin m) := c i.castSucc

theorem before_used (c : Fin (m+1) → E) :
    used c = insert (c (Fin.last m)) (used (beforeKey c)) := by
  apply Finset.ext
  intro y
  simp only [used,Finset.mem_insert,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨i,rfl⟩
    cases i using Fin.lastCases with
    | last => exact Or.inl rfl
    | cast i => exact Or.inr ⟨i,rfl⟩
  rintro (rfl|⟨i,rfl⟩)
  · exact ⟨_,rfl⟩
  exact ⟨_,rfl⟩

theorem before_count (c : Fin (m+1) → E) (a : E) :
    copies c a = copies (beforeKey c) a + if c (Fin.last m) = a then 1 else 0 := by
  simp only [copies,Finset.card_filter,Fin.sum_univ_castSucc (n:=m),beforeKey]
  simp
  congr 1


def downCell (D : E → ℕ → ℝ) (a : E) (r : ℕ) := D a (r-1)
def shareCell (D : E → ℕ → ℝ) (a : E) (r : ℕ) := D a r / r
def paidCell (d : ℝ) (D : E → ℕ → ℝ) (a : E) (r : ℕ) := (r-d) * shareCell D a r

theorem fresh_pin (c : Fin (m+1) → E) (M D : E → ℕ → ℝ) (h : ∀ a, D a 0 = 0) :
    pinBlock c M (downCell D) (Fin.last m) =
      ∑ i : Fin m, if beforeKey c i = c (Fin.last m)
        then pinBlock (beforeKey c) M (shareCell D) i else 0 := by
  let b := beforeKey c
  let a := c (Fin.last m)
  rw [block_one_out,before_count,if_pos rfl,downCell,Nat.add_sub_cancel,← Finset.sum_filter]
  by_cases e : a ∈ used b
  · have u : used c = used b := (before_used c).trans (insert_eq_of_mem e)
    have y : (∏ v ∈ (used c).erase a, M v (copies c v)) =
        ∏ v ∈ (used b).erase a, M v (copies b v) := by
      rw [u]
      exact prod_congr rfl fun v hv => by rw [before_count,if_neg (Ne.symm (mem_erase.mp hv).1),add_zero]
    let W := ∏ v ∈ (used b).erase a, M v (copies b v)
    rw [y]
    refine Eq.trans ?_ (Finset.sum_congr (s₁:=Finset.univ.filter fun i => b i = a) rfl
      (f:=fun _ => W * shareCell D a (copies b a))
      (g:=fun i => pinBlock b M (shareCell D) i)
      (fun i hi => by rw [block_one_out,show b i = a from (mem_filter.mp hi).2]))
    rw [sum_const,nsmul_eq_mul,shareCell]
    change W * D a (copies b a) = (copies b a : ℝ) * _
    have z : (copies b a : ℝ) ≠ 0 := (Nat.cast_pos.mpr (copies_pos b e)).ne'
    field_simp
  have w : (Finset.univ.filter fun i => b i = a) = ∅ :=
    filter_eq_empty_iff.mpr fun i _ l => e (l ▸ copy_mem b i)
  rw [show copies (beforeKey c) a = 0 by change copies b a = _;rw [copies,w,Finset.card_empty],h,mul_zero,
    w,Finset.sum_empty]

-- REPORTS
end SK
end
end
#check SK.before_used
#print axioms SK.before_used
#check SK.before_count
#print axioms SK.before_count
#check SK.fresh_pin
#print axioms SK.fresh_pin
