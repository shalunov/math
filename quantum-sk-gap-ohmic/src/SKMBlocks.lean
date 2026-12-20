module
public import SKConditionalBranch

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK


variable {m n k l : ℕ} {E H : Type} [DecidableEq E] [DecidableEq H]
variable {d q L t : ℝ}

def copies (c : Fin m → E) (a : E) := (Finset.univ.filter (fun i => c i = a)).card

def used (c : Fin m → E) := Finset.univ.image c

def blocks (c : Fin m → E) (M : E → ℕ → ℝ) :=
  ∏ a ∈ used c, M a (copies c a)

def pinBlock (c : Fin m → E) (M D : E → ℕ → ℝ) (i : Fin m) :=
  blocks c (fun a => if a = c i then D a else M a)

theorem copy_mem (c : Fin m → E) (i : Fin m) : c i ∈ used c :=
  mem_image_of_mem c (mem_univ _)

theorem copies_pos (c : Fin m → E) {a : E} (h : a ∈ used c) : 0 < copies c a := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  exact card_pos.mpr ⟨i,by simp⟩

theorem block_one_out (c : Fin m → E) (M D : E → ℕ → ℝ) (i : Fin m) :
    pinBlock c M D i =
    (∏ a ∈ (used c).erase (c i), M a (copies c a)) * D (c i) (copies c (c i)) := by
  unfold pinBlock blocks
  rw [← prod_erase_mul _ _ (copy_mem c i)]
  simp only [if_true]
  exact congrArg (· * _) (prod_congr rfl fun a h => by rw [if_neg (mem_erase.mp h).1])

theorem block_total (c : Fin m → E) : ∑ a ∈ used c, copies c a = m := by
  rw [show (∑ a ∈ used c, copies c a) =
    (Finset.univ.filter (fun i => c i ∈ used c)).card from sum_card_fiberwise_eq_card_filter ..]
  simp [copy_mem]

theorem block_powers (c : Fin m → E) (F : E → ℝ) :
    blocks c (fun a r => F a ^ r) = ∏ i, F (c i) := by
  apply prod_image' (fun i => F (c i))
  intro i _
  simp only [copies]
  rw [← prod_const]
  exact prod_congr rfl fun j h => by rw [(mem_filter.mp h).2]

theorem block_norm (c : Fin m → E) {M : E → ℕ → ℝ}
    (h : ∀ a r, 0 < r → |M a r| ≤ q^r) : |blocks c M| ≤ q^m := by
  unfold blocks
  rw [Finset.abs_prod,← prod_pow_eq_pow_sum (used c) (copies c) q |>.trans (congrArg (q ^ ·) (block_total c))]
  exact prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun a ha => h _ _ (copies_pos c ha))

theorem block_derivative (c : Fin m → E) (M : ℝ → E → ℕ → ℝ) (A B : E → ℕ → ℝ)
    (h : ∀ a r, 0 < r → HasDerivAt (fun s => M s a r) (r * (A a r - B a r)) t) :
    HasDerivAt (fun s => blocks c (M s))
      (∑ i, (pinBlock c (M t) A i - pinBlock c (M t) B i)) t := by
  have e := HasDerivAt.fun_finsetProd (u:=used c) (f:=fun a s => M s a (copies c a))
    (fun a ha => h a _ (copies_pos c ha))
  simp only [smul_eq_mul] at e
  refine e.congr_deriv ?_
  apply Finset.sum_image'
  intro i _
  simp_rw [block_one_out]
  let f := fun a => ∏ b ∈ (used c).erase a, M t b (copies c b)
  change f (c i) * _ = ∑ j ∈ _ , (f (c j) * _ - f (c j) * _)
  rw [← Finset.sum_congr (s₁:=Finset.univ.filter fun j => c j = c i) rfl
    (f:=fun _ => f (c i) * A (c i) (copies c (c i)) - f (c i) * B (c i) (copies c (c i)))
    (g:=fun j => f (c j) * A (c j) (copies c (c j)) - f (c j) * B (c j) (copies c (c j)))
    (fun j hj => by rw [(mem_filter.mp hj).2]),sum_const,nsmul_eq_mul]
  unfold copies
  ring

-- REPORTS
end SK
end
end
#check SK.copy_mem
#print axioms SK.copy_mem
#check SK.copies_pos
#print axioms SK.copies_pos
#check SK.block_one_out
#print axioms SK.block_one_out
#check SK.block_total
#print axioms SK.block_total
#check SK.block_powers
#print axioms SK.block_powers
#check SK.block_norm
#print axioms SK.block_norm
#check SK.block_derivative
#print axioms SK.block_derivative
