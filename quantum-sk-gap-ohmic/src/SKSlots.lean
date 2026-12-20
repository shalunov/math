module
public import SKQuotient

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator
namespace SK

variable {n : ℕ}
variable {k : ℕ} {b l m C D : ℝ} {f g : Bonds n → ℂ}

theorem slots_add (hf : Slots b k l C f) (hg : Slots b k l D g) :
    Slots b k l (C+D) (fun J => f J + g J) := by
  induction k generalizing l C D f g with
  | zero =>
    rw [Slots]
    exact fun J => (norm_add_le _ _).trans (add_le_add (slots_cap hf J) (slots_cap hg J))
  | succ k ih =>
    rw [Slots] at hf hg ⊢
    refine ⟨fun J => (norm_add_le _ _).trans (add_le_add (hf.1 J) (hg.1 J)),fun e => ?_⟩
    obtain ⟨f',df,bf⟩ := hf.2 e
    obtain ⟨g',dg,bg⟩ := hg.2 e
    refine ⟨fun J => f' J + g' J,fun J => (df J).add (dg J),?_⟩
    rw [mul_add];exact ih bf bg

theorem slots_sub (hf : Slots b k l C f) (hg : Slots b k l D g) :
    Slots b k l (C+D) (fun J => f J - g J) := by
  induction k generalizing l C D f g with
  | zero =>
    rw [Slots]
    exact fun J => (norm_sub_le _ _).trans (add_le_add (slots_cap hf J) (slots_cap hg J))
  | succ k ih =>
    rw [Slots] at hf hg ⊢
    refine ⟨fun J => (norm_sub_le _ _).trans (add_le_add (hf.1 J) (hg.1 J)),fun e => ?_⟩
    obtain ⟨f',df,bf⟩ := hf.2 e
    obtain ⟨g',dg,bg⟩ := hg.2 e
    refine ⟨fun J => f' J - g' J,fun J => (df J).sub (dg J),?_⟩
    rw [mul_add];exact ih bf bg

theorem slots_mul (hf : Slots b k l C f) (hg : Slots b k m D g) :
    Slots b k (l+m) (C*D) (fun J => f J * g J) := by
  induction k generalizing l m C D f g with
  | zero =>
    rw [Slots]
    intro J
    rw [norm_mul]
    exact mul_le_mul (slots_cap hf J) (slots_cap hg J) (norm_nonneg _)
      ((norm_nonneg _).trans (slots_cap hf J))
  | succ k ih =>
    have hf0 := slots_reduce hf
    have hg0 := slots_reduce hg
    rw [Slots] at hf hg ⊢
    refine ⟨slots_cap (ih hf0 hg0),fun e => ?_⟩
    obtain ⟨f',df,bf⟩ := hf.2 e
    obtain ⟨g',dg,bg⟩ := hg.2 e
    refine ⟨fun J => f' J * g J + f J * g' J,fun J => ?_,?_⟩
    · simpa only [shift_zero] using! (df J).mul (dg J)
    · have q := ih bf hg0
      have r := ih hf0 bg
      rw [show l+1+m = l+m+1 by ring] at q
      rw [show l+(m+1) = l+m+1 by ring] at r
      rw [show b*(l+m)*(C*D) = b*l*C*D+C*(b*m*D) by ring]
      exact slots_add q r

theorem block_slots {Γ β : ℝ} (hg : 0 ≤ Γ) (hb : 0 ≤ β) (k : ℕ) {A : Mat (Cube n)}
    (ha : monUnit A) (es : List (Pair n)) :
    Slots (2 * slotCost n β) k 1 (slotCost n β ^ es.length) (block Γ β A es) := by
  have h := slot_nn n hb
  induction k generalizing A es with
  | zero => rw [Slots];exact block_bound hg hb ha es
  | succ k ih =>
    rw [Slots]
    refine ⟨block_bound hg hb ha es,fun e => ⟨_,block_deriv hg hb A es e,?_⟩⟩
    have q := slots_relax (m := 1+1) (D := slotCost n β ^ (e::es).length)
      (by positivity) (by norm_num) (by norm_num) (by positivity) le_rfl (ih ha (e::es))
    have r := slots_mul (ih ha es) (ih mon_one [e])
    rw [show 2*slotCost n β*1*slotCost n β^es.length =
      slotCost n β ^ (e::es).length + slotCost n β ^ es.length * slotCost n β ^ [e].length by
      simp only [List.length_cons,List.length_nil,pow_succ,pow_zero];ring]
    exact slots_sub q r

-- REPORTS
end SK
end
end
#check SK.slots_add
#print axioms SK.slots_add
#check SK.slots_sub
#print axioms SK.slots_sub
#check SK.slots_mul
#print axioms SK.slots_mul
#check SK.block_slots
#print axioms SK.block_slots
