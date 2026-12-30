import FirstJump.Transfer.Comparison

namespace FirstJump.Transfer
open Set MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
variable {a x : ℕ → ℝ} {α β c : ℝ}

theorem interp_limit (ha : Approx a α) (g : Grid x a β c) :
    Tendsto (interp x a) (𝓝[<] β) (𝓝 α) := by
  have hb : 0 < β := g.start ▸ g.below 0
  apply tendsto_order.2
  constructor
  · intro u hu
    have p : β - (α-u)/c < β := sub_lt_self _ (div_pos (sub_pos.mpr hu) g.pos)
    filter_upwards [Ioo_mem_nhdsLT hb,Ioo_mem_nhdsLT p] with q hq h
    have e := (endpoint ha g ⟨hq.1.le,hq.2⟩).2
    have t := (lt_div_iff₀ g.pos).mp (show β-q < (α-u)/c by linarith [h.1])
    linarith
  · intro u hu
    filter_upwards [Ioo_mem_nhdsLT hb] with q hq
    exact (endpoint ha g ⟨hq.1.le,hq.2⟩).1.trans hu

theorem interp_mono (ha : Approx a α) (g : Grid x a β c) :
    MonotoneOn (interp x a) (Ico 0 β) := fun _ hs _ ht h => (ordered ha g hs ht h).1

theorem interp_lipschitz (ha : Approx a α) (g : Grid x a β c) :
    LipschitzOnWith c.toNNReal (interp x a) (Ico 0 β) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro q hq t ht
  rw [Real.toNNReal_of_nonneg g.pos.le,Real.dist_eq,Real.dist_eq]
  rcases le_total q t with h|h
  · obtain ⟨u,w⟩ := ordered ha g hq ht h
    rwa [abs_sub_comm, abs_sub_comm q, abs_of_nonneg (sub_nonneg.mpr u),
      abs_of_nonneg (sub_nonneg.mpr h)]
  · obtain ⟨u,w⟩ := ordered ha g ht hq h
    rwa [abs_of_nonneg (sub_nonneg.mpr u),abs_of_nonneg (sub_nonneg.mpr h)]

/-- A redundant coding of all nonnegative rationals. -/
def rat (i : ℕ) : ℝ := (i.unpair.1 : ℝ) / (i.unpair.2 + 1 : ℝ)

theorem rat_nonneg (i : ℕ) : 0 ≤ rat i := by unfold rat; positivity

theorem rat_dense {u w : ℝ} (hu : 0 ≤ u) (h : u < w) :
    ∃ i : ℕ, u < rat i ∧ rat i < w := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1 / (w-u))
  have ha := (div_lt_iff₀ (sub_pos.mpr h)).mp hn
  let d := (n : ℝ) + 1
  have pd : 0 < d := by unfold d; positivity
  refine ⟨Nat.pair (⌊u*d⌋₊+1) n,?_⟩
  simp only [rat,Nat.unpair_pair,Nat.cast_add,Nat.cast_one]
  refine ⟨(lt_div_iff₀ pd).mpr (Nat.lt_floor_add_one _),(div_lt_iff₀ pd).mpr ?_⟩
  have t := Nat.floor_le (mul_nonneg hu pd.le)
  unfold d at *
  linarith

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {v : Ω → ℝ}
  {E F : Set Ω}

/-- Strict local comparison, made directly on the source tape space.
The scalar interior lemma identifies this with the ordinary length test. -/
def qualifies (μ : Measure Ω) (v : Ω → ℝ) (E : Set Ω) (β : ℝ) (q t : ℝ) :=
  q < t ∧ t ≤ 1 ∧ q < β ∧
    ENNReal.ofReal (t - q) < 2 * μ (E ∩ v ⁻¹' Ioo q t)

def move (μ : Measure Ω) (v : Ω → ℝ) (E : Set Ω) (x a : ℕ → ℝ) (β c : ℝ) : Set ℝ :=
  {z | ∃ i j, qualifies μ v E β (rat i) (rat j) ∧
    z ∈ Ioo (interp x a (rat i)) (interp x a (rat i) + c * (rat j - rat i))}

theorem move_open : IsOpen (move μ v E x a β c) := by
  refine isOpen_iff_forall_mem_open.mpr ?_
  rintro z ⟨i,j,h,hz⟩
  exact ⟨_,fun _ h' => ⟨i,j,h,h'⟩,isOpen_Ioo,hz⟩

theorem move_mono (h : μ (E \ F) = 0) :
    move μ v E x a β c ⊆ move μ v F x a β c := by
  rintro z ⟨i,j,⟨l,u,b,w⟩,hz⟩
  refine ⟨i,j,⟨l,u,b,w.trans_le (mul_le_mul_right (measure_mono_ae ?_) _)⟩,hz⟩
  filter_upwards [ae_le_set.mpr h] with y hy
  exact fun p => ⟨hy p.1,p.2⟩

theorem move_cost (hv : Measurable v) (ha : Approx a α) (g : Grid x a β c) (E : Set Ω) :
    volume (move μ v E x a β c) ≤ 6 * ENNReal.ofReal c * μ E := by
  let I := {p : ℕ × ℕ // qualifies μ v E β (rat p.1) (rat p.2)}
  let l : I → ℝ := fun p => rat p.val.1
  let r : I → ℝ := fun p => rat p.val.2
  let h : I → ℝ := fun p => interp x a (l p)
  have ho : Ordered c l h := fun i j hij => ordered ha g
    ⟨rat_nonneg _,i.property.2.2.1⟩ ⟨rat_nonneg _,j.property.2.2.1⟩ hij
  have sub : move μ v E x a β c ⊆ ⋃ i, out c l r h i := by
    rintro z ⟨i,j,t,hz⟩
    exact mem_iUnion.mpr ⟨⟨(i,j),t⟩,hz⟩
  exact (measure_mono sub).trans (greedy (r:=r) hv g.pos.le ho
    (fun i => i.property.1) E (μ:=μ) (fun i => i.property.2.2.2.le))

theorem move_hit (ha : Approx a α) (g : Grid x a β c)
    {l r : ℝ} (hl : 0 ≤ l) (hu : r ≤ 1) (hb : β ∈ Ioo l r)
    (he : v ⁻¹' Ioo l r ⊆ E)
    (law : ∀ q t, 0 ≤ q → t ≤ 1 → μ (v ⁻¹' Ioo q t) = ENNReal.ofReal (t - q)) :
    α ∈ move μ v E x a β c := by
  obtain ⟨i,li,ib⟩ := rat_dense hl hb.1
  obtain ⟨j,bj,jr⟩ := rat_dense (hl.trans hb.1.le) hb.2
  obtain ⟨low,high⟩ := endpoint ha g ⟨rat_nonneg i,ib⟩
  have sub : v ⁻¹' Ioo (rat i) (rat j) ⊆ E :=
    (preimage_mono (Ioo_subset_Ioo li.le jr.le)).trans he
  refine ⟨i,j,⟨ib.trans bj,jr.le.trans hu,ib,?_⟩,low,?_⟩
  · rw [inter_eq_self_of_subset_right sub,law _ _ (rat_nonneg i) (jr.le.trans hu),two_mul]
    have hpos := ENNReal.ofReal_pos.mpr (sub_pos.mpr (ib.trans bj))
    exact ENNReal.lt_add_right (ENNReal.ofReal_ne_top) hpos.ne'
  · linarith [mul_lt_mul_of_pos_left bj g.pos]

/-- Use one extra power in the level number, since the monograph indexes
from zero and assigns level n the budget 2^(-(n+1)). -/
theorem shift_cost (k n : ℕ) :
    6 * ENNReal.ofReal ((2:ℝ)^k) * ((2:ℝ≥0∞)⁻¹)^(n+k+3+1) ≤
      ((2:ℝ≥0∞)⁻¹)^(n+1) := by
  rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat,
    show n+k+3+1=n+1+(k+3) by omega, pow_add, pow_add _ k,
    ← ENNReal.inv_pow, ← ENNReal.inv_pow, ← ENNReal.inv_pow]
  calc
    _ = (6 * (2^k * ((2:ℝ≥0∞)^k)⁻¹) * ((2:ℝ≥0∞)^3)⁻¹) * ((2:ℝ≥0∞)^(n+1))⁻¹ := by ring
    _ ≤ _ := by
      rw [ENNReal.mul_inv_cancel (by positivity) (by finiteness),mul_one]
      apply mul_le_of_le_one_left'
      apply le_trans (mul_le_mul_left (show (6:ℝ≥0∞) ≤ 2^3 by norm_num) _)
      rw [ENNReal.mul_inv_cancel (by norm_num) (by finiteness)]

end
end FirstJump.Transfer
