module
public import Quantize
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count.HP

variable {p r : ℕ} {ι : Type}

def BoundedChart (r : ℕ) (f : Space p → ι → ℝ) :=
  ∃ D : ι → Index p → Space p → ℝ, (∀ j, Coherent r (D j)) ∧
    (∀ j x, D j 0 x = f x j) ∧
    (∀ j a, (∀ i, a i ≤ r) → ∀ x, cube x → |D j a x| ≤ 1)

variable [Fintype ι]

theorem linear_jet {D : ι → Index p → Space p → ℝ} (h : ∀ j, Coherent r (D j))
    (L : ℕ) (c : ι → ℤ) :
    Coherent r (fun a x => dot L c (fun j => D j a x)) := by
  intro a ha x y hx hy t ht
  have hd := HasDerivAt.fun_sum (u := Finset.univ)
    (fun j _ => (h j a ha x y hx hy t ht).const_mul ((L:ℝ) * (c j:ℝ)))
  unfold dot
  convert hd using 1
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem int_floor_zero {z : ℤ} (h : |(z : ℝ)| < 1) : z = 0 := by
  have : |z| < (1 : ℤ) := by exact_mod_cast h
  rw [abs_lt] at this
  omega

def integral (H : ℕ) (v : ι → ℝ) := ∀ j, ∃ z : ℤ, (H:ℝ)*v j = z

theorem exact_cut {N H : ℕ} (hH : 0 < H)
    {v : ι → ℝ} (hint : integral H v) {c : ι → ℤ}
    (hs : |dot (N*H) c v| < N) : (∑ j, (c j:ℝ) * v j) = 0 := by
  choose z hz using hint
  have h : (H:ℝ)*(∑ j, (c j:ℝ) * v j) = ((∑ j, c j * z j : ℤ) : ℝ) := by
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← hz]
    ring
  have e : dot (N*H) c v = (N:ℝ)*((∑ j, c j * z j : ℤ) : ℝ) := by
    rw [← h,Finset.mul_sum,Finset.mul_sum]
    unfold dot
    push_cast
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at hs
  have hh : (∑ j, c j * z j : ℤ) = 0 := by
    apply int_floor_zero
    exact lt_of_mul_lt_mul_left (by simpa only [mul_one] using hs) (Nat.cast_nonneg N)
  rw [hh,Int.cast_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (by positivity)

/-- A single cut works on the whole small box. There is no bound on the
number of points in the box, and nothing is assumed about output labels. -/
theorem chart_cut {f : Space p → ι → ℝ} (hf : BoundedChart r f)
    (hdim : 3*r^p < Fintype.card ι) {N H : ℕ}
    (hn : loss p r * (1 + Fintype.card ι) < N)
    (hl : 2*Fintype.card ι + 1 ≤ N) (hH : 0 < H)
    (he : (N*H)^2 = N^r) {x : Space p} (hx : cube x) :
    ∃ c : ι → ℤ, c ≠ 0 ∧ ∀ y, cube y → near (N:ℝ)⁻¹ x y → integral H (f y) →
      (∑ j, (c j:ℝ) * f y j) = 0 := by
  classical
  obtain ⟨D,hd,h0,hb⟩ := hf
  let A := Fin p → Fin r
  let v : A → ι → ℝ := fun a j => D j (fun i => (a i).val) x
  have hN : 1 < N := by omega
  have hL : N ≤ N*H := Nat.le_mul_of_pos_right _ hH
  obtain ⟨c,hc,hc',hs⟩ := quantize (L := N*H) v
    (fun a j => hb _ _ (fun i => (a i).isLt.le) x hx)
    (by simpa [A,Fintype.card_fun] using hdim) (hN.trans_le hL) (hl.trans hL)
  let G := fun a y => dot (N*H) c (fun j => D j a y)
  have ht (a : Index p) (ha : ∀ i, a i < r) : |G a x| ≤ 1 := hs (fun i => ⟨a i,ha i⟩)
  let M := (Fintype.card ι:ℝ) * (↑(N*H:ℕ):ℝ)^2
  have hm (a : Index p) (ha : ∀ i, a i ≤ r) (y) (hy : cube y) : |G a y| ≤ M :=
    dot_bound _ (fun j => hb j a ha y hy) c hc'
  refine ⟨c,hc,fun y hy hn' hi => exact_cut (N := N) hH hi ?_⟩
  have hnp : 0 < (N:ℝ) := by positivity
  have hh := estimate (linear_jet hd (N*H) c) hx ht (show 0 ≤ M by unfold M; positivity) hm
    (show 0 ≤ (N:ℝ)⁻¹ by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast hN.le))
    r 0 (fun i => by simp) y hy hn'
  have e : M * (N:ℝ)⁻¹ ^ r = Fintype.card ι := by
    rw [show M = (Fintype.card ι:ℝ) * (N:ℝ)^r by unfold M; exact_mod_cast congrArg (Fintype.card ι * ·) he,
      inv_pow,mul_assoc,mul_inv_cancel₀ (by positivity),mul_one]
  simp only [h0,e] at hh
  exact hh.trans_lt (by exact_mod_cast hn)

end EAC.ResultI.Count.HP
end
