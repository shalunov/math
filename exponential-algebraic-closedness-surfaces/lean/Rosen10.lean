module
public import Horizontal10
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count.HP.Path
open Forms
variable {a : ℝ} [Tame] {n : ℕ}

/-- Independence of logarithmic differentials modulo exact forms.
All derivations tested here are algebraic complex derivations. This
has no ordinary-differential equations or rank conclusion. -/
def RosenlichtAt (a : ℝ) :=
  ∀ (n : ℕ) (y : Fin n → H a), (∀ i, y i ≠ 0) →
    (∀ b : Row n, (∃ c : ℂ, power b y = algebraMap ℂ (H a) c) → b = 0) →
    ∀ (s : Fin n → ℂ) (z : H a),
      (∀ δ : Forms.Test (H a), ∑ i, algebraMap ℂ (H a) (s i) * (δ (y i) / y i) = δ z) →
      ∀ i, s i = 0

def LogIndependence : Prop := ∀ [Tame], ∀ a : ℝ, a ∈ Ioo (0:ℝ) 1 → RosenlichtAt a

theorem log_forms (hr : RosenlichtAt a) {w y : Fin n → H a}
    (hy : ∀ i, y i ≠ 0) (hd : ∀ i, ordinary a (y i) = y i * ordinary a (w i))
    (hi : Independent w) :
    LinearIndependent (H a) (fun i => Forms.omega (w i) (y i)) := by
  by_contra h
  obtain ⟨c,hc,⟨j,hj⟩,hz⟩ := minimal_relation h (fun i => horizontal (hy i) (hd i))
  choose s hs using fun i => (constants_exact (c i)).mp (hz i)
  let z := ∑ i, algebraMap ℂ (H a) (s i) * w i
  have he : ∀ δ : Forms.Test (H a), ∑ i, algebraMap ℂ (H a) (s i) * (δ (y i) / y i) = δ z := by
    intro δ
    have h := hc δ
    simp only [Forms.omega,hs,mul_sub,Finset.sum_sub_distrib,sub_eq_zero] at h
    simp only [z,map_sum,Derivation.leibniz,Derivation.map_algebraMap,smul_eq_mul,mul_zero,add_zero]
    exact h
  have hj' := hr n y hy (fun b hh => hi b ((power_constant hy hd b).mpr hh)) s z he j
  exact hj (by rw [hs,hj',map_zero])

theorem forms_ax (hr : RosenlichtAt a) : AxAt a := by
  rintro n w y hy hd hi ⟨j,hj⟩
  let v := fun i => Forms.omega (w i) (y i)
  have hv : LinearIndependent (H a) (Fin.cons (d (H a) (w j)) v) := by
    refine linearIndependent_finCons.mpr ⟨log_forms hr hy hd hi,?_⟩
    intro hs
    obtain ⟨b,hb⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hs
    have hz (i) : v i (ordinary a) = 0 := by
      unfold v Forms.omega
      rw [hd,mul_div_cancel_left₀ _ (hy i),sub_self]
    have he := congrFun hb (ordinary a)
    apply hj
    change d (H a) (w j) (ordinary a) = 0
    rw [← he]
    simp only [Finset.sum_apply,Pi.smul_apply,hz,smul_zero,Finset.sum_const_zero]
  apply from_forms (z := Sum.elim w y) hv
  let S := Submodule.span (H a) (d (H a) '' range (Sum.elim w y))
  have hw (i) : d (H a) (w i) ∈ S :=
    Submodule.subset_span ⟨_,⟨.inl i,rfl⟩,rfl⟩
  have hY (i) : d (H a) (y i) ∈ S :=
    Submodule.subset_span ⟨_,⟨.inr i,rfl⟩,rfl⟩
  intro i
  cases i using Fin.cases with
  | zero => exact hw j
  | succ i =>
    rw [Fin.cons_succ]
    have ev : v i = (y i)⁻¹ • d (H a) (y i) - d (H a) (w i) := by
      funext δ
      change δ (y i) / y i - δ (w i) = (y i)⁻¹ * δ (y i) - δ (w i)
      rw [div_eq_mul_inv,mul_comm]
    rw [ev]
    exact S.sub_mem (S.smul_mem _ (hY i)) (hw i)

omit [Tame] in
theorem rows_of_log (hr : LogIndependence) : RowsAx :=
  fun a h => forms_ax (hr a h)
end EAC.ResultI.Count.HP.Path
end
