module
public import StrictLogSlabs14
@[expose] public section
noncomputable section
open Set Filter Topology MvPolynomial
namespace EAC.ResultI.StrictCone
variable {n d : ℕ} {W : Set (Point n)}

/-- A graph eliminant relating each toric coordinate to a chosen dominant
basis; dependence includes repeated coordinates, handled without an extra
rank assumption. -/
theorem graph_eliminant (hi : ¬AtLeast W Prod.snd (d+1)) (s : Fin d ↪ Fin n) (j : Fin n) :
    ∃ P : MvPolynomial (Fin (d+1)) ℂ, P ≠ 0 ∧
      ∀ p ∈ W, eval (Fin.cons (p.2 j) (fun i => p.2 (s i))) P = 0 := by
  classical
  let u : Fin (d+1) → Fin n := Fin.cons j (fun k => s k)
  have no : ¬ Dominant W (fun p k => p.2 (u k)) := by
    intro dom
    by_cases inj : Function.Injective u
    · exact hi ⟨⟨u,inj⟩,dom⟩
    unfold Function.Injective at inj
    push Not at inj
    obtain ⟨i,k,e,ne⟩ := inj
    have h := dom (fun x => x i - x k) ((Poly.x i).sub (Poly.x k))
      (fun p _ => sub_eq_zero.mpr (congrArg p.2 e)) (Pi.single i 1)
    simpa [Pi.single_apply,ne.symm,ne] using h
  unfold Dominant at no
  push Not at no
  obtain ⟨f,hf,hzero,z,hn⟩ := no
  obtain ⟨P,hP⟩ := as_polynomial hf
  refine ⟨P,fun e => hn (by rw [hP,e,map_zero]),fun p hp => ?_⟩
  have equ : (fun k => p.2 (u k)) = Fin.cons (p.2 j) (fun i => p.2 (s i)) := by
    funext k; cases k using Fin.cases <;> rfl
  rw [← equ,← hP]
  exact hzero p hp

theorem closed_trop (W : Set (Point n)) : IsClosed (Trop W) := by
  classical
  have e : Trop W = ⋂ (m : ℕ) (a : Fin m → Row n) (_ : Function.Injective a)
      (c : Fin m → ℂ) (_ : ∀ i, c i ≠ 0)
      (_ : ∀ p ∈ W, ∑ i, c i * chi (a i) p.2 = 0) (i : Fin m),
      ⋃ j : {j : Fin m // j ≠ i}, {z | wt (a i) z ≤ wt (a j.val) z} := by
    ext z
    simp only [Set.mem_iInter,Set.mem_iUnion,Subtype.exists,Set.mem_ofPred_eq,exists_prop]
    rfl
  rw [e]
  iterate 7 apply isClosed_iInter; intro
  apply isClosed_iUnion_of_finite
  intro j
  exact isClosed_le (by unfold wt; fun_prop) (by unfold wt; fun_prop)

def genericRates (d : ℕ) := {v : Fin d → ℝ | ∀ a : Row d, a ≠ 0 → wt a v ≠ 0}

theorem dense_genericRates (d : ℕ) : Dense (genericRates d) := by
  classical
  let J := {a : Row d // a ≠ 0}
  let U (a : J) := {v : Fin d → ℝ | wt a.val v ≠ 0}
  have ct (a : J) : Continuous (wt a.val) := by unfold wt; fun_prop
  have op (a : J) : IsOpen (U a) := isOpen_ne_fun (ct a) continuous_const
  have de (a : J) : Dense (U a) := by
    intro v
    by_cases hn : wt a.val v ≠ 0
    · exact subset_closure hn
    obtain ⟨j,hj⟩ : ∃ j, a.val j ≠ 0 := by by_contra! e; exact a.2 (funext e)
    let h (t : ℝ) := v + t • (Pi.single j 1 : Fin d → ℝ)
    have cont : Continuous h := continuous_const.add (continuous_id.smul continuous_const)
    have tl : Tendsto h (𝓝[>] 0) (𝓝 v) := by
      simpa [h] using (cont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    apply mem_closure_of_tendsto tl
    filter_upwards [self_mem_nhdsWithin] with t ht
    change wt a.val (h t) ≠ 0
    have ev : wt a.val (h t) = wt a.val v + t * (a.val j : ℝ) := by
      unfold wt h
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single j]
      · simp [mul_comm]
      · intro k _ hk; simp [Pi.single_eq_of_ne hk]
      · simp
    rw [ev,not_not.mp hn,zero_add]
    exact mul_ne_zero (show 0 < t from ht).ne' (by exact_mod_cast hj)
  apply (dense_iInter_of_isOpen op de).mono
  intro v hv a ha
  exact (Set.mem_iInter.mp hv ⟨a,ha⟩)

def tailRow (a b : Fin (d+1) →₀ ℕ) : Row d := fun i => (a i.succ : ℤ) - b i.succ

theorem separate_tail {v : Fin d → ℝ} (hv : v ∈ genericRates d)
    {a b : Fin (d+1) →₀ ℕ} (hk : a ≠ b) (e : a 0 = b 0) : wt (tailRow a b) v ≠ 0 := by
  apply hv
  intro hz
  apply hk
  ext i
  cases i using Fin.cases with
  | zero => exact e
  | succ j =>
    have he := congrFun hz j
    change (a j.succ : ℤ) - b j.succ = 0 at he
    exact_mod_cast sub_eq_zero.mp he

end EAC.ResultI.StrictCone
end
