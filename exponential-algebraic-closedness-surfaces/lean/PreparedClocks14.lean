module
public import SmoothClocks14
public import ParamClocks14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.Capture14
open Geo SurfaceCount SurfaceSigns Trace14
variable {I J : Type}
theorem uniform_clocks_if [Fintype I] [Fintype J] [Nonempty J] (Good : (I→ℝ) → Prop) {h : J → (I → ℝ) → Space 2 → ℝ}
    (hf : ∀ k, SliceGraph false (h k)) (A M r : ℕ)
    (hb : ∀ k x, Good x → ∀ t y, unit t → unit y → |h k x ![t,y]| ≤ A)
    (hd : ∀ k x, Good x → ∀ t y, unit t → unit y → DifferentiableAt ℝ (h k x) ![t,y])
    (hy : ∀ k x, Good x → ∀ t y, unit t → unit y → |dy (h k x) t y| ≤ M) :
    ∃ W : Set (Space 1 → Space 1), Catalogue false W ∧ ∃ K C : ℕ, ∀ x, Good x →
      SmoothProbes W r K C (fun k => h k x) := by
  let R := r+1
  let f (k : J) (x : I → ℝ) (u : Space 2) := h k x u / (A+1:ℝ)
  have pp : 0 < (A:ℝ)+1 := by positivity
  have f₀ (k x) (good : Good x) (t y) (hu : unit t) (hv : unit y) : |f k x ![t,y]| ≤ 1 := by
    change |h k x ![t,y] / ((A:ℝ)+1)| ≤ 1
    rw [abs_div,abs_of_pos pp,div_le_iff₀ pp,one_mul]
    linarith [hb k x good t y hu hv]
  have fd (k x) (good : Good x) (t y) (hu : unit t) (hv : unit y) : DifferentiableAt ℝ (f k x) ![t,y] := by
    change DifferentiableAt ℝ (fun z => h k x z / ((A:ℝ)+1)) _
    simp only [div_eq_mul_inv]
    exact (hd k x good t y hu hv).mul (differentiableAt_const _)
  have fb (k x) (good : Good x) (t y) (hu : unit t) (hv : unit y) : |dy (f k x) t y| ≤ M := by
    change |delta 1 (fun z => h k x z / (A+1:ℝ)) _| ≤ _
    rw [normalized_delta,abs_div,abs_of_pos pp,div_le_iff₀ pp]
    have hh : (0:ℝ) ≤ (M:ℝ)*A := by positivity
    exact (hy k x good t y hu hv).trans (by nlinarith)
  obtain ⟨W,hW,K,B,H⟩ := joint_catalogue_if Good (h := f) (M := (M:ℝ)) (fun k => normalized_form (hf k) A) (Nat.cast_nonneg M)
    f₀ fd fb (r := R) (by omega)
  obtain ⟨C,hC⟩ := Finite.bddAbove_range (fun i : Fin (r+1) => 1+major R B i.val 0 0)
  let L := R*(B*(2+M)*(A+1))
  refine ⟨powered R W,power_catalogue hW _,K,max C L,fun x good => ?_⟩
  obtain ⟨X,hX,hc⟩ := H x good
  let Y (i : Fin K) (s : ℝ) := X i 0 (s^R)
  refine ⟨Y,?_,?_⟩
  · intro i t ht
    refine ⟨?_,fun a ha => ?_⟩
    · have hh := (clock_contDiff (hX i) (k := 0) (a := r) (by omega)).contDiffAt (isOpen_Ioo.mem_nhds ht)
      simpa [flow,Y] using hh
    have he := VerticalPower14.actual_flow (hX i) (k := a) (by omega) ht
    change |iteratedDeriv a (fun z => X i 0 (z^R)) t| ≤ _
    rw [he]
    have bound : 1+major R B a 0 0 ≤ max C L := (hC (mem_range_self (⟨a,by omega⟩ : Fin (r+1)))).trans (Nat.le_max_left C L)
    exact (full_bound (hX i) (by omega) ht a (by omega)).trans (by exact_mod_cast bound)
  intro t ht
  obtain ⟨i,a,ha,et,hw,hi⟩ := hc t ht
  obtain ⟨u,hu,eu⟩ := power_onto (r := R) (by omega) ha
  refine ⟨i,u,hu,by change X i 0 (u^R) = t; rw [eu,et],⟨scalarClock (X i 0),hw,rfl⟩,?_⟩
  intro s hs
  have hu' : unit (s^R) := pow_open (by omega) hs
  obtain ⟨hu,hv⟩ := hi _ hu'
  refine ⟨hu,fun k v hv' => ?_⟩
  have e := hv k v hv'
  change |X i 1 (s^R) * delta 0 (fun z => h k x z / (A+1:ℝ)) ![X i 0 (s^R),v]| ≤ _ at e
  rw [normalized_delta,← mul_div_assoc,abs_div,abs_of_pos pp,div_le_iff₀ pp] at e
  have hp : HasDerivAt (Y i) (X i 1 (s^R) * (R*s^(R-1))) s :=
    by
      have hd' := (hX i).diff 0 (by omega) _ ⟨hu'.1,hu'.2.trans (by norm_num)⟩
      have hh := hd'.comp (h := fun z : ℝ => z^R) s (hasDerivAt_pow R s)
      exact hh
  rw [hp.deriv]
  change |(X i 1 (s^R) * ((R:ℝ)*s^(R-1))) * dx (h k x) (X i 0 (s^R)) v| ≤ _
  rw [show ∀ a b c : ℝ, (a*b)*c = b*(a*c) by intros;ring,abs_mul,abs_mul,Nat.abs_cast R,
    abs_of_nonneg (pow_nonneg hs.1.le _)]
  have powb : s^(R-1) ≤ 1 := pow_le_one₀ hs.1.le hs.2.le
  have b := mul_le_mul (mul_le_mul_of_nonneg_left powb (Nat.cast_nonneg R)) e
    (abs_nonneg _) (by positivity)
  have le : (L:ℝ) ≤ (max C L:ℕ) := by exact_mod_cast Nat.le_max_right C L
  exact (by simpa [L,Nat.cast_mul,Nat.cast_add,Nat.cast_one,dx] using b :
    _ ≤ (L:ℝ)).trans le
end EAC.ResultI.Count.HP.Uniform.Capture14
end
