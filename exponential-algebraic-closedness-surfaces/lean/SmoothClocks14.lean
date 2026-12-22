module
public import JointClockBank14
public import VerticalPower14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.Capture14
open Geo SurfaceCount SurfaceSigns Trace14
variable {I J : Type} {r B : ℕ}

def powered (r : ℕ) (W : Set (Space 1 → Space 1)) : Set (Space 1 → Space 1) :=
  {g | ∃ f ∈ W, g = fun u => f (fun i => u i ^ r)}

def powerBank {b : Bool} (D : Bank b 1 1) (r : ℕ) : Bank b 1 1 where
  Param := D.Param
  finite := D.finite
  eval := fun x u => D.eval x (fun i => u i ^ r)
  form := by
    intro j α U x v y hx hv hy
    exact D.form j hx (z := fun a i => v a i^r) (fun i => pow_term (hv i) r) hy

theorem power_catalogue {b : Bool} {W : Set (Space 1 → Space 1)} (hc : Catalogue b W) (r : ℕ) :
    Catalogue b (powered r W) := by
  obtain ⟨N,D,H⟩ := hc
  refine ⟨N,fun i => powerBank (D i) r,?_⟩
  rintro g ⟨f,hf,rfl⟩
  obtain ⟨i,q,rfl⟩ := H f hf
  exact ⟨i,q,rfl⟩

theorem clock_contDiff {R B : ℕ} {D : ℕ → ℝ → ℝ} (h : Profile R B D) {k a : ℕ}
    (hl : k+a < R) : ContDiffOn ℝ a (flow R D k 0 0) (Ioo 0 1) := by
  induction a generalizing k with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact fun t ht => (flow_deriv h ht k 0 0 (by omega)).continuousAt.continuousWithinAt
  | succ a ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun t ht => (flow_deriv h ht k 0 0 (by omega)).differentiableAt.differentiableWithinAt,
      by simp,?_⟩
    apply (ih (k := k+1) (by omega)).congr
    intro t ht
    exact (flow_deriv h ht k 0 0 (by omega)).deriv

theorem normalized_form {h : (I → ℝ) → Space 2 → ℝ} (hf : SliceGraph false h) (A : ℕ) :
    SliceGraph false (fun x u => h x u / (A+1:ℝ)) := by
  intro α U x z y hx hz hy
  apply (hf hx hz (Ruled.mul_term hy (c (A+1:ℝ)))).congr
  exact fun a => (div_eq_iff (by positivity : (A:ℝ)+1 ≠ 0)).symm

theorem normalized_delta (h : Space 2 → ℝ) (A : ℕ) (i : Fin 2) (u : Space 2) :
    delta i (fun z => h z / (A+1:ℝ)) u = delta i h u / (A+1:ℝ) := by
  unfold delta
  exact deriv_div_const _

def SmoothProbes (W : Set (Space 1 → Space 1)) (r K C : ℕ) (h : J → Space 2 → ℝ) :=
  ∃ X : Fin K → ℝ → ℝ, (∀ i t, unit t → ContDiffAt ℝ r (X i) t ∧
        ∀ a ≤ r, |iteratedDeriv a (X i) t| ≤ C) ∧
    ∀ t, unit t → ∃ i a, unit a ∧ X i a = t ∧ scalarClock (X i) ∈ W ∧
      ∀ s, unit s → unit (X i s) ∧ ∀ k v, unit v → |deriv (X i) s * dx (h k) (X i s) v| ≤ C

/-- Reusable horizontal induction engine, uniform *before* all family parameters.
The actual clocks have bounded genuine derivatives through any prescribed order.
Every active clock belongs to an explicit finite parameterized formula catalogue,
and the simultaneous horizontal first-derivative capture holds at every vertical
argument, including the exceptional horizontal fibers. -/
theorem uniform_clocks [Fintype I] [Fintype J] [Nonempty J] {h : J → (I → ℝ) → Space 2 → ℝ}
    (hf : ∀ k, SliceGraph false (h k)) (A M r : ℕ)
    (hb : ∀ k x t y, unit t → unit y → |h k x ![t,y]| ≤ A)
    (hd : ∀ k x t y, unit t → unit y → DifferentiableAt ℝ (h k x) ![t,y])
    (hy : ∀ k x t y, unit t → unit y → |dy (h k x) t y| ≤ M) :
    ∃ W : Set (Space 1 → Space 1), Catalogue false W ∧ ∃ K C : ℕ, ∀ x,
      SmoothProbes W r K C (fun k => h k x) := by
  let R := r+1
  let f (k : J) (x : I → ℝ) (u : Space 2) := h k x u / (A+1:ℝ)
  have pp : 0 < (A:ℝ)+1 := by positivity
  have f₀ (k x t y) (hu : unit t) (hv : unit y) : |f k x ![t,y]| ≤ 1 := by
    change |h k x ![t,y] / ((A:ℝ)+1)| ≤ 1
    rw [abs_div,abs_of_pos pp,div_le_iff₀ pp,one_mul]
    linarith [hb k x t y hu hv]
  have fd (k x t y) (hu : unit t) (hv : unit y) : DifferentiableAt ℝ (f k x) ![t,y] := by
    change DifferentiableAt ℝ (fun z => h k x z / ((A:ℝ)+1)) _
    simp only [div_eq_mul_inv]
    exact (hd k x t y hu hv).mul (differentiableAt_const _)
  have fb (k x t y) (hu : unit t) (hv : unit y) : |dy (f k x) t y| ≤ M := by
    change |delta 1 (fun z => h k x z / (A+1:ℝ)) _| ≤ _
    rw [normalized_delta,abs_div,abs_of_pos pp,div_le_iff₀ pp]
    have hh : (0:ℝ) ≤ (M:ℝ)*A := by positivity
    exact (hy k x t y hu hv).trans (by nlinarith)
  obtain ⟨W,hW,K,B,H⟩ := joint_catalogue (h := f) (M := (M:ℝ)) (fun k => normalized_form (hf k) A)
    f₀ fd fb (r := R) (by omega)
  obtain ⟨C,hC⟩ := Finite.bddAbove_range (fun i : Fin (r+1) => 1+major R B i.val 0 0)
  let L := R*(B*(2+M)*(A+1))
  refine ⟨powered R W,power_catalogue hW _,K,max C L,fun x => ?_⟩
  obtain ⟨X,hX,hc⟩ := H x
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
