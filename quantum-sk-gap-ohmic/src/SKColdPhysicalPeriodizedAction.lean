module
public import SKColdPhysicalMeshMajorant
public import SKColdPeriodizedSummableAction

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ENNReal Classical
namespace SKCold.Current
open SKCold.Winding

/-- Label zero is the free neighbor. Every positive label is one retarded
displacement, including displacement one as a genuinely different label. -/
def physicalDisp : ℕ → ℕ
  | 0 => 1
  | n+1 => n+1

def physicalDispJ (Γ h : ℝ) (K : ℝ → ℝ) : ℕ → ℝ
  | 0 => meshFreeBond (Marked.rho Γ h)
  | n+1 => h^2*K (h*((n:ℝ)+1))

theorem physicalDispJ_nonneg {Γ h : ℝ} (hΓ : 0<Γ) (hh : 0<h)
    {K : ℝ → ℝ} (hn : ∀ t,0≤K t) (n : ℕ) :
    0≤physicalDispJ Γ h K n := by
  cases n with
  | zero => exact meshFreeBond_nonneg (Marked.rho_range hΓ hh).1 (Marked.rho_range hΓ hh).2
  | succ n => exact mul_nonneg (sq_nonneg h) (hn _)

theorem physicalDispJ_abs_summable {Γ h : ℝ} (hh : 0<h) {K : ℝ → ℝ}
    (hI : Integrable K) (he : Function.Even K) (hn : ∀ t,0≤K t)
    (hm : AntitoneOn K (Ici (0:ℝ))) :
    Summable fun n => |physicalDispJ Γ h K n| := by
  let i : ℕ → ℤ := fun n => Int.ofNat (n+1)
  have hi : Function.Injective i := by
    intro m n hmn
    change Int.ofNat (m+1)=Int.ofNat (n+1) at hmn
    exact Nat.succ.inj (Int.ofNat.inj hmn)
  have hs : (∑' n : ℕ, physicalBath K h (i n))≠∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((ENNReal.tsum_comp_le_tsum_of_injective hi (physicalBath K h)).trans
        (physicalBath_mass hh hI he hn hm))
  have hhs := ENNReal.summable_toReal hs
  have hr (n : ℕ) : (physicalBath K h (i n)).toReal = h*K (h*((n:ℝ)+1)) := by
    change (ENNReal.ofReal h*ENNReal.ofReal (K |h*((Int.ofNat (n+1)):ℝ)|)).toReal=_
    rw [positive_cast_abs hh,ENNReal.toReal_mul,ENNReal.toReal_ofReal hh.le,
      ENNReal.toReal_ofReal (hn _)]
  simp_rw [hr] at hhs
  apply (summable_nat_add_iff 1).1
  have hrep : (fun n : ℕ => |physicalDispJ Γ h K (n+1)|) =
      fun n : ℕ => h*(h*K (h*((n:ℝ)+1))) := by
    funext n
    change |h^2*K (h*((n:ℝ)+1))|=h*(h*K (h*((n:ℝ)+1)))
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg h) (hn _))]
    ring
  rw [hrep]
  exact hhs.mul_left h

/-- Fixed physical mesh, all retarded displacements without a cutoff. The
quantity is precisely the periodized Gibbs two-point function of the
original free and retarded coefficients, not just abstract summable rows. -/
theorem actual_periodized_cutoff_limit {r : ℕ} [NeZero r] {Γ h : ℝ}
    (hh : 0<h) {K : ℝ → ℝ} (hI : Integrable K) (he : Function.Even K)
    (hn : ∀ t,0≤K t) (hm : AntitoneOn K (Ici (0:ℝ))) (b : ZMod r) :
    Tendsto (fun n : ℕ => ENNReal.ofReal (spinExpect
      (physicalPeriodAction (fun i : Fin n => physicalDisp i)
        (fun i => physicalDispJ Γ h K i)) (endpointParity 0 b))) atTop
      (𝓝 (ENNReal.ofReal (spinExpect
        (summablePeriodAction physicalDisp (physicalDispJ Γ h K)) (endpointParity 0 b)))) :=
  periodized_expectation_cutoff_limit _ _ (physicalDispJ_abs_summable hh hI he hn hm) b

end SKCold.Current
end

#print axioms SKCold.Current.physicalDispJ_abs_summable
#print axioms SKCold.Current.actual_periodized_cutoff_limit
