module
public import StrictGraphReturn14
@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Classical
namespace EAC.ResultI.Return14
variable {d n a : ℕ}

/-- Reweighting a homogeneous record by the whole complex active translation.
No choice of arguments or logarithms is involved. -/
def weightedRecord (f e : Vec n) (w : Fin n → Vec a → ℂ) (g : Vec a) : Vec n :=
  fun i=>f i * e i * Complex.exp (w i g)
def ratio (c : Vec n) (k : Fin n) : Vec n := fun i=>c i / c k

theorem weighted_ratio (f e : Vec n) (w : Fin n → Vec a → ℂ) (g : Vec a) (k i : Fin n) :
    ratio (weightedRecord f e w g) k i =
      ratio f k i * ratio e k i * Complex.exp (w i g-w k g) := by
  simp only [ratio,weightedRecord,Complex.exp_sub,div_eq_mul_inv,mul_inv_rev]
  ring

/-- The normalized chart of all actual records converges uniformly to the
frozen record. Active imaginary translations are arbitrary, including on the
losing positions. Only real upper bounds on losing weight differences occur. -/
theorem record_return (f : ℕ→Vec n) (e : ℕ→Vec d→Vec n) (w : Fin n→Vec a→ℂ)
    (g : ℕ→Vec d→Vec a) (D : Set (Vec a)) (k : Fin n) (s : Vec n) (K : Set (Vec d))
    (compact : IsCompact K) (frozen : Tendsto (fun j=>ratio (f j) k) atTop (𝓝 s))
    (units : TendstoUniformlyOn e (fun _=>1) atTop K)
    (active : ∀j,∀z∈K,g j z ∈ D)
    (annihilate : ∀i,s i≠0→∀h∈D,w i h=w k h)
    (losing : ∀i,s i=0→∃ B:ℝ,∀ᶠ j in atTop,∀z∈K,(w i (g j z)-w k (g j z)).re≤B) :
    TendstoUniformlyOn (fun j z=>ratio (weightedRecord (f j) (e j z) w (g j z)) k)
      (fun _=>s) atTop K := by
  apply uniform_on_compact_of_moving _ _ compact continuousOn_const
  intro j jt z mem v hv lim
  have U := (units.seq_tendstoUniformlyOn j jt).tendsto_comp
    (continuousWithinAt_const (b := (1:Vec n)) (s := K) (x := v))
    (tendsto_nhdsWithin_iff.mpr ⟨lim,.of_forall mem⟩)
  apply tendsto_pi_nhds.mpr
  intro i
  have fr := tendsto_pi_nhds.mp (frozen.comp jt) i
  have ui := tendsto_pi_nhds.mp U i
  have uk := tendsto_pi_nhds.mp U k
  have ur : Tendsto (fun l=>ratio (e (j l) (z l)) k i) atTop (𝓝 1) := by
    simpa [ratio,Pi.div_def] using ui.div uk (by simp)
  have base : Tendsto (fun l=>ratio (f (j l)) k i * ratio (e (j l) (z l)) k i) atTop (𝓝 (s i)) := by
    simpa [Function.comp_def] using fr.mul ur
  simp only [weighted_ratio]
  by_cases nz : s i≠0
  · exact base.congr' (.of_forall fun l=>by simp only; rw [annihilate i nz _ (active (j l) _ (mem l)),sub_self,Complex.exp_zero,mul_one])
  · have zero := not_ne_iff.mp nz
    obtain ⟨B,bd⟩ := losing i zero
    rw [zero] at base ⊢
    apply base.zero_mul_isBoundedUnder_le
    apply isBoundedUnder_of_eventually_le (a := Real.exp B)
    filter_upwards [jt.eventually bd] with l hl
    exact (Complex.norm_exp _).trans_le (Real.exp_le_exp.mpr (hl _ (mem l)))

end EAC.ResultI.Return14
end
