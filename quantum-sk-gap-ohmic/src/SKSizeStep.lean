module
public import SKRetainedTilt

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {β Γ γ : ℝ} {a : ℕ → ℝ} {K D : Kern}
variable {V : History n → ℝ} {ι : Type} [Fintype ι]

def markedLog (Γ β : ℝ) (X : Kern) (V : History n → ℝ) (g : Sample n) :=
  Real.log (∫ p, pathWeight β 1 (-(β^2/4)) X g p * Real.exp (V p) ∂freeLoops n Γ β)

theorem base_integral (hn : 0 < n) (Γ β : ℝ) (X : Kern) (V : History n → ℝ) :
    baseValue Γ β X V = ∫ g, markedLog Γ β X V g ∂disorder n := by
  unfold baseValue wickValue gValue gLog markedLog expoZ disorder white
  have e (g : Sample n) (p : History n) :
      gScore (tiltedBase β X V) (siteLoad β) 1 (renorm 1) g p =
        1 * Gaction β g p + n * markTerm β (-(β^2/4)) X p + V p := by
    have j := full_score_exact hn β X g p
    simp only [gScore,one_pow,one_mul] at j
    simp only [gScore,one_mul,tiltedBase]
    linarith
  simp_rw [e,Real.exp_add]
  simp only [pathWeight, Real.exp_add]

theorem same_rail (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n)
    (X : Kern) (γ : ℝ) (a : ℕ → ℝ) (h : PowerDraw n) :
    jointValue Γ β X (commonTilt β γ a h) = baseValue Γ β X (retained β γ a h) := by
  let b := fun x : Rail (n+1) => railMark X x + railRetained γ a h x
  have r : Measurable b := (railMark_m X _).add (retained_meas γ a h)
  have j := wick_push (μ:=freeLoops (n+1) Γ β) b (fun i x => rails β x i)
    r (rails_m β) (rail_m β)
  rw [free_block_law hg hb,wick_push _ _ r (rails_m β) (stitch_m β)] at j
  have u (z : Duo n 1) : b (stitch β z) =
      tiltedBase β X (commonTilt β γ a h) z.1 + insertMark β X z := by
    simp only [b,mark_adds hb.le hn one_pos,retained_split hb.le,tiltedBase,insertMark,localMark]
    ring
  have v (p : History (n+1)) : b (rail β p) = tiltedBase β X (retained β γ a h) p := by
    simp only [b,railMark_eq hb.le,retained_whole hb.le,tiltedBase,localMark]
  simp_rw [u,v,rails_eq hb.le] at j
  exact j

theorem same_bath_increment (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n)
    (X : Kern) (γ : ℝ) (ha : ∀ k, a k ∈ Set.Icc (1:ℝ) 2) :
    ∀ᵐ h ∂powerLaw n,
      (∫ g, markedLog Γ β X (retained β γ a h) g ∂disorder (n+1)) -
      (∫ g, markedLog Γ β X (commonTilt β γ a h) g ∂disorder n) =
      fixedGain Γ β X (commonTilt β γ a h) - β^2/(4*((n:ℝ)+1)) := by
  filter_upwards [(common_average hn).1] with h r
  have v : Tame (commonTilt β γ a h) :=
    ⟨common_meas β γ a h,_,fun p => (common_price hn a ha h r β γ p).2⟩
  rw [← base_integral (Nat.succ_pos n),← base_integral hn,← same_rail hg hb hn,
    common_split hg hb hn X v]

-- REPORTS
end SK
end
end
#check SK.base_integral
#print axioms SK.base_integral
#check SK.same_rail
#print axioms SK.same_rail
#check SK.same_bath_increment
#print axioms SK.same_bath_increment
