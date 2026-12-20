module
public import SKFreeProduct

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {m n : ℕ} {β Γ : ℝ}

def unrollRail (x : Rail n) (t : ℝ) : Cube n :=
  fun i => decide (limsup (fun k => s (x (roundTime k t)) i) atTop = (-1 : ℝ))

theorem unrollRail_joint (n : ℕ) :
    Measurable (fun z : Rail n × ℝ => unrollRail z.1 z.2) := by
  apply measurable_pi_lambda
  intro i
  have m : Measurable (Int.ceil : ℝ → ℤ) := measurable_to_countable fun k => by
    simpa only [Int.preimage_ceil_singleton] using measurableSet_Ioc
  have r (k : ℕ) : Measurable (fun z : Rail n × ℝ => s (z.1 (roundTime k z.2)) i) := by
    have u : Measurable (fun y : ℤ × Rail n => s (y.2 (y.1 / ((k:ℝ)+1))) i) :=
      measurable_from_prod_countable_right (α := ℤ) (β := Rail n) fun j =>
        (measurable_of_finite (fun x : Cube n => s x i)).comp (measurable_pi_apply ((j:ℝ)/((k:ℝ)+1)))
    exact u.comp (((m.comp (measurable_snd.mul measurable_const))).prodMk measurable_fst)
  refine (show Measurable (fun a : ℝ => decide (a = -1)) from ?_).comp (Measurable.limsup r)
  have e : (fun a : ℝ => decide (a = -1)) = fun a => if a = -1 then true else false := by ext; simp
  rw [e]
  exact Measurable.ite (measurableSet_singleton (-1:ℝ)) measurable_const measurable_const

theorem unrollRail_m (x : Rail n) : Measurable (unrollRail x) :=
  Measurable.of_uncurry_left (f := unrollRail) (unrollRail_joint n)

theorem unrollRail_eq (x : Rail n) (t : ℝ) (h : ∀ᶠ k in atTop, x (roundTime k t) = x t) :
    unrollRail x t = x t := by
  funext i
  have e : limsup (fun k => s (x (roundTime k t)) i) atTop = s (x t) i :=
    (tendsto_const_nhds.congr' (h.mono fun _ hk => congrArg (fun a => s a i) hk.symm)).limsup_eq
  simp only [unrollRail,e]
  cases u : x t i <;> norm_num [s,u]

theorem rail_stable (hb : 0 ≤ β) (p : History n) (t : ℝ) :
    ∀ᶠ k in atTop, rail β p (roundTime k t) = rail β p t := by
  have h : Tendsto (fun k => atUnit β (roundTime k t)) atTop (𝓝[≥] (atUnit β t)) := by
    obtain ⟨a,b⟩ := tendsto_nhdsWithin_iff.mp (round_right t)
    exact tendsto_nhdsWithin_iff.mpr ⟨(show Continuous (atUnit β) by unfold atUnit;fun_prop).continuousAt.tendsto.comp a,
      b.mono fun _ hk => atUnit_mono hb hk⟩
  exact h.eventually (path_right p.start p.count p.tape _)

theorem unrollRail_rail (hb : 0 ≤ β) (p : History n) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    unrollRail (rail β p) t = spinPath p (β*t) := by
  rw [unrollRail_eq _ _ (rail_stable hb p t)]
  simp [rail,atUnit,min_eq_left ht.2,max_eq_right ht.1]

theorem unrollRail_stitch (hb : 0 ≤ β) (p : History m × History n) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) : unrollRail (stitch β p) t =
      tensorSite m n (spinPath p.1 (β*t),spinPath p.2 (β*t)) := by
  have u : ∀ᶠ k in atTop, stitch β p (roundTime k t) = stitch β p t := by
    filter_upwards [rail_stable hb p.1 t,rail_stable hb p.2 t] with k h g
    simp only [stitch,h,g]
  rw [unrollRail_eq _ _ u]
  simp [stitch,rail,atUnit,min_eq_left ht.2,max_eq_right ht.1]

def tile (x : Rail n) (y : ℝ × ℝ) := overlap (unrollRail x y.1) (unrollRail x y.2)
def railMark (K : Kern) (x : Rail n) := (n:ℝ) * ∫ y, K y * tile x y ∂clock2
def rails (β : ℝ) (x : Rail n) := coeff clock β (unrollRail x)

theorem rails_m (β : ℝ) (i : Bond n) : Measurable (fun x : Rail n => rails β x i) := by
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  exact ((measurable_of_finite (fun v : Cube n => fieldCoeff β v i)).comp
    (unrollRail_joint n)).stronglyMeasurable

theorem railMark_m (K : Kern) (n : ℕ) : Measurable (railMark (n:=n) K) := by
  apply measurable_const.mul
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  exact (((Lp.stronglyMeasurable K).measurable.comp measurable_snd).mul
    ((measurable_of_finite (fun z : Cube n × Cube n => overlap z.1 z.2)).comp
      (((unrollRail_joint n).comp (measurable_fst.prodMk measurable_snd.fst)).prodMk
      ((unrollRail_joint n).comp (measurable_fst.prodMk measurable_snd.snd))))).stronglyMeasurable

theorem rails_eq (hb : 0 ≤ β) (p : History n) : rails β (rail β p) = clockCoeff β p := by
  funext i
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t ht
  exact congrArg (fun x => fieldCoeff β x i) (unrollRail_rail hb p ⟨ht.1.le,ht.2⟩)

theorem railMark_eq (hb : 0 ≤ β) (K : Kern) (p : History n) :
    railMark K (rail β p) = n * inner ℝ K (Qblock β p) := by
  rw [test_repr,railMark]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_clock] with y h
  simp only [tile,unrollRail_rail hb _ h.1,unrollRail_rail hb _ h.2,crossQ]

-- REPORTS
end SK
end
end
#check SK.unrollRail_joint
#print axioms SK.unrollRail_joint
#check SK.unrollRail_m
#print axioms SK.unrollRail_m
#check SK.unrollRail_eq
#print axioms SK.unrollRail_eq
#check SK.rail_stable
#print axioms SK.rail_stable
#check SK.unrollRail_rail
#print axioms SK.unrollRail_rail
#check SK.unrollRail_stitch
#print axioms SK.unrollRail_stitch
#check SK.rails_m
#print axioms SK.rails_m
#check SK.railMark_m
#print axioms SK.railMark_m
#check SK.rails_eq
#print axioms SK.rails_eq
#check SK.railMark_eq
#print axioms SK.railMark_eq
