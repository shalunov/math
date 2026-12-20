module
public import SKProfile

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ}
variable {Γ β : ℝ} {hg : 0 ≤ Γ} {hb : 0 < β} {μ : ProbabilityMeasure (GridSpace β)}

variable {z : GridSpace β}

theorem lag_read (hg : 0 ≤ Γ) (hz : GridGood Γ hb z) (a b : Tick β) (e : a.val ≤ b.val) :
    readQ z a b = profile Γ hb z (b.val-a.val) := by
  rcases e.eq_or_lt with r|r
  · obtain rfl := Subtype.ext r
    rw [sub_self,hz.diag]
    exact ((profile_tick hg hz (origin hb)).trans (hz.diag _)).symm
  have t := lower_tendsto hb b.property.1
  have p := (profile_cont hg hb z).continuousAt.tendsto.comp
    (t.sub (tendsto_const_nhds (x := a.val)))
  rw [hz.sym]
  refine tendsto_nhds_unique (read_tendsto hz a b) (p.congr' ?_)
  filter_upwards [t.eventually (lt_mem_nhds r)] with m hm
  let u := lowerTick hb m b.val
  let d : Tick β := ⟨u.val-a.val,tick_sub hb a u (le_of_lt hm)⟩
  change profile Γ hb z d.val = readQ z u a
  rw [hz.sym u,profile_tick hg hz d]
  exact (hz.lag a u d (sub_pos.mpr hm) (add_sub_cancel ..) (lower_interior ..)).symm

theorem realized (hg : 0 ≤ Γ) (hz : GridGood Γ hb z) (a b : Tick β) :
    readQ z a b = profile Γ hb z |a.val-b.val| := by
  rcases le_total a.val b.val with e|e
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr e),lag_read hg hz _ _ e]
  rw [hz.sym,abs_of_nonneg (sub_nonneg.mpr e),lag_read hg hz _ _ e]

theorem profile_symm (hg : 0 ≤ Γ) (hz : GridGood Γ hb z) {t : ℝ} (ht : t ∈ Icc 0 β) :
    profile Γ hb z (β-t) = profile Γ hb z t := by
  have tick (a : Tick β) : profile Γ hb z (β-a.val) = profile Γ hb z a.val :=
    (lag_read hg hz a (lastTick hb) a.property.1.2).symm.trans
      ((hz.sym _ _).trans ((hz.seam _).trans (profile_tick hg hz _).symm))
  have p := lower_tendsto hb ht
  have l := profile_cont hg hb z
  exact tendsto_nhds_unique
    ((l.continuousAt.tendsto.comp (p.const_sub β)).congr (fun _ => tick _))
    (l.continuousAt.tendsto.comp p)

theorem profile_unique (hg : 0 ≤ Γ) (hz : GridGood Γ hb z) {F : ℝ → ℝ → ℝ}
    (hf : Continuous (Function.uncurry F)) (he : ∀ a b : Tick β, F a b = readQ z a b)
    {x y : ℝ} (hx : x ∈ Icc 0 β) (hy : y ∈ Icc 0 β) :
    F x y = profile Γ hb z |x-y| := by
  have a := lower_tendsto hb hx
  have b := lower_tendsto hb hy
  have p := hf.continuousAt.tendsto.comp (a.prodMk_nhds b)
  exact tendsto_nhds_unique (p.congr fun i => (he _ _).trans (realized hg hz _ _))
    ((profile_cont hg hb z).continuousAt.tendsto.comp (a.sub b).abs)

theorem realized_stationarity (hl : GridLimit hg hb μ) :
    ∀ᵐ z ∂(μ : Measure _), let c := profile Γ hb z
      Continuous c ∧ c 0 = 1 ∧
      (∀ t v, |c t-c v| ≤ 2*Γ*|t-v|) ∧
      (∀ t ∈ Icc 0 β, c (β-t) = c t) ∧
      (∀ a b : Tick β, readQ z a b = c |a.val-b.val|) ∧
      ∀ h d : ℝ, 0 ≤ h → 0 ≤ d → h+d ≤ β → c |h-(h+d)| = c d := by
  filter_upwards [grid_good hl] with z hz
  exact ⟨profile_cont hg hb z,(profile_tick hg hz (origin hb)).trans (hz.diag _),
    profile_lip hg hb z,fun _ ht => profile_symm hg hz ht,realized hg hz,
    fun h d _ hd _ => by rw [abs_sub_comm,add_sub_cancel_left,abs_of_nonneg hd]⟩

-- REPORTS
end SK
end
end
#check SK.lag_read
#print axioms SK.lag_read
#check SK.realized
#print axioms SK.realized
#check SK.profile_symm
#print axioms SK.profile_symm
#check SK.profile_unique
#print axioms SK.profile_unique
#check SK.realized_stationarity
#print axioms SK.realized_stationarity
