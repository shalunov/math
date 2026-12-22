module
public import FullBuffer14
public import ThomSheets14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.Trace14
open EAC.ResultI.Count.HP.Uniform.Exact14 Geo SurfaceSigns SurfaceCount

theorem half_tri {W : Set (Space 2 → Space 2)} (h : ∀ g ∈ W, Triangular g) :
    ∀ g ∈ halfCharts W, Triangular g := by
  rintro _ ⟨f,hf,s,rfl⟩
  exact tri_comp (h _ hf) (tri_shrink _)

theorem planar_tri_buffer {I : Type} [Fintype I] {b : Bool} (u : Scalar b)
    {F : (I → ℝ) → Set (Space 2)} (hf : Format b F) {r : ℕ} (hr : 0 < r) :
    ∃ W : Set (Space 2 → Space 2), Catalogue b W ∧ (∀ g ∈ W, Triangular g) ∧
      ∃ K B : ℕ, ∀ x, (∀ z ∈ F x, inBox z) → BufferGuard W r K B (F x) := by
  obtain ⟨W,hw,hT,K,B,h⟩ := planar_tri u hf hr
  exact ⟨halfCharts W,half_catalogue hw,half_tri hT,K*9,B,fun x hx => buffer_trace (h x hx)⟩

theorem twice_tri : Triangular twiceArg := by
  refine ⟨(fun t=>2*t),(fun _=>0),(fun _=>2),?_⟩
  funext u j;fin_cases j
  · rfl
  change 2*u 1 = 0+2*u 1
  ring

theorem twice_vec {x t : ℝ} (hx : x ∈ Ioo (0:ℝ) 2) (ht : t ∈ Ioo (0:ℝ) 2) :
    twice (![x,t] : Space 2) := by
  intro i; fin_cases i
  · exact hx
  exact ht

theorem sgn_mul_same {v w : ℝ} (eq : sgn3 v = sgn3 w) (c : ℝ) : sgn3 (c*v) = sgn3 (c*w) := by
  rcases lt_trichotomy v 0 with hv|rfl|hv <;> rcases lt_trichotomy w 0 with hw|rfl|hw <;> rcases lt_trichotomy c 0 with hc|rfl|hc <;>
    simp_all [sgn3,mul_neg_iff,ne_of_lt,ne_of_gt,not_lt_of_gt]

/-- Each *post-cut* fibre is sign stable at every requested pure vertical
order, even though its horizontal jets need not preserve any sign. -/
theorem cut_fibre_sign {W : Finset (List (Fin 2))} {s : W → Fin 3} {f : Space 2 → ℝ}
    {base g : Space 2 → Space 2} (hg : Triangular g)
    (hin : ∀ u, twice u → g u ∈ cut W s f base) {k : ℕ} (hw : List.replicate k 1 ∈ W)
    {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 2) :
    ∃ c, ∀ t ∈ Ioo (0:ℝ) 2,
      sgn3 (SurfaceSigns.mixed ((f ∘ base) ∘ (twiceArg ∘ g)) (List.replicate k 1) ![x,t]) = c := by
  obtain ⟨a,l,d,he⟩ := tri_comp twice_tri hg
  let word : W := ⟨_,hw⟩
  have sig (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 2) :=
    (hin ![x,t] (twice_vec hx ht)).2 word
  change ∀ t, _ at sig
  let h := f ∘ base
  refine ⟨sgn3 (SurfaceSigns.mixed (h ∘ (twiceArg ∘ g)) (List.replicate k 1) ![x,1]),?_⟩
  intro t ht
  rw [he,fibre_mixed,fibre_mixed]
  apply sgn_mul_same
  rw [← he]
  exact (sig t ht).trans (sig 1 (by norm_num)).symm

/-- A continuous sheet which agrees relatively with analytic germs is
truly analytic along the entire open vertical fibre of a triangular chart,
even on lower-dimensional base strata. -/
theorem analytic_fibre {D : Set (Space 2)} {g : Space 2 → Space 2} {f : Space 2 → ℝ}
    (hg : Triangular g) (hin : ∀ u, twice u → g u ∈ D)
    (hlocal : ∀ v ∈ D, ∃ h : Space 2 → ℝ, AnalyticAt ℝ h v ∧ f =ᶠ[𝓝[D] v] h)
    {x t : ℝ} (hx : x ∈ Ioo (0:ℝ) 2) (ht : t ∈ Ioo (0:ℝ) 2) :
    AnalyticAt ℝ (fun y => f (g ![x,y])) t := by
  obtain ⟨a,l,d,rfl⟩ := hg
  let γ : ℝ → Space 2 := fun y => fibre a l d ![x,y]
  have hγ : AnalyticAt ℝ γ t := by
    have he : γ = (fun y : ℝ => (![a x,l x] : Space 2) + y • (![0,d x] : Space 2)) := by
      funext y i; fin_cases i
      · change a x = a x + y*0;ring
      change l x+d x*y=l x+y*d x;ring
    rw [he];fun_prop
  obtain ⟨h,ha,hh⟩ := hlocal _ (hin _ (twice_vec hx ht))
  have hinto : Tendsto γ (𝓝 t) (𝓝[D] (γ t)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hγ.continuousAt,?_⟩
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
    exact hin _ (twice_vec hx hy)
  change AnalyticAt ℝ (fun y => f (γ y)) t
  exact (ha.comp (f := γ) (g := h) hγ).congr (hh.comp_tendsto hinto).symm


theorem iter_on_sign {f : ℝ → ℝ} {k : ℕ} {c : Fin 3} (ha : ∀ t ∈ Ioo (0:ℝ) 2, AnalyticAt ℝ f t)
    (hd : ∀ t ∈ Ioo (0:ℝ) 2, sgn3 (iteratedDeriv (k+1) f t) = c) :
    MonotoneOn (iteratedDeriv k f) (Ioo (0:ℝ) 2) ∨ AntitoneOn (iteratedDeriv k f) (Ioo (0:ℝ) 2) := by
  let D := Ioo (0:ℝ) 2
  have H (t) (ht : t ∈ D) : AnalyticAt ℝ (iteratedDeriv k f) t := by
    rw [iteratedDeriv_eq_iterate];exact (ha t ht).iterated_deriv k
  have hc : ContinuousOn (iteratedDeriv k f) D := fun t ht => (H t ht).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (iteratedDeriv k f) (interior D) :=
    fun t ht => (H t (interior_subset ht)).differentiableAt.differentiableWithinAt
  by_cases hh : c = 0
  · right; apply antitoneOn_of_deriv_nonpos (convex_Ioo _ _) hc hdiff
    intro t ht
    have hs := hd t (interior_subset ht)
    rw [iteratedDeriv_succ,hh] at hs
    by_contra! hp
    simpa [sgn3,not_lt_of_ge hp.le,hp.ne'] using hs
  left; apply monotoneOn_of_deriv_nonneg (convex_Ioo _ _) hc hdiff
  intro t ht
  have hs := hd t (interior_subset ht)
  rw [iteratedDeriv_succ] at hs
  by_contra! hp
  exact hh (by simpa [sgn3,hp] using hs.symm)

/-- The *actual* recut, doubled, lifted sheet height has a monotone or antitone
k-th vertical derivative on the entire doubled fibre at every horizontal parameter.
Only the original chart and recut chart need to be triangular; no sign transport
through a horizontal derivative is asserted. -/
theorem cut_fibre_mono {D : Set (Space 2)} {W : Finset (List (Fin 2))} {s : W → Fin 3} {f : Space 2 → ℝ}
    {base g : Space 2 → Space 2} (hbase : Triangular base) (hg : Triangular g)
    (hdom : ∀ u, twice u → base u ∈ D)
    (hlocal : ∀ v ∈ D, ∃ h : Space 2 → ℝ, AnalyticAt ℝ h v ∧ f =ᶠ[𝓝[D] v] h)
    (hin : ∀ u, twice u → g u ∈ cut W s f base) {k : ℕ} (hw : List.replicate (k+1) 1 ∈ W)
    {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 2) :
    let v := fun t : ℝ => f (base (twiceArg (g ![x,t])))
    (∀ t ∈ Ioo (0:ℝ) 2, AnalyticAt ℝ v t) ∧
    (MonotoneOn (iteratedDeriv k v) (Ioo (0:ℝ) 2) ∨ AntitoneOn (iteratedDeriv k v) (Ioo (0:ℝ) 2)) := by
  let G := base ∘ (twiceArg ∘ g)
  have GT : Triangular G := tri_comp hbase (tri_comp twice_tri hg)
  have GI : ∀ u, twice u → G u ∈ D := by
    intro u hu
    apply hdom
    have h := (hin u hu).1
    intro i;change 0 < 2*g u i ∧ 2*g u i < 2
    constructor <;> linarith [(h i).1,(h i).2]
  have a := fun t (ht : t ∈ Ioo (0:ℝ) 2) => analytic_fibre GT GI hlocal hx ht
  refine ⟨a,?_⟩
  obtain ⟨c,hc⟩ := cut_fibre_sign hg hin hw hx
  apply iter_on_sign a (c := c)
  intro t ht
  simpa only [vertical_iter,G,Function.comp_apply,Function.comp_def] using hc t ht
end EAC.ResultI.Count.HP.Uniform.Trace14
end
