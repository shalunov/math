module
public import Vertical9
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Geo
open Local
variable {n p b : ℕ} {C : Coeffs n p b}
    {s : Fin p ↪ Fin n} {r : Fin n → Fin b} {x : Space n}

def base (s : Fin p ↪ Fin n) (x : Space n) := x ∘ s
theorem cont_base (s : Fin p ↪ Fin n) : Continuous (base s) :=
  continuous_pi fun i => continuous_apply (s i)

def row (s : Fin p ↪ Fin n) (j : Fin n) : RowsOf p n := Fin.cons j s
def test (c : Box p b → ℝ) (r : Fin b) (v : Space p × ℝ) :=
  jet c r.val v = 0 ∧ jet c (r.val+1) v ≠ 0

def sheet (C : Coeffs n p b) (s : Fin p ↪ Fin n) (r : Fin n → Fin b) :=
  {x | ∀ j, j ∉ range s → test (C (row s j)) (r j) (base s x,x j)}

theorem on_sheet (hb : 0 < b) (hx : x ∈ carrier C)
    (h : ∀ j, j ∉ range s → base s x ∉ nullBase (C (row s j))) :
    ∃ r, x ∈ sheet C s r := by
  have H (j : Fin n) : ∃ i : Fin b, j ∉ range s →
      test (C (row s j)) i (base s x,x j) := by
    by_cases he : j ∈ range s
    · exact ⟨⟨0,hb⟩,fun hn => (hn he).elim⟩
    have hz : jet (C (row s j)) 0 (base s x,x j) = 0 :=
      (jet_base _ s x j).trans (hx (row s j))
    obtain ⟨i,hi⟩ := simple_order hz (not_forall.mp (h j he))
    exact ⟨i,fun _ => hi⟩
  choose i hi using H
  exact ⟨i,hi⟩

theorem branch_coordinate (hx : x ∈ sheet C s r) (j : Fin n) :
    ∃ g : Space p → ℝ, AnalyticAt ℝ g (base s x) ∧ g (base s x) = x j ∧
      (∀ᶠ u in 𝓝 (base s x), (∀ i, s i = j → g u = u i) ∧
        (j ∉ range s → test (C (row s j)) (r j) (u,g u))) ∧
      ∀ᶠ y in 𝓝 x, y ∈ sheet C s r → g (base s y) = y j := by
  by_cases hj : j ∈ range s
  · obtain ⟨i,rfl⟩ := hj
    exact ⟨fun z => z i,(ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin p => ℝ) i).analyticAt _,rfl,
      Eventually.of_forall fun z => ⟨fun l he => congrArg z (s.injective he).symm,
        fun h => (h (mem_range_self i)).elim⟩,Eventually.of_forall fun _ _ => rfl⟩
  obtain ⟨h0,hd⟩ := hx j hj
  obtain ⟨g,hg,eg,he,hi⟩ := simple_branch (jet_analytic _ _ _) h0 (jet_deriv ..) hd
  refine ⟨g,hg,eg,?_,?_⟩
  · have hcont : ContinuousAt (fun z => (z,g z)) (base s x) :=
      continuousAt_id.prodMk_nhds hg.continuousAt
    have hne : ∀ᶠ z in 𝓝 (base s x), jet (C (row s j)) ((r j).val+1) (z,g z) ≠ 0 := by
      apply (ContinuousAt.comp (jet_analytic _ _ _).continuousAt hcont).eventually_ne
      simpa [eg] using hd
    filter_upwards [he,hne] with u hu hn
    exact ⟨fun i e => (hj ⟨i,e⟩).elim,fun _ => ⟨hu,hn⟩⟩
  have ht : Continuous (fun y => (base s y,y j)) := (cont_base s).prodMk (continuous_apply _)
  filter_upwards [ht.continuousAt.eventually hi] with y hy
  exact fun h => hy (h j hj).1

def SectionAt (s : Fin p ↪ Fin n) (M : Set (Space n)) (x : Space n) :=
  ∃ f : Space p → Space n, AnalyticAt ℝ f (base s x) ∧ f (base s x) = x ∧
    (∀ᶠ u in 𝓝 (base s x), f u ∈ M ∧ base s (f u) = u) ∧
    ∀ᶠ y in 𝓝 x, y ∈ M → f (base s y) = y

theorem sheet_section (hx : x ∈ sheet C s r) : SectionAt s (sheet C s r) x := by
  choose g hg he hv hi using branch_coordinate hx
  refine ⟨fun u j => g j u,AnalyticAt.pi hg,funext he,?_,?_⟩
  · filter_upwards [eventually_all.mpr hv] with u hu
    have h : base s (fun j => g j u) = u := funext fun i => (hu (s i)).1 i rfl
    refine ⟨?_,h⟩
    intro j hj
    rw [h]
    exact (hu j).2 hj
  filter_upwards [eventually_all.mpr hi] with y hy
  exact fun h => funext fun j => hy j h
end EAC.ResultI.Count.HP.Geo
end
