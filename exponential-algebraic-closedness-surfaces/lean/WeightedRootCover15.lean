module
public import StrictRootBank14
public import StrictNormalizedCharts15
@[expose] public section
noncomputable section
open Set Filter Topology Polynomial
namespace EAC.ResultI.Normal14
open StrictCone

/-- A finite, simultaneous, exhaustive family of distinct holomorphic root
branches in one neighbourhood of a simple fibre of full degree. No root
can escape to infinity or enter the neighbourhood as an untracked branch. -/
theorem root_bank_any {d:ℕ} (p : Polynomial (BP d)) (u : Vec d)
    (pos : p.natDegree ≠ 0) (degree : (spec p u).natDegree = p.natDegree)
    (simple : ∀ t, (spec p u).eval t = 0 → (spec p u).derivative.eval t ≠ 0) :
    ∃ (J : Finset ℂ) (s : ↥J → Vec d → ℂ), (∀ i, s i u = i.val) ∧
      ∀ᶠ v in 𝓝 u, (∀ i, AnalyticAt ℂ (s i) v) ∧ Function.Injective (fun i => s i v) ∧
        ∀ t, (spec p v).eval t = 0 ↔ ∃ i, s i v = t := by
  classical
  let q := spec p u
  have qn : q ≠ 0 := fun h => pos (degree.symm.trans (show q.natDegree = 0 by rw [h,natDegree_zero]))
  let J := q.roots.toFinset
  have count : Fintype.card J = p.natDegree := by
    simpa [J] using (simple_roots_card qn simple).trans degree
  have one (i : J) : ∃ g : Vec d → ℂ, AnalyticAt ℂ g u ∧ g u = i.val ∧
      ∀ᶠ v in 𝓝 u, (spec p v).eval (g v) = 0 := by
    have hr : q.eval i.val = 0 := (mem_roots qn).mp (Multiset.mem_toFinset.mp i.2)
    obtain ⟨g,an,e,sol,_⟩ := analytic_simple_branch (analytic_height p (u,i.val)) hr
      (q.hasDerivAt i.val) (simple _ hr)
    exact ⟨g,an,e,sol⟩
  choose s an eq sol using one
  have separated (i j : J) : ∀ᶠ v in 𝓝 u, s i v = s j v → i=j := by
    by_cases same : i=j
    · exact .of_forall fun _ _ => same
    · have nz : s i u ≠ s j u := (eq i ▸ eq j ▸ Subtype.coe_ne_coe.mpr same)
      have ct := ((an i).continuousAt.sub (an j).continuousAt).eventually_ne (sub_ne_zero.mpr nz)
      exact ct.mono (fun _ ne h => (ne (sub_eq_zero.mpr h)).elim)
  have lc : MvPolynomial.eval u p.leadingCoeff ≠ 0 := by
    have non := leadingCoeff_ne_zero.mpr qn
    rw [← coeff_natDegree,show q.natDegree = p.natDegree from degree] at non
    simpa only [q,spec,coeff_map,coeff_natDegree] using non
  have nonloc := (polynomial_analytic p.leadingCoeff u).continuousAt.eventually_ne lc
  refine ⟨J,s,eq,?_⟩
  filter_upwards [eventually_all.mpr (fun i => (an i).eventually_analyticAt),eventually_all.mpr sol,
    eventually_all.mpr (fun i => eventually_all.mpr (separated i)),nonloc] with v ana rel inj nz
  refine ⟨ana,fun _ _ => inj _ _,fun t => ⟨?_,?_⟩⟩
  · intro rt
    let T := spec p v
    have degT : T.natDegree = p.natDegree := natDegree_map_of_leadingCoeff_ne_zero _ nz
    have non : T ≠ 0 := fun h => pos (degT.symm.trans (show T.natDegree = 0 by rw [h,natDegree_zero]))
    let M := Finset.univ.image (fun i : J => s i v)
    have included : M ⊆ T.roots.toFinset := by
      intro x h
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact Multiset.mem_toFinset.mpr ((mem_roots non).mpr (rel i))
    have cnt : M.card = p.natDegree := by
      rw [Finset.card_image_of_injective _ (fun _ _ => inj _ _),Finset.card_univ,count]
    have all : M = T.roots.toFinset := Finset.eq_of_subset_of_card_le included (by
      rw [cnt,← degT]
      exact (Multiset.toFinset_card_le _).trans T.card_roots')
    obtain ⟨i,_,h⟩ := Finset.mem_image.mp (show t ∈ M from all ▸ Multiset.mem_toFinset.mpr ((mem_roots non).mpr rt))
    exact ⟨i,h⟩
  · rintro ⟨i,rfl⟩
    exact rel i

end EAC.ResultI.Normal14
end

