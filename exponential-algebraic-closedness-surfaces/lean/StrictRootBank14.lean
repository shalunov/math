module
public import StrictVerticalFamily14
@[expose] public section
noncomputable section
open Set Filter Topology Polynomial
namespace EAC.ResultI.StrictCone

def specializeAt (p : Polynomial BasePoly) (z : Vec 2) := p.map (MvPolynomial.eval z)

theorem simple_roots_card {q : Polynomial ℂ} (qn : q ≠ 0)
    (simple : ∀ t, q.eval t = 0 → q.derivative.eval t ≠ 0) :
    q.roots.toFinset.card = q.natDegree := by
  classical
  have nodup : q.roots.Nodup := Multiset.nodup_iff_count_le_one.mpr (fun t => by
    rw [count_roots]
    by_contra! gt
    have both := (one_lt_rootMultiplicity_iff_isRoot qn).mp gt
    exact simple t both.1 both.2)
  rw [Multiset.toFinset_card_of_nodup nodup,← (IsAlgClosed.splits q).natDegree_eq_card_roots]

theorem analytic_vertical {p : Polynomial BasePoly} (z : Vec 2 × ℂ) :
    AnalyticAt ℂ (fun x : Vec 2 × ℂ => (specializeAt p x.1).eval x.2) z := by
  let P := (MvPolynomial.finSuccEquiv ℂ 2).symm p
  have f : (fun x : Vec 2 × ℂ => (specializeAt p x.1).eval x.2) =
      (fun x => MvPolynomial.eval (baseHeight.symm x) P) := by
    funext x
    have h := vertical_value P x.1 x.2
    change (p.map (MvPolynomial.eval x.1)).eval x.2 = MvPolynomial.eval (Fin.cons x.2 x.1) P
    simpa only [P,AlgEquiv.apply_symm_apply] using h
  rw [f]
  exact (polynomial_analytic P _).comp (baseHeight.symm.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt _)

/-- A finite, simultaneous, exhaustive family of distinct holomorphic root
branches in one neighbourhood of a simple fibre of full degree. No root
can escape to infinity or enter the neighbourhood as an untracked branch. -/
theorem local_root_bank (p : Polynomial BasePoly) (u : Vec 2)
    (pos : p.natDegree ≠ 0) (degree : (specializeAt p u).natDegree = p.natDegree)
    (simple : ∀ t, (specializeAt p u).eval t = 0 → (specializeAt p u).derivative.eval t ≠ 0) :
    ∃ (J : Finset ℂ) (s : ↥J → Vec 2 → ℂ), (∀ i, s i u = i.val) ∧
      ∀ᶠ v in 𝓝 u, (∀ i, AnalyticAt ℂ (s i) v) ∧ Function.Injective (fun i => s i v) ∧
        ∀ t, (specializeAt p v).eval t = 0 ↔ ∃ i, s i v = t := by
  classical
  let q := specializeAt p u
  have qn : q ≠ 0 := fun h => pos (degree.symm.trans (show q.natDegree = 0 by rw [h,natDegree_zero]))
  let J := q.roots.toFinset
  have count : Fintype.card J = p.natDegree := by
    simpa [J] using (simple_roots_card qn simple).trans degree
  have one (i : J) : ∃ g : Vec 2 → ℂ, AnalyticAt ℂ g u ∧ g u = i.val ∧
      ∀ᶠ v in 𝓝 u, (specializeAt p v).eval (g v) = 0 := by
    have hr : q.eval i.val = 0 := (mem_roots qn).mp (Multiset.mem_toFinset.mp i.2)
    obtain ⟨g,an,e,sol,_⟩ := analytic_simple_branch (analytic_vertical (p := p) (u,i.val)) hr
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
    simpa only [q,specializeAt,coeff_map,coeff_natDegree] using non
  have nonloc := (polynomial_analytic p.leadingCoeff u).continuousAt.eventually_ne lc
  refine ⟨J,s,eq,?_⟩
  filter_upwards [eventually_all.mpr (fun i => (an i).eventually_analyticAt),eventually_all.mpr sol,
    eventually_all.mpr (fun i => eventually_all.mpr (separated i)),nonloc] with v ana rel inj nz
  refine ⟨ana,fun _ _ => inj _ _,fun t => ⟨?_,?_⟩⟩
  · intro rt
    let T := specializeAt p v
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

end EAC.ResultI.StrictCone
end
