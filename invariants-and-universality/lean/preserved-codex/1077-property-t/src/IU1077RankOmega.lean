import IU1077IntegralKernel

set_option autoImplicit false
open scoped Classical
namespace IU1077.Integral
noncomputable section
open Function Set Submodule.IsPrincipal

/-- Two fixed lifts clear the two exponent coordinates. Outside their
finite supports the triangular kernel basis has a pivot in every degree. -/
theorem infinite_pivots (f : Lattice →+ ℤ × ℤ) (hf : Surjective f) :
    Infinite (indices f.ker) := by
  obtain ⟨a,ha⟩ := hf (1,0)
  obtain ⟨b,hb⟩ := hf (0,1)
  obtain ⟨l,hl⟩ := (a.support ∪ b.support).finite_toSet.bddAbove
  have ah (m : ℕ) (h : l < m) : a m = 0 ∧ b m = 0 := by
    constructor <;> by_contra he
    · exact h.not_ge (hl (Finset.mem_union.mpr (Or.inl (Finsupp.mem_support_iff.mpr he))))
    exact h.not_ge (hl (Finset.mem_union.mpr (Or.inr (Finsupp.mem_support_iff.mpr he))))
  apply infinite_coe_iff.mpr
  apply infinite_of_forall_exists_gt
  intro k
  let n := max k l + 1
  have hn : l < n := lt_of_le_of_lt (le_max_right _ _) (Nat.lt_succ_self _)
  refine ⟨n,?_,lt_of_le_of_lt (le_max_left _ _) (Nat.lt_succ_self _)⟩
  let t : Lattice := Finsupp.single n 1
  let v := t - (f t).1 • a - (f t).2 • b
  have hv : v ∈ f.ker := by
    rw [AddMonoidHom.mem_ker]
    unfold v
    rw [map_sub,map_sub,map_zsmul,map_zsmul,ha,hb]
    ext <;> simp
  have he : (1 : ℤ) ∈ pivot f.ker n := by
    refine ⟨⟨v,hv⟩,fun m hm => ?_,?_⟩
    · obtain ⟨h1,h2⟩ := ah m (hn.trans hm)
      simp [v,h1,h2,t,Finsupp.single_eq_of_ne hm.ne']
    obtain ⟨h1,h2⟩ := ah n hn
    simp [v,t,h1,h2]
  intro hz
  have hh := (mem_iff_generator_dvd _).mp he
  rw [hz] at hh
  exact one_ne_zero (zero_dvd_iff.mp hh)

def kernel_basis (f : Lattice →+ ℤ × ℤ) (hf : Surjective f) : f.ker ≃+ Lattice :=
  let _ := infinite_pivots f hf
  let _ := (nonempty_denumerable (indices f.ker)).some
  (basis f.ker).trans (Finsupp.domCongr (Denumerable.eqv (indices f.ker)))

abbrev Plane := Multiplicative (ℤ × ℤ)
def kernel_equiv (f : FreeCentre →* Plane) (hf : Surjective f) : f.ker ≃* FreeCentre :=
  AddEquiv.toMultiplicative (kernel_basis (MonoidHom.toAdditive f) hf)

end
end IU1077.Integral
