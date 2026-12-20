module

public import SKFockFifthWardRows
public import SKFockFifthWardOperator

@[expose] public section

namespace SKFock

open scoped BigOperators InnerProductSpace

variable {I L : Type*} [Fintype L] [DecidableEq L]

/-- Exact microscopic fifth f-sum, before replacing the signed original
spin-field operator expectations by literal path integrals. No circle
matching, high-frequency uniformity, or field-cubic assumption is used. -/
theorem original_spin_fifth_exact_row (Ω : L→ℝ) (hΩ : ∀ j,0<Ω j)
    (Γ : ℝ) (g : L→ℝ) (b : HilbertBasis I ℝ (Fock L)) (E : I → ℝ)
    (u : I → bathDomain Ω) (hu : ∀ i, (u i : Fock L)=b i)
    (he : ∀ i, coupled Ω hΩ Γ g (u i)=E i • b i) (i : I) :
    ∃ b₃ : bathDomain Ω,
      ((b₃.1 : Fock L) : Raw L)=rawWardB g (rawWardB g (rawWardB g (u i).1)) ∧
      let a (j : I) := fockEntry Ω hΩ b u none i j
      let m (j : I) := (E j-E i)^5*(a j)^2
      Summable m ∧ (∑' j,m j)=
        16*Γ^4*(∑' j,(E j-E i)*(a j)^2) -
        64*Γ^4*⟪spinZ (u i : Fock L),wardBathField Ω hΩ g (u i)⟫_ℝ +
        16*Γ^2*(∑ j : L,Ω j*(g j)^2) -
        32*Γ^2*⟪spinZ (u i : Fock L),(b₃ : Fock L)⟫_ℝ := by
  obtain ⟨p,hP,hs,hf⟩ := original_spin_fifth_form Ω hΩ Γ g b E u hu he i
  have hEi : coupled Ω hΩ Γ g (u i)=E i • (u i).1 := (hu i).symm ▸ he i
  have hnorm : ‖(u i : Fock L)‖=1 := by rw [hu i,b.orthonormal.norm_eq_one]
  obtain ⟨b₃,q,hB,hQ,hV⟩ := original_wardP_energy_exact Ω hΩ Γ g (E i) (u i) hEi hnorm
  have heq : q=p := Subtype.ext (hQ.trans hP.symm)
  rw [heq] at hV
  refine ⟨b₃,hB,hs,?_⟩
  dsimp only at hf ⊢
  rw [hf,hV]
  ring

end SKFock

#print axioms SKFock.original_spin_fifth_exact_row
