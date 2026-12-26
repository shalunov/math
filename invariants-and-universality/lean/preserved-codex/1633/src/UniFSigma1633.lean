import FSigma1633
import Cardinal1633

/-! Invariants and Universality, §16.3.3, uni:fsigma, lines 3232–3277.
A complete Boolean algebra presents the forcing extension. The test D,
the Fσ code, the set of reals, the cardinality witnesses, the binary
targets and their independent labellings are actual W-names. -/
set_option autoImplicit false
set_option warningAsError true
namespace IU1633
open IU1631 Cardinal EastonBV EastonBV.Name Names
universe u

/-- Realization by an Fσ test. The reverse statement quantifies over
arbitrary named binary tests on the same checked domains. -/
theorem uni_fsigma {E I : Type u} [Finite I] [Nonempty I] {X : I → Type u}
    (π : ∀ i, E → X i) {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hp : κ ^ ℵ₀ = κ) :
    ((pattern π).v κ = ↑(1 : Cardinal.{u}) ↔
      ∃ (B : Type u) (_ : CompleteBooleanAlgebra B) (_ : Nontrivial B),
        CCC B ∧ DensityLE B κ ∧ NamedContinuum B κ ∧
        ∃ D : Name B, sub D (space B I) = ⊤ ∧ NamedFSigma I D ∧ universalTruth π D = ⊤) ∧
    (∀ (B : Type u) [CompleteBooleanAlgebra B] [Nontrivial B],
      CCC B → DensityLE B κ → NamedContinuum B κ →
      ∀ D : Name B, sub D (space B I) = ⊤ → universalTruth π D = ⊤ →
        (pattern π).v κ = ↑(1 : Cardinal.{u})) := by
  have back (B : Type u) [CompleteBooleanAlgebra B] [Nontrivial B]
      (hc : CCC B) (hd : DensityLE B κ) (hcont : NamedContinuum B κ)
      (D : Name B) (ht : sub D (space B I) = ⊤) (hu : universalTruth π D = ⊤) :
      (pattern π).v κ = ↑(1 : Cardinal.{u}) := by
    apply (fsigma π hκ hp).2
    exact (extension_iff π (fun _ _ _ => True)).mpr
      ⟨B,inferInstance,inferInstance,hc,hd,(continuum_iff hκ hp hc hd).mpr hcont,
        D,ht,trivial,hu⟩
  refine ⟨⟨fun hv => ?_,?_⟩,back⟩
  · have h := (fsigma π hκ hp).1.mp hv
    obtain ⟨B,inst,nt,hc,hd,hcont,D,ht,hfs,hu⟩ :=
      (extension_iff π (fun _ _ => FSigma)).mp h
    exact ⟨B,inst,nt,hc,hd,(continuum_iff hκ hp hc hd).mp hcont,
      D,ht,(fsigma_iff I D).mp hfs,hu⟩
  · rintro ⟨B,inst,nt,hc,hd,hcont,D,ht,_,hu⟩
    exact back B hc hd hcont D ht hu

end IU1633

#check @IU1633.uni_fsigma
#print axioms IU1633.uni_fsigma
