import DecoderAPI1645

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1645.Problem
open Cardinal IU1631
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {P Q : Problem B}
  {p : B} {τ : Ordinal.{u}} {μ : Cardinal.{u}}

/-- Uniform construction of each host preserves the list index,
even when the guest and the actual embedding are chosen locally. -/
theorem Coding.cover (h : P.Coding Q) (hc : P.Cover τ p) : Q.Cover τ p := by
  obtain ⟨L,hl,hw⟩ := hc
  obtain ⟨recv,hrt,ha⟩ := h p
  refine ⟨recv ∘ L, fun j => hrt _ (hl j), ?_⟩
  intro q hq hqp G hg
  obtain ⟨t,ht,htq,A,htA,hA⟩ := ha q hq hqp G hg
  obtain ⟨r,hr,hrt',j,hj⟩ := hw t ht (htq.trans hqp) A htA
  obtain ⟨s,hs,hsr,hfit⟩ := hA _ (hl j) r hr hrt' hj
  exact ⟨s,hs,hsr.trans (hrt'.trans htq),j,hfit⟩

theorem ofBounds (hi : ∀ p, P.Cover μ.ord p)
    (lo : ∀ τ : Ordinal.{u}, τ < μ.ord → ∀ p : B, ⊥ < p → ¬ P.Cover τ p) :
    P.Exact μ := by
  classical
  refine ⟨hi ⊤,lo,fun p hp => ?_⟩
  have ex : ∃ c : Cardinal.{u}, P.Cover c.ord p := ⟨μ,hi p⟩
  unfold value IU1631.System.number
  rw [dite_eq_left ex]
  apply congrArg
  apply le_antisymm (csInf_le' (s := {c : Cardinal.{u} | P.Cover c.ord p}) (hi p))
  exact le_csInf (s := {c : Cardinal.{u} | P.Cover c.ord p}) ex fun c hc => le_of_not_gt fun h => lo _ (ord_lt_ord.mpr h) _ hp hc

end IU1645.Problem
end
#print axioms IU1645.Problem.Coding.cover
#print axioms IU1645.Problem.ofBounds
