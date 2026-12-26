import Descent1633
import Forward1633

/-! §16.3.3, Realization by an Fσ test. Both directions use exactly
the given collection of maps π and independent label domains X. -/
set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace IU1633
open Cardinal IU1631
universe u

variable {I E : Type u} {X : I → Type u} {π : ∀ i, E → X i} {κ : Cardinal.{u}}

/-- A covering list of length one is precisely a single decoder for
the original ground targets. -/
theorem ground_one [Nonempty I] :
    (pattern π).ground κ (1 : Cardinal.{u}).ord ↔
      ∃ F : (I → Color κ) → Color κ, Ground π F := by
  obtain ⟨hsub,⟨j⟩⟩ := Cardinal.eq_one_iff_unique.mp (mk_ord_toType (1 : Cardinal.{u}))
  constructor
  · rintro ⟨L,hL⟩
    refine ⟨L j PUnit.unit, fun a => ?_⟩
    obtain ⟨k,f,hf⟩ := hL (fun z => a z.2)
    rw [Subsingleton.elim k j] at hf
    exact ⟨fun i z => f ⟨i,z⟩, fun x => hf ⟨PUnit.unit,x⟩⟩
  · rintro ⟨F,hF⟩
    refine ⟨fun _ _ => F, fun a => ?_⟩
    obtain ⟨f,hf⟩ := hF (fun x => a ⟨PUnit.unit,x⟩)
    refine ⟨j, fun z => f z.1 z.2, ?_⟩
    rintro ⟨⟨⟩,x⟩
    exact hf x

theorem v_one (S : IU1631.System.{u}) (hκ : ℵ₀ ≤ κ) :
    S.v κ = ↑(1 : Cardinal.{u}) ↔ S.ground κ (1 : Cardinal.{u}).ord := by
  refine ⟨fun hv => (IU1631.System.v_spec hv).1, fun hg => ?_⟩
  let C := {μ : Cardinal.{u} | S.ground κ μ.ord}
  have hv : S.v κ = ↑(sInf C) := by
    classical
    unfold IU1631.System.v IU1631.System.number
    exact dite_eq_left ⟨1,hg⟩
  have hm : sInf C ≤ 1 := csInf_le' hg
  rcases IU1631.System.v_gap hκ hv with h|h
  · exact hv.trans (congrArg _ h)
  · exact ((one_lt_aleph0.trans_le hκ).trans h).not_ge hm |>.elim

/-- Dropping the descriptive complexity bound preserves the same test. -/
theorem binary_of_fsigma (h : WithFSigma π κ) : WithBinary π κ := by
  obtain ⟨B,inst,nt,hc,hd,hcκ,T,he,_,hu⟩ := h
  exact ⟨B,inst,nt,hc,hd,hcκ,T,he,trivial,hu⟩

theorem reverse [Nonempty I] (hκ : ℵ₀ ≤ κ) (hp : κ ^ ℵ₀ = κ) (h : WithBinary π κ) :
    (pattern π).v κ = ↑(1 : Cardinal.{u}) := by
  obtain ⟨B,inst,nt,hc,hd,hcκ,T,_,_,hu⟩ := h
  exact (v_one _ hκ).mpr (descent hκ hp hc hd hcκ.2.1 hu)

/-- Theorem §16.3.3, including descent for arbitrary binary tests. -/
theorem fsigma [Finite I] [Nonempty I] (π : ∀ i, E → X i)
    (hκ : ℵ₀ ≤ κ) (hp : κ ^ ℵ₀ = κ) :
    ((pattern π).v κ = ↑(1 : Cardinal.{u}) ↔ WithFSigma π κ) ∧
      (WithBinary π κ → (pattern π).v κ = ↑(1 : Cardinal.{u})) := by
  refine ⟨⟨fun hv => ?_, fun h => reverse hκ hp (binary_of_fsigma h)⟩, reverse hκ hp⟩
  obtain ⟨F,hF⟩ := ground_one.mp ((v_one _ hκ).mp hv)
  exact forward hκ hp hF

end IU1633
end

#print axioms IU1633.ground_one
#print axioms IU1633.v_one
#print axioms IU1633.binary_of_fsigma
#print axioms IU1633.reverse
#print axioms IU1633.fsigma
