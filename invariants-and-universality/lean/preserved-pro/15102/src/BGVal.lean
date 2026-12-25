import BGMeasured

/-! A local table gives the precise partial central value of each pure letter. -/
open Cardinal IU.Root.Packing InvariantsUniversality.KunenBorel InvariantsUniversality.BorelTensors IU.Root.Ch17.JointGroups
open scoped commutatorElement Classical Cardinal
universe u
noncomputable section
namespace InvariantsUniversality.Deletion.EquationalGroups.Blocks

variable {D : Type} [CommGroup D] {T : Set Law} {n : ℕ}
variable (H : (Fin (n+1) → Labels) → Palette T ℵ₀ (n+1) D)
variable {r : ℕ}

local instance (priority := 2000) (m : ℕ) : DecidableEq (Fin m) := fun _ _ => Classical.propDecidable _
local instance (priority := 2000) : DecidableEq Labels := fun _ _ => Classical.propDecidable _

abbrev Piece (T : Set Law) (n r : ℕ) := {x : Local T ℵ₀ r //
  ∃ S : Finset (Fin r), 0 < S.card ∧ S.card ≤ n+1 ∧ x ∈ (cuts T ℵ₀ (Fin r)).brunnian S}

namespace Piece
variable (p : Piece T n r)
def S : Finset (Fin r) := p.property.choose
def u : Fin (n+1) → Fin r := (tuple_of_support p.S p.property.choose_spec.1
  p.property.choose_spec.2.1).choose
theorem hu : Set.range p.u = (p.S : Set _) := (tuple_of_support p.S
  p.property.choose_spec.1 p.property.choose_spec.2.1).choose_spec
theorem pure : p.val ∈ (cuts T ℵ₀ (Fin r)).brunnian p.S := p.property.choose_spec.2.2
theorem repr : ∃ z, expand T ℵ₀ p.u z = p.val := by
  apply expand_onto
  rw [p.hu]
  exact p.pure.1
def z := p.repr.choose

theorem image_pure {v : Fin r → Labels} (_hv : Function.Injective v) :
    expand T ℵ₀ v p.val ∈ (cuts T ℵ₀ Labels).brunnian (p.S.image v) := by
  rw [(cuts T ℵ₀ Labels).brunnian_read]
  constructor
  · change mask T ℵ₀ (↑(p.S.image v) : Set Labels) (expand T ℵ₀ v p.val) = _
    rw [mask_expand,mask_brunnian T ℵ₀ p.pure,ite_eq_left]
    · exact fun j hj => Finset.mem_image_of_mem v hj
  · intro i hi
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hi
    change mask T ℵ₀ (↑((p.S.image v).erase (v k)) : Set Labels) (expand T ℵ₀ v p.val) = _
    rw [mask_expand,mask_brunnian T ℵ₀ p.pure,ite_eq_right,map_one]
    exact fun h => Finset.notMem_erase (v k) _ (h hk)

theorem range_eq (v : Fin r → Labels) : Set.range (v ∘ p.u) = (↑(p.S.image v) : Set Labels) := by
  rw [Set.range_comp,p.hu,Finset.coe_image]

theorem image_eq (v : Fin r → Labels) :
    expand T ℵ₀ (v ∘ p.u) p.z = expand T ℵ₀ v p.val := by
  rw [←expand_comp,z,p.repr.choose_spec]

def cost (v : Fin r → Labels) : Option D :=
  if Guard H (v ∘ p.u) then H (v ∘ p.u) p.z else some 1

theorem cost_measurable [MeasurableSpace D] [StandardBorelSpace D]
    (R : (Fin (n+1) → Labels) → Rows T n D) (hR : Measurable R)
    (hm : Measurable (fun p : D × D => p.1*p.2)) (hi : Measurable (fun x : D => x⁻¹)) :
    MeasOpt (p.cost (readRows T n D R)) := by
  have m : Measurable (fun v : Fin r → Labels => v ∘ p.u) :=
    Measurable.of_eval fun i => measurable_pi_apply (p.u i)
  exact MeasOpt.if' ((meas_read R hR p.z).comp m) (MeasOpt.some measurable_const)
    (m (guard_measurable R hR hm hi))

theorem cost_iff {v : Fin r → Labels} (hv : Function.Injective v) (d : D) :
    p.cost H v = some d ↔
      letters (readers T ℵ₀ H) (expand T ℵ₀ v p.val) = donor (readers T ℵ₀ H) d := by
  let Ω := readers T ℵ₀ H
  let x := expand T ℵ₀ v p.val
  let S := p.S.image v
  have hp : x ∈ (cuts T ℵ₀ Labels).brunnian S := p.image_pure hv
  have hC : Guard H (v ∘ p.u) ↔ Covered Ω S := by rw [guard_iff,p.range_eq]; rfl
  unfold cost
  split
  · next hg =>
      have read (P : Profile T n ℵ₀ Labels D) (hP : P ∈ Ω) (hs : (S : Set Labels) ⊆ P.A) :
          P.raw x = H (v ∘ p.u) p.z := by
        rw [←hP _ (show Set.range (v ∘ p.u) ⊆ P.A by rw [p.range_eq]; exact hs),p.image_eq]
      constructor
      · intro h
        apply (equal_donor _).mpr
        exact relations_pure Ω hp (.inl (hC.mp hg))
          (fun P hP hs => (P.raw_iff _ _).mp ((read P hP hs).trans h))
      · intro h
        obtain ⟨P,hP,hs⟩ := hC.mp hg
        obtain ⟨w,_,_,hw⟩ := (equal_donor _).mp h
        have e : P.R (mask T ℵ₀ (S : Set Labels) x) (w.cost (S : Set Labels)) := hw P hP _ hs
        rw [mask_brunnian T ℵ₀ hp,ite_eq_left (Set.Subset.refl _)] at e
        have e' : letters Ω x = donor Ω (w.cost (S : Set Labels)) :=
          (equal_donor _).mpr (relations_pure Ω hp (.inl (hC.mp hg))
            (readers_coherent T ℵ₀ H S (by rw [show S = p.S.image v from rfl,Finset.card_image_of_injective _ hv]; exact p.property.choose_spec.1)
              (by rw [show S = p.S.image v from rfl,Finset.card_image_of_injective _ hv]
                  exact p.property.choose_spec.2.1) x hp _ P hP hs e))
        rw [←read P hP hs,←donor_faithful Ω (e'.symm.trans h)]
        exact (P.raw_iff _ _).mpr e
  · next hg =>
      have e : letters Ω x = donor Ω 1 :=
        (equal_donor _).mpr (relations_pure Ω hp (.inr rfl)
          (fun P hP hs => (hg (hC.mpr ⟨P,hP,hs⟩)).elim))
      exact ⟨fun h => Option.some.inj h ▸ e,fun h => congrArg some (donor_faithful Ω (e.symm.trans h))⟩

end Piece
#print axioms Piece.cost_iff
#print axioms Piece.cost_measurable
end InvariantsUniversality.Deletion.EquationalGroups.Blocks
end

