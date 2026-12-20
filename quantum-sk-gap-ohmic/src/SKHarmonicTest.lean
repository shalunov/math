module
public import SKCapLimit

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X : Kern}

variable {D : Kern} {w : ℝ}

def harmonicRowTest (Γ γ : ℝ) (hb : 0 < β) (w : ℝ) (D : Kern) :=
  ∀ u : ℝ, 0 < u → ∀ η : ℝ, 0 < η → ∃ b : ℝ, b ∈ Set.Ioo (0:ℝ) η ∧
    ∀ ζ : ℝ, 0 < ζ → ∃ (L Y : Kern), PositiveHarmonics hb ζ L ∧ ‖Y-D‖ < η ∧
      let K := b • probeMark hb w + L
      CommonProbes β (physicalF Γ β) K ∧ Y ∈ optimizerSet β (physicalF Γ β) K ∧
      ∀ᶠ n in atTop, boxLaw.real
        (excludedBox Γ β γ (shiftedMark (β^2/4) K Y) n u) ≤ u

theorem cap_ring_state (hg : 0 ≤ Γ) (hb : 0 < β) (h : γ ∈ Set.Ioo (1/4:ℝ) (1/2))
    (d : PhysicalCap Γ hb (physicalF Γ β) w D)
    (t : harmonicRowTest Γ γ hb w D) :
    physicalF Γ β (ringField β 1 D) = ringFree Γ β (ringField β 1 D) ∧
      ringState Γ β 1 D := by
  apply measured_contact hg hb h d.1
  intro u p r q
  obtain ⟨b,⟨v,k⟩,s⟩ := t u p (r/2) (half_pos q)
  obtain ⟨L,Y,l,m,_,_,j⟩ := s (r/2) (half_pos q)
  refine ⟨_,Y,?_,m.trans (half_lt_self q),j⟩
  have b1 : ‖b • probeMark hb w‖ < r/2 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos v]
    exact (mul_le_of_le_one_right v.le (probe_cap hb w)).trans_lt k
  exact (norm_add_le ..).trans_lt ((add_lt_add b1 l.1).trans_eq (add_halves _))

theorem contact_and_probes (hg : 0 ≤ Γ) (hb : 0 < β) (h : γ ∈ Set.Ioo (1/4:ℝ) (1/2))
    (t : ∀ w : ℝ, 0 < w → ∃ Y, PhysicalCap Γ hb (physicalF Γ β) w Y ∧ harmonicRowTest Γ γ hb w Y)
    (s : ∀ w : ℝ, 0 < w → ∀ Y, PhysicalCap Γ hb (physicalF Γ β) w Y →
      ringFixed Γ β (ringField β 1 Y) Y → Y = D) :
    D ∈ optimizerSet β (physicalF Γ β) 0 ∧
    physicalF Γ β (ringField β 1 D) = ringFree Γ β (ringField β 1 D) ∧
    ringState Γ β 1 D ∧
    ∀ w : ℝ, 0 < w → ∀ Y ∈ optimizerSet β (physicalF Γ β) 0,
      oscProbe β Y w ≤ oscProbe β D w := by
  have a (v : ℝ) (q : 0 < v) : PhysicalCap Γ hb (physicalF Γ β) v D ∧
      physicalF Γ β (ringField β 1 D) = ringFree Γ β (ringField β 1 D) ∧ ringState Γ β 1 D := by
    obtain ⟨Y,d,u⟩ := t v q
    have z := cap_ring_state hg hb h d u
    rw [← s v q Y d z.2.1]
    exact ⟨d,z⟩
  exact ⟨(a 1 one_pos).1.1,(a 1 one_pos).2.1,(a 1 one_pos).2.2,fun v q => (a v q).1.2.1⟩

-- REPORTS
end SK
end
end
#check SK.cap_ring_state
#print axioms SK.cap_ring_state
#check SK.contact_and_probes
#print axioms SK.contact_and_probes
