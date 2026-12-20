module
public import SKBondBath

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {β Γ : ℝ}
variable {K D : Kern} {δ ε : ℝ}

def BondConclusion (Γ β ε r : ℝ) (K D : Kern) :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
    (bondLaw n).real (padBonds ⁻¹' badBath Γ β r K D n) ≤ Real.exp (-(n*c)) ∧
    ∀ J : Bonds n, padBonds J ∉ badBath Γ β r K D n →
      let X := shiftedMark (β^2/4) K D
      Suppressed β ε r D (correctedLaw Γ β X (padBonds J)) ∧
      Suppressed β ε r D (cavityBath Γ β X (padBonds J)) ∧
      ∀ V : History n → ℝ, Measurable V → (∀ p, |V p| ≤ n*r/4) →
        Suppressed β ε r D (reweight (cavityBath Γ β X (padBonds J)) V)

theorem selected_original (hg : 0 ≤ Γ) (hb : 0 < β) (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ K : Kern, ‖K‖ ≤ r → ∀ D ∈ optimizerSet β (physicalF Γ β) K,
      BathConclusion Γ β ε r K D ∧ BondConclusion Γ β ε r K D := by
  obtain ⟨r,p,h⟩ := selected_bath hg hb he
  refine ⟨r,p,fun K k D d => ⟨h K k D d,?_⟩⟩
  obtain ⟨c,i,b⟩ := bond_exception hg hb d p
  obtain ⟨_,_,u⟩ := h K k D d
  refine ⟨c,i,?_⟩
  filter_upwards [u,b] with n j a
  exact ⟨a,fun J => j.2 (padBonds J)⟩

theorem harmonic_baths (hg : 0 ≤ Γ) (hb : 0 < β) (w : ℝ) :
    ∃ (C : Kern) (u : ℕ → ℝ) (Y : ℕ → Kern) (L Z : ℕ → ℕ → Kern),
      PhysicalCap Γ hb (physicalF Γ β) w C ∧
      Tendsto u atTop (𝓝 0) ∧ Tendsto Y atTop (𝓝 C) ∧
      (∀ j, 0 < u j ∧ Y j ∈ optimizerSet β (physicalF Γ β) (u j • probeMark hb w) ∧
        Tendsto (L j) atTop (𝓝 0) ∧ Tendsto (Z j) atTop (𝓝 (Y j)) ∧
        ∀ i, let K := u j • probeMark hb w + L j i
             PositiveHarmonics hb (1/((i:ℝ)+1)) (L j i) ∧ CommonProbes β (physicalF Γ β) K ∧
             Z j i ∈ optimizerSet β (physicalF Γ β) K ∧
             ∀ a : ℝ, 0 < a → ProbeTail Γ β K (Z j i) a) ∧
      ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∀ᶠ j in atTop, ∀ᶠ i in atTop,
        let K := u j • probeMark hb w + L j i
        BathConclusion Γ β ε r K (Z j i) ∧ BondConclusion Γ β ε r K (Z j i) := by
  obtain ⟨C,c⟩ := probe_cap_exists hg hb (physicalF_exact hg hb) w
  obtain ⟨u,Y,t,y,p⟩ := c.2.2.2
  choose L Z l z h _tail using fun j => (p j).2.2
  refine ⟨C,u,Y,L,Z,c,t,y,fun j => ⟨(p j).1,(p j).2.1,l j,z j,fun i =>
    ⟨(h j i).1,(h j i).2.1,(h j i).2.2.1,(h j i).2.2.2.2.2⟩⟩,fun ε he => ?_⟩
  obtain ⟨r,b,q⟩ := selected_original hg hb he
  have a : Tendsto (fun j => u j • probeMark hb w) atTop (𝓝 0) := by
    simpa using t.smul_const (probeMark hb w)
  refine ⟨r,b,?_⟩
  filter_upwards [a.norm.eventually (gt_mem_nhds (by simpa using b : ‖(0:Kern)‖ < r))] with j hj
  have v := (l j).const_add (u j • probeMark hb w)
  rw [add_zero] at v
  filter_upwards [v.norm.eventually (gt_mem_nhds hj)] with i hi
  exact q _ hi.le _ (h j i).2.2.1

-- REPORTS
end SK
end
end
#check SK.selected_original
#print axioms SK.selected_original
#check SK.harmonic_baths
#print axioms SK.harmonic_baths
