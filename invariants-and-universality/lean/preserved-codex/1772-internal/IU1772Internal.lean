import MixedSatisfaction

/-! §17.7.2, Prescribed local failures. Internal W-name version
with pointwise interpretation of the graph-specific witnesses. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
universe u
namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name
open SparseSpectrum MixedSupport MixedSupport.Gate Internal
variable {κ : Cardinal.{u}}
open scoped Classical

structure InternalDisplays (A : GroundScale κ 0) (S : Set (Index κ))
    (d : ∀ i, Factor (A.ν i)) : Prop where
  point : ∃ W : Point (ProductOrder d), W.Prime
  preservation : Preserved (ProductOrder d)
  cofinalities : Cofinalities (ProductOrder d)
  infinite : ∀ r : Cardinal.{u}, ℵ₀ ≤ r →
    ExactPower (ProductOrder d) r (if r ∈ range A.ν then succ (succ r) else succ r) ∧
    Answer (ProductOrder d) (.unrestricted (r := r))
      (if r ∈ (fun i => succ (A.ν i)) '' S then succ r else 1)
  singular : ∀ ρ : Cardinal.{u}, ρ.IsSingular →
    (∀ r < ρ, ∃ t < ρ, ExactPower (ProductOrder d) r t) ∧
    ExactPower (ProductOrder d) ρ (succ ρ) ∧ Nonempty (Levels ρ) ∧
    ∀ l : Levels ρ,
      let t := if ℵ_ ρ.ord = ρ ∨ sSup (((fun i => succ (A.ν i)) '' S) ∩ Iio ρ) = ρ
        then succ ρ else 1
      Answer (ProductOrder d) (.ordinary l) 1 ∧
      Answer (ProductOrder d) (.bipartite l) t ∧
      Answer (ProductOrder d) (.valency l) t ∧
      Answer (ProductOrder d) (.forest l) (if ℵ_ ρ.ord = ρ then succ ρ else 1)

theorem internal_displays {A : GroundScale κ 0} {S : Set (Index κ)}
    {d : ∀ i, Factor (A.ν i)} (h : PrintedDisplays A S d) (det : Details A S d) :
    InternalDisplays A S d := by
  refine ⟨prime_exists h.inhabited,h.preservation,det.cofinalities,?_,?_⟩
  · intro r hr
    obtain ⟨power,host⟩ := h.infinite r hr
    refine ⟨power,answer fun _ ne => unrestricted_exact ?_ host ne⟩
    split
    · exact Cardinal.succ_ne_zero _
    · exact one_ne_zero
  · intro ρ hρ
    obtain ⟨sl,sch,cap,all⟩ := h.singular ρ hρ
    refine ⟨sl,sch,cap.1,?_⟩
    intro l
    let t := if ℵ_ ρ.ord = ρ ∨ sSup (((fun i => succ (A.ν i)) '' S) ∩ Iio ρ) = ρ
      then succ ρ else 1
    have ht : t ≠ 0 := by unfold t; split; exact Cardinal.succ_ne_zero _; exact one_ne_zero
    refine ⟨answer ?_,answer ?_,answer ?_,answer ?_⟩
    · intro a ne
      exact exact_of_number one_ne_zero ((numbers l a).1.trans (all l a ne).1)
    · intro a ne
      obtain ⟨_,e,v,_⟩ := all l a ne
      exact exact_of_number ht ((numbers l a).2.2.1.trans (e.trans v))
    · intro a ne
      exact exact_of_number ht ((numbers l a).2.1.trans (all l a ne).2.2.1)
    · intro a ne
      refine exact_of_number ?_ ((numbers l a).2.2.2.trans (all l a ne).2.2.2)
      split
      · exact Cardinal.succ_ne_zero _
      · exact one_ne_zero

/-- All five internal minima on the identical full product, including
the original locked-row and simultaneous source guarantees. -/
theorem uni_val_mixed_internal
    (gch : ∀ a : Cardinal.{u}, ℵ₀ ≤ a → (2 : Cardinal) ^ a = succ a)
    (hκ : κ.IsSingular) (ν : Index κ → Cardinal.{u})
    (reg : ∀ i, (ν i).IsRegular) (below : ∀ i, ν i < κ)
    (cof : ∀ b < κ, ∃ i, b < ν i)
    (first : ∀ i, (∀ j, i ≤ j) → κ.ord.cof < ν i)
    (space : Spacing ν) (S : Set (Index κ)) :
    ∃ A : GroundScale κ 0, A.ν = ν ∧ ∃ d, OnSites A S gch d ∧
      PrintedDisplays A S d ∧ Details A S d ∧ GateConclusions A S gch d ∧
      Simultaneous A S gch d ∧ OriginalSources A S gch d ∧ InternalDisplays A S d := by
  obtain ⟨A,e,d,s,p,t,g,sim,orig⟩ := uni_val_mixed gch hκ ν reg below cof first space S
  exact ⟨A,e,d,s,p,t,g,sim,orig,internal_displays p t⟩

end MixedBV
end
