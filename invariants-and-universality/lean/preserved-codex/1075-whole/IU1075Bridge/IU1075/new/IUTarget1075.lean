import IUCFW1075

/-! Join the unchanged adjustment receiver to the target exhaustion.
The source and target conull sets are deliberately kept separate. -/
namespace IU1075
open MeasureTheory MulAction IUPostPopa
open scoped ENNReal
variable {Γ G Q Ω X : Type} [Group Γ] [Countable Γ] [Group G] [Countable G]
  [Group Q] [Countable Q] [MeasurableSpace Ω] [MulAction Γ Ω] [MeasurableConstSMul Γ Ω]
  [MeasurableSpace X] [StandardBorelSpace X] [MulAction G X] [MeasurableConstSMul G X]

theorem adjustment_to_exhaustion
    (μ : Measure Ω) [IsProbabilityMeasure μ] [SMulInvariantMeasure Γ Ω μ]
    (π : G →* Q) (hπ : Function.Surjective π) (amen : Amenable π.ker) (F : Subgroup Q)
    (S : Set Ω) (hS : MeasurableSet S) (hfull : ∀ᵐ u ∂μ, u ∈ S)
    (hinv : ∀ γ : Γ, ∀ u : S, γ • u.val ∈ S)
    (f : Ω → X) (hf : Measurable fun u : S => f u.val)
    (hfib : ∀ y : X, {u ∈ S | f u = y}.Countable)
    (hstab : ∀ u : S, (stabilizer G (f u.val)).map π = F)
    (c : Γ → S → D₀ F)
    (old : ∀ γ : Γ, ∀ u : S, ∃ g : G,
      g • f u.val = f (γ • u.val) ∧ Above π F g (c γ u))
    (t : S → D₀ F) (ht : Measurable[inferInstance, ⊤] t) (ρ : Γ →* D₀ F)
    (popa : ∀ γ : Γ, ∀ u : S, c γ u = t (shift hinv γ u) * ρ γ * (t u)⁻¹) :
    ∃ f' : Ω → X, (∀ u : S, f' u.val = (lift π F hπ (t u))⁻¹ • f u.val) ∧
      Measurable (fun u : S => f' u.val) ∧ AEMeasurable f' μ ∧
      (∀ y : X, {u ∈ S | f' u = y}.Countable) ∧
      (∀ u : S, (stabilizer G (f' u.val)).map π = F) ∧
      (∀ u ∈ S, ∀ v ∈ orbit ρ.ker u, v ∈ S ∧ f' v ∈ orbit π.ker (f' u)) ∧
    ∃ T : Set X, MeasurableSet T ∧ (∀ g : π.ker, ∀ y ∈ T, g • y ∈ T) ∧
      (∀ᵐ u ∂μ, f' u ∈ T) ∧ (∀ᵐ y ∂μ.map f', y ∈ T) ∧
      (∀ (a : ℕ → π.ker) (w : ℕ → ℝ≥0∞),
        ∀ᵐ y ∂Measure.sum (fun i => w i • (μ.map f').map (fun x => a i • x)), y ∈ T) ∧
    ∃ R : ℕ → X → X → Prop,
      (∀ n, MeasurableSet {p : X × X | R n p.1 p.2}) ∧
      (∀ n x, R n x x ↔ x ∈ T) ∧
      (∀ n x y, R n x y → R n y x) ∧
      (∀ n x y z, R n x y → R n y z → R n x z) ∧
      (∀ n x, {y | R n x y}.Finite) ∧
      (∀ n x y, R n x y → R (n+1) x y) ∧
      ∀ x y, (∃ n, R n x y) ↔ x ∈ T ∧ y ∈ T ∧ y ∈ orbit π.ker x := by
  obtain ⟨_,_,w,_,_,_,eq,mf,fib,stab,_,_,orb,_⟩ :=
    IUPostPopa.receive μ π hπ F S hS hfull hinv f hf hfib hstab c old t ht ρ popa
  let f' : Ω → X := fun u => (w u)⁻¹ • f u
  have mae : AEMeasurable f' μ := by
    obtain ⟨x,_⟩ := hfull.exists
    have m := (MeasurableEmbedding.subtype_coe hS).measurable_extend mf
      (measurable_const (a := f' x))
    exact m.aemeasurable.congr (hfull.mono fun u hu =>
      Subtype.val_injective.extend_apply _ _ (⟨u,hu⟩ : S))
  obtain ⟨T,mT,hT,inv,R,hR⟩ := CFW.hyperfinite (μ.map f') amen
  refine ⟨f',eq,mf,mae,fib,stab,orb,T,mT,inv,(ae_map_iff mae mT).mp hT,hT,?_,R,hR⟩
  intro a w
  rw [ae_iff,Measure.sum_apply_eq_zero]
  intro i
  have ma : Measurable (fun x : X => a i • x) := measurable_id.const_smul _
  have ht' : ∀ᵐ y ∂(μ.map f').map (fun x => a i • x), y ∈ T :=
    (ae_map_iff ma.aemeasurable mT).mpr (hT.mono fun y hy => inv (a i) y hy)
  rw [Measure.smul_apply,ae_iff.mp ht',smul_zero]

end IU1075
