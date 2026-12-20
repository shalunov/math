module
public import SKColdPeriodizedMeshAction

@[expose] public section
noncomputable section
open Finset Set
open scoped BigOperators Classical ENNReal
namespace SKCold.Current

variable {I : Type} [Fintype I] {r D : ℕ} [NeZero r]

abbrev nonLoop (r : ℕ) (d : I → ℕ) := {i : I // (d i : ZMod r) ≠ 0}

def physicalPeriodAction (d : I → ℕ) (J : I → ℝ) (σ : ZMod r → Parity) : ℝ :=
  (∑ a, ∑ b, spinChar (σ a)*periodizedRange (fun i => (d i:ZMod r)) J a b*spinChar (σ b))/2

def loopConstant (r : ℕ) (d : I → ℕ) (J : I → ℝ) : ℝ :=
  (r:ℝ)*∑ i : {i : I // ¬(d i : ZMod r) ≠ 0}, J i.val

def nonLoopOrbit (d : I → ℕ) : PeriodicLabels r (nonLoop r d) → Orbit r :=
  periodOrbit (fun i => d i.val)

def nonLoopTag (d : I → ℕ) : PeriodicLabels r (nonLoop r d) → I := fun i => i.2.val

theorem physicalPeriodAction_noLoops (d : I → ℕ) (J : I → ℝ) (σ : ZMod r → Parity) :
    physicalPeriodAction d J σ =
      bondAction (Orbit.start ∘ nonLoopOrbit d) (Orbit.finish ∘ nonLoopOrbit d)
        (J ∘ nonLoopTag d) σ + loopConstant r d J := by
  unfold physicalPeriodAction
  rw [←periodicOrbit_bondAction]
  unfold bondAction
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  have hr (a : ZMod r) : (∑ i : I,J i*spinChar (σ a+σ (a+(d i:ZMod r)))) =
      (∑ i : nonLoop r d,J i.val*spinChar (σ a+σ (a+(d i.val:ZMod r)))) +
      ∑ i : {i : I // ¬(d i : ZMod r) ≠ 0}, J i.val := by
    rw [←Fintype.sum_subtype_add_sum_subtype (fun i : I => (d i : ZMod r)≠0)
      (fun i => J i*spinChar (σ a+σ (a+(d i:ZMod r))))]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    have hi : (d i.val : ZMod r)=0 := not_ne_iff.mp i.property
    rw [hi,add_zero,addSelf,spinChar_zero,mul_one]
  have h :
      (∑ a : ZMod r, ∑ i : I, J i*spinChar (σ a+σ (a+(d i:ZMod r)))) =
      (∑ a : ZMod r,∑ i : nonLoop r d,J i.val*spinChar (σ a+σ (a+(d i.val:ZMod r)))) +
      loopConstant r d J := by
    simp_rw [hr,Finset.sum_add_distrib]
    simp [loopConstant,nsmul_eq_mul]
  exact h

theorem spinExpect_ignore_constant {G : Type} [Fintype G]
    (H : (G → Parity) → ℝ) (A : G → Parity) (c : ℝ) :
    spinExpect (fun σ => H σ+c) A=spinExpect H A := by
  have h (B : G → Parity) :
      spinPartition (fun σ => H σ+c) B=Real.exp c*spinPartition H B := by
    unfold spinPartition
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    rw [Real.exp_add]
    ring
  unfold spinExpect
  rw [h A,h 0,mul_div_mul_left _ _ (Real.exp_pos _).ne']

/-- Exact normalized finite-displacement physical cyclic cover, with the
original periodized ordered half-action on the left. All d divisible by r
drop only as a spin-independent loop weight. Original line labels of those
displacements are still present on the right. -/
theorem normalized_periodized_cutoff_cover (d : I → ℕ) (hd : ∀ i,d i≤D)
    {J : I → ℝ} (hJ : ∀ i,0≤J i) (b : ZMod r) :
    let lineJ := fun e : LineIndex I r D =>
      if (finiteLineLabels I r D e).1.2=d (finiteLineLabels I r D e).2
      then J (finiteLineLabels I r D e).2 else 0
    ENNReal.ofReal (spinExpect (physicalPeriodAction d J) (endpointParity 0 b)) ≤
        ∑' z : {z : ℤ // project r z=b}, lineWindingExpectation lineJ z.val := by
  let coup := fun k i => if k=d i then J i else 0
  have hc (k : ℕ) (i : I) : 0≤coup k i := by
    unfold coup
    split
    · exact hJ i
    · exact le_rfl
  have hlo (e : PeriodicLabels r (nonLoop r d)) :
      (nonLoopOrbit d e).finish ≠ (nonLoopOrbit d e).start := by
    change e.1+(d e.2.val:ZMod r)≠e.1
    intro h
    exact e.2.property (add_left_cancel (h.trans (add_zero e.1).symm))
  have hi : Function.Injective (fun e : PeriodicLabels r (nonLoop r d) =>
      (nonLoopOrbit d e,nonLoopTag d e)) := by
    intro a c h
    exact Prod.ext (congrArg (fun p : Orbit r × I => p.1.start) h)
      (Subtype.ext (congrArg (fun p : Orbit r × I => p.2) h))
  have h := normalized_finite_lattice_cover (nonLoopOrbit d) (nonLoopTag d) hlo hi
    (D := D) (fun e => hd e.2.val) coup hc b
  have hp : physicalPeriodAction d J =
      fun σ => bondAction (Orbit.start ∘ nonLoopOrbit d) (Orbit.finish ∘ nonLoopOrbit d)
        (J ∘ nonLoopTag d) σ + loopConstant r d J :=
    funext (physicalPeriodAction_noLoops d J)
  rw [hp,spinExpect_ignore_constant]
  simpa only [coup,nonLoopOrbit,nonLoopTag,periodOrbit,if_pos rfl,Function.comp_def] using h

end SKCold.Current
end

#print axioms SKCold.Current.physicalPeriodAction_noLoops
#print axioms SKCold.Current.normalized_periodized_cutoff_cover
