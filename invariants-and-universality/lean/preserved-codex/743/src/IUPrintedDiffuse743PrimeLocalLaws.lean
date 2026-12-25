import IUPrintedDiffuse743NativePrimeControls

/-! Local optimization on an invariant Borel intersection of control
classes, as in bridge.tex lines 576–583. The smooth code records the
entire tuple on the intersection and the prescribed defaults outside it. -/

open Set Function Filter MeasureTheory MeasurableSpace ProbabilityTheory Topology
open scoped Classical ENNReal Topology
open InvariantsUniversality.Transport.JointOptimalLaws
open InvariantsUniversality.Transport.SimultaneousImprovement

namespace InvariantsUniversality.PrimeExtension

noncomputable section

variable {I J : BitIdeal ℕ} {ι : Type*} [Countable ι] {Y : ι → Type*}
  [∀ i, MeasurableSpace (Y i)] {H : ∀ i, Setoid (Y i)}
  (f : Observation Y H (primeControlRelation I J))
  (E : ι → PrintedUniformExperiment Cantor (primeControlRelation I J))
  (c : FibreControls Y H (primeControlRelation I J) f (fun i => (E i).toLocal))

/-- The actual joint fixed-law conclusion on a specified subset of tapes. -/
def primeFixedLawsOn (S : Set Cantor) : Prop :=
  ∃ p : ∀ i, Measure (E i).toLocal.Space, (∀ i, p i ∈ (E i).toLocal.Q) ∧
    ∀ i x, x ∈ S → p i (JointSection (E i).toLocal.S x) =
      ⨆ q : (E i).toLocal.Q, q.val (JointSection (E i).toLocal.S x)

include c in
theorem prime_local_smooth_optimizer (z : ι → Cantor)
    (m : MeasurableSet (nativeControlIntersection f z)) :
    ∃ code : Cantor → Cantor, Measurable code ∧
      (∀ x y, (primeCompose I J).Rel x y → code x = code y) ∧
      (∀ x y, x ∉ nativeControlIntersection f z → y ∉ nativeControlIntersection f z →
        code x = code y) ∧
      ∀ x ∈ nativeControlIntersection f z,
        primeFixedLawsOn E {y | y ∈ nativeControlIntersection f z ∧ code y = code x} := by
  let P := primeControlRelation I J
  let S := nativeControlIntersection f z
  let r : BorelRelCopy P P := ⟨id,measurable_id,fun _ _ => Iff.rfl⟩
  have localOpt (i : ι) : ∃ k : Kernel Cantor (E i).toLocal.Space,
      (∀ x, k x ∈ (E i).toLocal.Q) ∧ (∀ x y, P.r x y → k x = k y) ∧
      ∀ x ∈ S, k x (JointSection (E i).toLocal.S x) =
        ⨆ q : (E i).toLocal.Q, q.val (JointSection (E i).toLocal.S x) := by
    obtain ⟨T,hT,hCmp⟩ := c i (f.eval i (z i))
    let := hT
    obtain ⟨k,hQ,hInv,hBest⟩ := (E i).toLocal.localSolve Cantor P r T
    refine ⟨k,hQ,hInv,?_⟩
    intro x hx
    let R := JointSection (E i).toLocal.S x
    refine le_antisymm (le_iSup (fun q : (E i).toLocal.Q => q.val R) ⟨k x,hQ x⟩) ?_
    rw [(hCmp x (hx i)).2]
    exact iSup_le fun q => hBest x q.val.val q.val.property q.property
  choose k hQ hInv hBest using localOpt
  let V := ι × Finset ℕ → ℝ≥0∞
  let v (x : Cantor) : V := fun u => k u.1 x (finiteTrace u.2)
  let d : V := fun u => (E u.1).toLocal.p₀ (finiteTrace u.2)
  have mv : Measurable v := measurable_pi_iff.mpr fun u =>
    (k u.1).measurable_coe (finiteTrace_measurable u.2)
  obtain ⟨j,mj,inj⟩ := measurable_injection_nat_bool_of_countablySeparated V
  let code := j ∘ S.piecewise v (fun _ => d)
  have inside (x : Cantor) (hx : x ∈ S) : code x = j (v x) := by
    simp only [code, comp_apply, piecewise_eq_of_mem _ _ _ hx]
  have outside (x : Cantor) (hx : x ∉ S) : code x = j d := by
    simp only [code, comp_apply, piecewise_eq_of_notMem _ _ _ hx]
  refine ⟨code,mj.comp (mv.piecewise m measurable_const),?_,
    fun x y hx hy => (outside x hx).trans (outside y hy).symm,?_⟩
  · intro x y h
    have e : x ∈ S ↔ y ∈ S := nativeControlIntersection_invariant f z h
    by_cases hx : x ∈ S
    · rw [inside x hx, inside y (e.mp hx)]
      apply congrArg j
      funext u
      exact congrArg (fun p : Measure (E u.1).toLocal.Space => p (finiteTrace u.2))
        (hInv u.1 x y h)
    · exact (outside x hx).trans (outside y (mt e.mpr hx)).symm
  · intro x hx
    refine ⟨fun i => k i x,fun i => hQ i x,?_⟩
    rintro i y ⟨hy,hxy⟩
    have eq : v x = v y := inj ((inside x hx).symm.trans (hxy.symm.trans (inside y hy)))
    have fin : IsFiniteMeasure (k i x) :=
      ⟨((E i).toLocal.prob _ (hQ i x)).trans_lt ENNReal.one_lt_top⟩
    have ek : k i x = k i y := finiteTrace_determines _ _ (fun t => congrFun eq (i,t))
    dsimp only
    rw [ek]
    exact hBest i y hy

end

#print axioms prime_local_smooth_optimizer

end InvariantsUniversality.PrimeExtension
