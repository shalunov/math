module
public import FixedMultiRootExtensionExact
public import ActualStratumDescentExact
public import FixedTorsionOutputExact
public import MultipleTorsionStratumExact

@[expose] public section
namespace InvariantsUniversality.BorelTensors
open scoped SuccessiveRoots Classical Coordinates LevelDivision.Code LevelDivision BigOperators Cardinal
open Function Set MeasureTheory Cardinal Coordinates SuccessiveRoots KunenBorel LevelDivision LevelDivision.Code
open IU.Root.Ch17.JointGroups
noncomputable section

theorem lift_guest_axis (A : Type) [AddCommGroup A] (hA : #A ≤ Cardinal.continuum) (b : Bool)
    (e : actualStratum A b →+ AxisHost b) :
    ∃ f : A →+ HurAxis,
      (b = false → ∀ a ∈ sortedTorsionModule A, f a = 0) ∧
      (∀ u : actualCut A b, f u.val = axisLift b (e (restrictStratum A b u))) := by
  cases b
  · change (A ⧸ torsionPart A) →+ RAxis at e
    let Q := QuotientAddGroup.mk' (torsionPart A)
    refine ⟨(0 : A →+ H UAxis).prod (e.comp Q),?_,fun _ => rfl⟩
    intro _ a ha
    have h : Q a = 0 := (QuotientAddGroup.eq_zero_iff (N:=torsionPart A) _).mpr ha
    change (((0 : H UAxis), e (Q a)) : HurAxis) = 0
    rw [h,map_zero]
    rfl
  · obtain ⟨f,hf⟩ := successive_roots_extend_hom (S:=UAxis) (A:=A)
      (totalTorsionAnnihilator BOrder) hA e
    refine ⟨f.prod 0,(fun h => by cases h),fun u => ?_⟩
    exact Prod.ext (hf u) rfl

set_option maxHeartbeats 900000 in
theorem fixed_multiple_torsion_stage {K : Type}
    (hk : ℵ₀ ≤ #K) (hkc : #K ≤ Cardinal.continuum) (hK : Kunen K)
    {n : ℕ} (J : Finset (Fin (n+1))) (hJ : 1 < J.card) :
    ∃ G : MultilinearMap ℤ (fun _ : Fin (n+1) => HurAxis) FixedAmbient,
      Measurable G ∧
      ∀ (A : Fin (n+1) → Type) [∀ i, AddCommGroup (A i)], (∀ i, #(A i) ≤ #K) →
      ∀ f : MultilinearMap ℤ A FixedAmbient,
        (∀ K, J ⊂ K → vanishesOn (fun i => sortedTorsionModule (A i)) f K) →
        ∃ e : ∀ i, A i →ₗ[ℤ] HurAxis,
          (∀ i ∉ J, ∀ a ∈ sortedTorsionModule (A i), e i a = 0) ∧
          ∀ x, (∀ i ∈ J, x i ∈ sortedTorsionModule (A i)) →
            G (fun i => e i (x i)) = f x := by
  let Dt := TorsionValues CantorLex
  let : StandardBorelSpace Dt := codedFinsupp_standardBorel cantorLex_measurable_lt
  have ha : Measurable (fun z : Dt × Dt => z.1+z.2) :=
    codedFinsupp_add_measurable cantorLex_measurable_lt
  have hz : Measurable (fun z : ℤ×Dt => z.1 • z.2) :=
    codedFinsupp_zsmul_measurable cantorLex_measurable_lt
  let b (i : Fin (n+1)) := decide (i∈J)
  obtain ⟨s,hs,t,ht,hst⟩ := Finset.one_lt_card.mp hJ
  obtain ⟨F,hF,hKill,hZero,hU⟩ := fixed_multiple_torsion_stratum hk hkc hK
    ha hz b hst (decide_eq_true hs) (decide_eq_true ht)
  obtain ⟨G,hG,hEq⟩ := fixed_multi_root_extension J (Nat.zero_lt_of_lt hJ) F hF hKill hZero
  let G' := (embedTorsion : Dt →+ FixedAmbient).toIntLinearMap.compMultilinearMap G
  refine ⟨G',embedTorsion_measurable.comp hG,?_⟩
  intro A _ hA f hv
  obtain ⟨g,hg⟩ := descends_actual_stratum A J f hv
  have hcnt (i : Fin (n+1)) : #(actualStratum (A i) (b i)) ≤ #K :=
    (actualStratum_size (A i) (b i)).trans (hA i)
  have hT (i : Fin (n+1)) (hi : b i = true) : IsTorsionPositive (actualStratum (A i) (b i)) := by
    rw [hi]
    exact actualStratum_torsion (A i)
  have hQ (i : Fin (n+1)) (hi : b i = false) : TorsionFreeByPositive (actualStratum (A i) (b i)) := by
    rw [hi]
    exact actualStratum_free (A i)
  let g' := (projectTorsion : FixedAmbient →+ Dt).toIntLinearMap.compMultilinearMap g
  obtain ⟨e,he⟩ := hU (fun i => actualStratum (A i) (b i)) hcnt hT hQ g'
  choose F' hF' using (fun i : Fin (n+1) => lift_guest_axis (A i) ((hA i).trans hkc) (b i) (e i))
  refine ⟨fun i => (F' i).toIntLinearMap,fun i hi a ha => (hF' i).1 (decide_eq_false hi) a ha,?_⟩
  intro x hx
  let z (i : Fin (n+1)) : actualCut (A i) (b i) :=
    ⟨x i,by
      by_cases hi : i∈J
      · have h : b i = true := decide_eq_true hi
        rw [h]
        exact hx i hi
      · have h : b i = false := decide_eq_false hi
        rw [h]
        exact Submodule.mem_top⟩
  let y (i : Fin (n+1)) := e i (restrictStratum (A i) (b i) (z i))
  have ee (i : Fin (n+1)) : F' i (x i) = axisLift (b i) (y i) := (hF' i).2 (z i)
  change embedTorsion (G (fun i => F' i (x i))) = f x
  rw [funext ee,hEq]
  -- After exact restriction the original f has a genuinely torsion input.
  change embedTorsion (F (fun i => y i)) = f x
  rw [he]
  change embedTorsion (projectTorsion (g (fun i => restrictStratum (A i) (b i) (z i)))) = f x
  rw [hg]
  exact embedProject_multilinear_at_torsion f x s (hx s hs)

end
end InvariantsUniversality.BorelTensors
#print axioms InvariantsUniversality.BorelTensors.fixed_multiple_torsion_stage

