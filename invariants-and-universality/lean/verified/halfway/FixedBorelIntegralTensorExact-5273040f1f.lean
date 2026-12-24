module
public import FixedZeroSingleStagesExact
public import FixedMultipleTorsionStageExact

@[expose] public section
namespace InvariantsUniversality.BorelTensors
open scoped Classical Coordinates LevelDivision.Code LevelDivision SuccessiveRoots BigOperators Cardinal
open Function Set MeasureTheory Cardinal Coordinates SuccessiveRoots KunenBorel LevelDivision LevelDivision.Code
open IU.Root.Ch17.JointGroups
noncomputable section

abbrev StratumHost := RationalAxis × (OneTorsionAxis × HurAxis)

scoped instance stratumHost_measurable : MeasurableSpace StratumHost := by
  change MeasurableSpace ((CantorLex →₀ ℚ) ×
    ((TorsionValues CantorLex × RAxis) × (H UAxis × RAxis)))
  infer_instance

def rationalRead : StratumHost →ₗ[ℤ] RationalAxis :=
  (AddMonoidHom.mk' (fun z : StratumHost => z.1) (fun _ _ => rfl)).toIntLinearMap
def rationalPut : RationalAxis →ₗ[ℤ] StratumHost :=
  (AddMonoidHom.mk' (fun a : RationalAxis => ((a,0) : StratumHost)) (fun _ _ => by simp only [Prod.mk_add_mk,zero_add])).toIntLinearMap
def oneTorsionRead : StratumHost →ₗ[ℤ] OneTorsionAxis :=
  (AddMonoidHom.mk' (fun z : StratumHost => z.2.1) (fun _ _ => rfl)).toIntLinearMap
def oneTorsionPut : OneTorsionAxis →ₗ[ℤ] StratumHost :=
  (AddMonoidHom.mk' (fun a : OneTorsionAxis => ((0,a,0) : StratumHost)) (fun _ _ => by simp only [Prod.mk_add_mk,zero_add])).toIntLinearMap
def multipleTorsionRead : StratumHost →ₗ[ℤ] HurAxis :=
  (AddMonoidHom.mk' (fun z : StratumHost => z.2.2) (fun _ _ => rfl)).toIntLinearMap
def multipleTorsionPut : HurAxis →ₗ[ℤ] StratumHost :=
  (AddMonoidHom.mk' (fun a : HurAxis => ((0,0,a) : StratumHost)) (fun _ _ => by simp only [Prod.mk_add_mk,zero_add])).toIntLinearMap

def StageLaw (K : Type) {n : ℕ} {Y : Type} [AddCommGroup Y] (J : Finset (Fin (n+1)))
    (G : MultilinearMap ℤ (fun _ : Fin (n+1) => Y) FixedAmbient) : Prop :=
    ∀ (A : Fin (n+1) → Type) [∀ i, AddCommGroup (A i)], (∀ i, #(A i) ≤ #K) →
    ∀ f : MultilinearMap ℤ A FixedAmbient,
      (∀ K, J ⊂ K → vanishesOn (fun i => sortedTorsionModule (A i)) f K) →
      ∃ e : ∀ i, A i →ₗ[ℤ] Y,
        (∀ i ∉ J, ∀ a ∈ sortedTorsionModule (A i), e i a=0) ∧
        ∀ x, (∀ i ∈ J, x i ∈ sortedTorsionModule (A i)) →
          G (fun i => e i (x i)) = f x

theorem StageLaw.enlarge {K : Type} {n : ℕ} {Y V : Type} [AddCommGroup Y] [AddCommGroup V]
    {J : Finset (Fin (n+1))} {G : MultilinearMap ℤ (fun _ : Fin (n+1) => Y) FixedAmbient}
    (h : StageLaw K J G) (read : V →ₗ[ℤ] Y) (put : Y →ₗ[ℤ] V)
    (hput : LeftInverse read put) :
    StageLaw K J (G.compLinearMap (fun _ => read)) := by
  unfold StageLaw at *
  intro A _ hA f hf
  obtain ⟨e,he,hf'⟩ := h A hA f hf
  refine ⟨fun i => put.comp (e i),?_,?_⟩
  · intro i hi a ha
    change put (e i a) = 0
    rw [he i hi a ha,map_zero]
  · intro x hx
    change G (fun i => read (put (e i (x i)))) = f x
    exact (congrArg G (funext fun i => hput (e i (x i)))).trans (hf' x hx)

theorem fixed_borel_stage {K : Type}
    (hk : ℵ₀ ≤ #K) (hkc : #K ≤ Cardinal.continuum) (hK : Kunen K)
    {n : ℕ} (J : Finset (Fin (n+1))) :
    ∃ G : MultilinearMap ℤ (fun _ : Fin (n+1) => StratumHost) FixedAmbient,
      Measurable G ∧ StageLaw K J G := by
  by_cases h0 : J=∅
  · subst J
    obtain ⟨G,hG,hF⟩ := fixed_zero_torsion_stage hk hkc hK n
    have hL : StageLaw K ∅ G := by
      intro A _ hA f hf
      obtain ⟨e,hd,he⟩ := hF A hA f hf
      exact ⟨e,fun i _ a ha => hd i a ha,fun x _ => he x⟩
    refine ⟨G.compLinearMap (fun _ => rationalRead),?_,hL.enlarge rationalRead rationalPut (fun _ => rfl)⟩
    exact hG.comp (Measurable.of_eval fun i => (measurable_pi_apply i).fst)
  · by_cases h1 : J.card=1
    · obtain ⟨p,rfl⟩ := Finset.card_eq_one.mp h1
      obtain ⟨G,hG,hL⟩ := fixed_single_torsion_stage hk hkc hK p
      refine ⟨G.compLinearMap (fun _ => oneTorsionRead),?_,
        StageLaw.enlarge hL oneTorsionRead oneTorsionPut (fun _ => rfl)⟩
      exact hG.comp (Measurable.of_eval fun i => (measurable_pi_apply i).snd.fst)
    · have hJ : 1<J.card := by
        have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
        omega
      obtain ⟨G,hG,hL⟩ := fixed_multiple_torsion_stage hk hkc hK J hJ
      refine ⟨G.compLinearMap (fun _ => multipleTorsionRead),?_,
        StageLaw.enlarge hL multipleTorsionRead multipleTorsionPut (fun _ => rfl)⟩
      exact hG.comp (Measurable.of_eval fun i => (measurable_pi_apply i).snd.snd)

abbrev TensorInput (n : ℕ) := (Finset (Fin (n+1)) → StratumHost) × FixedAmbient

scoped instance tensorInput_measurable (n : ℕ) : MeasurableSpace (TensorInput n) := by
  change MeasurableSpace ((Finset (Fin (n+1)) → StratumHost) × FixedAmbient)
  exact Prod.instMeasurableSpace

theorem fixed_borel_integral_tensor {K : Type}
    (hk : ℵ₀ ≤ #K) (hkc : #K ≤ Cardinal.continuum) (hK : Kunen K) (n : ℕ) :
    ∃ F : MultilinearMap ℤ (fun _ : Fin (n+1) => TensorInput n) FixedAmbient,
      Measurable F ∧
      ∀ (A : Fin (n+1) → Type) [∀ i, AddCommGroup (A i)], (∀ i, #(A i) ≤ #K) →
      ∀ f : MultilinearMap ℤ A FixedAmbient,
        ∃ e : ∀ i, A i →ₗ[ℤ] TensorInput n,
          (∀ i, Injective (e i)) ∧ ∀ x, F (fun i => e i (x i)) = f x := by
  choose G hG hU using (fun J : Finset (Fin (n+1)) => fixed_borel_stage hk hkc hK J)
  let W := TensorInput n
  let pr (J : Finset (Fin (n+1))) : W →ₗ[ℤ] StratumHost :=
    (AddMonoidHom.mk' (fun z : W => z.1 J) (fun _ _ => rfl)).toIntLinearMap
  let Q (J : Finset (Fin (n+1))) := (G J).compLinearMap (fun _ => pr J)
  let F := ∑ J : Finset (Fin (n+1)), Q J
  have hQ (J : Finset (Fin (n+1))) : Measurable (Q J : (Fin (n+1) → W) → FixedAmbient) :=
    (hG J).comp (Measurable.of_eval (fun i => (measurable_pi_apply J).comp (measurable_pi_apply i).fst))
  have hm (s : Finset (Finset (Fin (n+1)))) :
      Measurable (fun x : Fin (n+1) → W => ∑ J ∈ s, Q J x) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact measurable_const
    | insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      exact fixedAmbient_add.comp ((hQ j).prodMk ih)
  refine ⟨F,?_,?_⟩
  · have ee : (F : (Fin (n+1)→W) → FixedAmbient) = fun x => ∑ J : Finset (Fin (n+1)), Q J x :=
      funext fun x => sum_apply _ _ _
    rw [ee]
    exact hm Finset.univ
  · intro A _ hA f
    have hStage : StageReceiver (fun i => sortedTorsionModule (A i)) G :=
      fun J g h => hU J A hA g h
    obtain ⟨e,he⟩ := assemble_stratum_receivers (fun i => sortedTorsionModule (A i)) G hStage f
    choose d hd using fun i : Fin (n+1) => fixedAmbient_embedding (A i) ((hA i).trans hkc)
    let E (i : Fin (n+1)) : A i →ₗ[ℤ] W :=
      (AddMonoidHom.mk' (fun x : A i => ((fun J => e J i x),d i x)) (fun x y => by
        apply Prod.ext
        · funext J; exact map_add (e J i) x y
        · exact map_add (d i) x y)).toIntLinearMap
    refine ⟨E,fun i x y h => (hd i) (congrArg Prod.snd h),?_⟩
    intro x
    change F (fun i => E i (x i)) = f x
    rw [show F = ∑ J : Finset (Fin (n+1)), Q J from rfl,sum_apply]
    exact (he x).symm

end
end InvariantsUniversality.BorelTensors
#print axioms InvariantsUniversality.BorelTensors.fixed_borel_integral_tensor

