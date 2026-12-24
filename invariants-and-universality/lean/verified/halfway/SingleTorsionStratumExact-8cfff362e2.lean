module
public import SingleAnchorCompletionExact
public import FixedCharacterTensorExact
public import TorsionValueEmbeddingExact
public import LabeledFreeFamilyExact
public import IntegerWordLiftExact
public import BorelLeastOrderExact
public import FixedBorelCyclicGeneratorExact

@[expose] public section
namespace InvariantsUniversality.BorelTensors
open scoped Classical BigOperators LevelDivision.Code LevelDivision Cardinal
open Function Set MeasureTheory Cardinal Coordinates SuccessiveRoots KunenBorel LevelDivision LevelDivision.Code
open IU.Root.Ch17.JointGroups
noncomputable section

set_option maxHeartbeats 800000 in
theorem fixed_single_torsion_stratum {K D : Type} [AddCommGroup D] [MeasurableSpace D]
    [StandardBorelSpace D] (hk : ℵ₀ ≤ #K) (hkc : #K ≤ Cardinal.continuum) (hK : Kunen K)
    (hdiv : DivisibleAbelian D) (ha : Measurable (fun z : D×D => z.1+z.2))
    (hs : Measurable (fun z : ℤ×D => z.1 • z.2)) (n : ℕ) :
    ∃ G : TorsionValues CantorLex →ₗ[ℤ] MultilinearMap ℤ (fun _ : Fin n => FactorialCompletion CantorLex) D,
      Measurable (fun q : TorsionValues CantorLex × (Fin n→FactorialCompletion CantorLex) => G q.1 q.2) ∧
      ∀ (A : Type) [AddCommGroup A] (Q : Fin n → Type) [∀ i, AddCommGroup (Q i)],
      #A ≤ #K → (∀ i, #(Q i) ≤ #K) → IsTorsionPositive A → (∀ i, TorsionFreeByPositive (Q i)) →
      ∀ f : A →ₗ[ℤ] MultilinearMap ℤ Q D,
      ∃ a : A →+ TorsionValues CantorLex, ∃ b : ∀ i, Q i →+ FactorialCompletion CantorLex,
        ∀ t x, G (a t) (fun i => b i (x i)) = f t x := by
  let S := TorsionValues CantorLex
  let : StandardBorelSpace S := codedFinsupp_standardBorel cantorLex_measurable_lt
  obtain ⟨T,hT,hTU⟩ := fixed_characterTensor (C:=RationalCircle) hk hkc hK ha hs n
  have ht (x : S) : ∃ m : ℕ, 0 < m ∧ m • x = 0 := torsionValues_have_order x
  let order := leastPositiveAnnihilator ht
  have hp (x : S) : 0 < order x := (leastPositiveAnnihilator_spec ht x).1
  have hkill (x : S) : order x • x = 0 := (leastPositiveAnnihilator_spec ht x).2
  have ho : Measurable order :=
    leastPositiveAnnihilator_measurable (codedFinsupp_add_measurable cantorLex_measurable_lt) ht
  obtain ⟨G,hG,hread⟩ := one_anchor_completion (characterTensor n T) hT order ho hp hkill
  refine ⟨G,hG,?_⟩
  intro A _ Q _ hA hQ hAT hQT f
  let I := (#K).ord.ToType
  obtain ⟨e,he⟩ := torsionValues_embedding hA hAT
  have hi : #I ≤ #K := (Cardinal.mk_ord_toType _).le
  let b₀ (i : Fin n) := (labeled_free_basis_exists hk (hQ i)).choose
  let J (i : Fin n) := Σ p, (b₀ i).index p
  have hj (i : Fin n) : #(J i) ≤ #K := (labeled_free_basis_exists hk (hQ i)).choose_spec
  let L (i : Fin n) (j : J i) : Q i := (b₀ i).lift j.1 j.2
  let F (j : ∀ i, J i) : A →+ D :=
    AddMonoidHom.mk' (fun x => f x (fun i => L i (j i))) (fun x y =>
      DFunLike.congr_fun (map_add f x y) _)
  choose F' hF' using (fun j : (∀ i, J i) => divisible_extend hdiv e he (F j))
  let c (j : ∀ i, J i) (a : I) : CharacterCode RationalCircle D :=
    (characterCodeEquiv _ _).symm ((F' j).comp (Finsupp.singleAddHom a))
  obtain ⟨k,l,hkl⟩ := hTU I J hi hj c
  let a := (Finsupp.mapDomain.addMonoidHom k).comp e
  let b (i : Fin n) := homToR (hQT i) (primeFamilyRelabel (b₀ i) (l i))
  refine ⟨a,b,fun t x => ?_⟩
  obtain ⟨m,hm,htm⟩ := hAT t
  have hma : m • a t = 0 := by rw [← map_nsmul,htm,map_zero]
  rw [hread (a t) m hm hma,characterTensor_value]
  choose w hw hwq using (fun i : Fin n =>
    labeled_free_family_lift (hQT i) (b₀ i) (l i) m hm (x i))
  have hw' : (fun i => freeTruncation m hm (b i (x i))) =
      fun i => Finsupp.mapDomain (l i) (w i) := funext fun i => (hw i).symm
  rw [hw']
  have hTg (j : ∀ i, J i) :
      charWordEval (T (fun i => l i (j i))) (a t) = f t (fun i => L i (j i)) := by
    change charWordEval (T (fun i => l i (j i))) (Finsupp.mapDomain k (e t)) = F j t
    rw [← hF' j t]
    generalize e t = y
    induction y using Finsupp.induction_linear with
    | zero => rw [Finsupp.mapDomain_zero,map_zero,map_zero]
    | add a b ha hb => rw [Finsupp.mapDomain_add,map_add,map_add,ha,hb]
    | single i u =>
      rw [Finsupp.mapDomain_single]
      change Finsupp.liftAddHom (fun a => characterCodeEquiv _ _ (T (fun i => l i (j i)) a))
        (Finsupp.single (k i) u) = F' j (Finsupp.single i u)
      rw [Finsupp.liftAddHom_apply_single,hkl]
      rfl
  rw [integerWordTensor_read_lifts (fun i => l i) L (f t) _ hTg]
  apply killed_linear_form_congr (f t) m
  · intro y
    have e := DFunLike.congr_fun (map_nsmul f m t) y
    change f (m • t) y = m • f t y at e
    rw [htm,map_zero,zero_apply] at e
    exact e.symm
  · intro i
    obtain ⟨d,hd⟩ := quotientMod_eq_iff.mp (hwq i)
    exact ⟨d,hd.symm⟩

end
end InvariantsUniversality.BorelTensors
#print axioms InvariantsUniversality.BorelTensors.fixed_single_torsion_stratum
