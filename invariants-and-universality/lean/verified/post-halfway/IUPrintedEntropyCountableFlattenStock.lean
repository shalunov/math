module
public import IUPrintedEntropyCountableBankStock
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
namespace InvariantsUniversality.PrintedMeasurableSetEntropy
open scoped ENNReal BigOperators Classical Topology
open Filter MeasureTheory Set
noncomputable section

namespace CountableEntropyBank
variable {X : Type*} [MeasurableSpace X] {I : Set (EntropyAllowed X)}

theorem fromIndexed {K : Type*} [Countable K] (hI : I.Nonempty)
    (J : K→EntropyAllowed X) (hJ : ∀ i,J i∈I) (p : K→ℝ≥0∞) (hp : ∑' i,p i=1) :
    ∃ B : CountableEntropyBank I,
      ∀ x, B.coverENN x = ∑' i, (J i).val.indicator (fun _=>p i) x := by
  obtain ⟨J₀,hJ₀⟩ := hI
  obtain ⟨f,hf⟩ := exists_injective_nat K
  let g (n : ℕ) (h : n∈range f) := Classical.choose h
  have hg (n : ℕ) (h : n∈range f) : f (g n h)=n := Classical.choose_spec h
  let J' (n : ℕ) := if h : n∈range f then J (g n h) else J₀
  let p' (n : ℕ) := if h : n∈range f then p (g n h) else 0
  have hK (i : K) : p' (f i)=p i ∧ J' (f i)=J i := by
    let h : f i∈range f := ⟨i,rfl⟩
    have k : g (f i) h=i := hf (hg _ _)
    dsimp [p',J']
    simp only [dite_eq_left h,k,and_self]
  have hSum (h : ℕ→ℝ≥0∞) (q : K→ℝ≥0∞)
      (h0 : ∀ n∉range f,h n=0) (h1 : ∀ j,h (f j)=q j) : ∑' n,h n=∑' j,q j := by
    refine tsum_eq_tsum_of_ne_zero_bij (fun j=>f j.val) (hf.comp Subtype.val_injective) ?_ (fun i=>h1 _)
    intro n hn
    have hz : h n≠0 := hn
    have hn' : n∈range f := by
      by_contra hne
      exact hz (h0 n hne)
    obtain ⟨j,rfl⟩ := hn'
    have hj : j∈Function.support q := by
      change q j≠0
      rwa [h1] at hz
    exact ⟨⟨j,hj⟩,rfl⟩
  have zero_p (n : ℕ) (h : n∉range f) : p' n=0 := dite_eq_right h
  refine ⟨⟨J',fun n=>by unfold J'; split_ifs <;> first | exact hJ _ | exact hJ₀,
    p',(hSum _ _ zero_p fun j=>(hK j).1).trans hp⟩,?_⟩
  intro x
  change (∑' n, (J' n).val.indicator (fun _=>p' n) x)=∑' i, (J i).val.indicator (fun _=>p i) x
  apply hSum
  · intro n hn
    rw [zero_p n hn]
    simp
  · intro j
    rw [(hK j).1,(hK j).2]

theorem ofFinite (F : FiniteEntropyBank I) :
    ∃ B : CountableEntropyBank I, ∀ x,B.cover x=F.cover x := by
  have hI : I.Nonempty := by
    by_contra h
    let _ : IsEmpty (Fin F.size) := ⟨fun j=>h ⟨F.sets j,F.allowed j⟩⟩
    have hs := F.weight_sum
    simp at hs
  have hs : ∑' j, ENNReal.ofReal (F.weight j)=1 := by
    rw [tsum_fintype,← ENNReal.ofReal_sum_of_nonneg (fun i _=>F.weight_nonneg i),F.weight_sum,ENNReal.ofReal_one]
  obtain ⟨B,hB⟩ := fromIndexed hI F.sets F.allowed (fun j=>ENNReal.ofReal (F.weight j)) hs
  refine ⟨B,fun x=>?_⟩
  unfold cover FiniteEntropyBank.cover
  rw [hB,tsum_fintype,ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro i _
    by_cases hx : x∈(F.sets i).val <;> simp [hx,ENNReal.toReal_ofReal (F.weight_nonneg i)]
  · intro i _
    by_cases hx : x∈(F.sets i).val <;> simp [hx]

theorem fromMixture (B : ℕ→CountableEntropyBank I) (p : ℕ→ℝ≥0∞)
    (hp : ∑' i,p i=1) :
    ∃ D : CountableEntropyBank I, ∀ x,D.coverENN x=∑' i,p i*(B i).coverENN x := by
  have hI : I.Nonempty := ⟨(B 0).sets 0,(B 0).allowed 0⟩
  let J (i : ℕ×ℕ) := (B i.1).sets i.2
  let q (i : ℕ×ℕ) := p i.1*(B i.1).weight i.2
  have hq : ∑' i,q i=1 := by
    rw [ENNReal.tsum_prod']
    change (∑' i, ∑' j, p i*(B i).weight j)=1
    simpa only [ENNReal.tsum_mul_left,(B _).weight_sum,mul_one] using hp
  obtain ⟨D,hD⟩ := fromIndexed hI J (fun _=>(B _).allowed _) q hq
  refine ⟨D,fun x=>?_⟩
  rw [hD,ENNReal.tsum_prod']
  apply tsum_congr
  intro i
  unfold coverENN countableMixtureCoverage
  rw [←ENNReal.tsum_mul_left]
  apply tsum_congr
  intro j
  by_cases h : x∈((B i).sets j).val <;> simp [h,J,q]

end CountableEntropyBank
end
end InvariantsUniversality.PrintedMeasurableSetEntropy

#print axioms InvariantsUniversality.PrintedMeasurableSetEntropy.CountableEntropyBank.fromIndexed
#print axioms InvariantsUniversality.PrintedMeasurableSetEntropy.CountableEntropyBank.fromMixture
