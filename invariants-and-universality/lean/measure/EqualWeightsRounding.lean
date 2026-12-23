module
public import BestApproximations
public import PackingFiniteAndAtomic
public import AlgebraicIdeals
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import Mathlib.Analysis.SpecificLimits.Basic
import all BestApproximations
import all PackingFiniteAndAtomic
import all OptimalDomination
public section
namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open Set Function Filter
open scoped BigOperators ENNReal
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 600000

theorem rounding_choose_top_finset {ι : Type*} [Fintype ι] (f : ι→ℝ)
    (s : ℕ) (hs : s≤Fintype.card ι) :
    ∃ A : Finset ι, A.card=s ∧ ∀ i∈A, ∀ j∉A, f j≤f i := by
  classical
  have hC : (Finset.univ : Finset ι).powersetCard s |>.Nonempty := by
    rw [Finset.powersetCard_nonempty]
    simpa using hs
  obtain ⟨A,hA,hMax⟩ := Finset.exists_max_image ((Finset.univ : Finset ι).powersetCard s)
    (fun A => ∑ j∈A,f j) hC
  have hAC := (Finset.mem_powersetCard.mp hA).2
  refine ⟨A,hAC,?_⟩
  intro i hi j hj
  let B := insert j (A.erase i)
  have hji : j∉A.erase i := fun h => hj (Finset.mem_erase.mp h).2
  have hB : B∈(Finset.univ : Finset ι).powersetCard s := by
    apply Finset.mem_powersetCard.mpr
    exact ⟨Finset.subset_univ _,by
      rw [Finset.card_insert_of_notMem hji,Finset.card_erase_of_mem hi,← hAC]
      have ha : 0<A.card := Finset.card_pos.mpr ⟨i,hi⟩
      omega⟩
  have h := hMax B hB
  rw [show (∑ k∈B,f k)=f j+∑ k∈A.erase i,f k from Finset.sum_insert hji,
    ← Finset.add_sum_erase _ _ hi] at h
  linarith

theorem rounding_high_subset_average {ι : Type*} [Fintype ι] (f : ι→ℝ)
    (A : Finset ι) (hA : ∀ i∈A, ∀ j∉A, f j≤f i) :
    (A.card:ℝ)*(∑ j,f j)≤(Fintype.card ι:ℝ)*(∑ i∈A,f i) := by
  classical
  have hCross : ∑ i∈A, ∑ j∈Aᶜ,f j ≤ ∑ i∈A, ∑ j∈Aᶜ,f i :=
    Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (fun j hj => hA i hi j (Finset.mem_compl.mp hj)))
  simp only [Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum] at hCross
  have hadd : (∑ i∈A,f i)+(∑ j∈Aᶜ,f j)=∑ j,f j := Finset.sum_add_sum_compl _ _
  have hCard : A.card+(Aᶜ).card=Fintype.card ι := by
    have hAc : A.card≤Fintype.card ι := Finset.card_le_univ A
    rw [Finset.card_compl]
    omega
  have hCardR : (A.card:ℝ)+((Aᶜ).card:ℝ)=(Fintype.card ι:ℝ) := by exact_mod_cast hCard
  rw [← hadd,← hCardR, mul_add,add_mul]
  linarith

def equalSlotLossCandidate (n K s : ℕ) : ℝ :=
  (s:ℝ)*((K:ℝ)-(s:ℝ))/((n:ℝ)*(K:ℝ))

def equalSlotLoss (n K : ℕ) : ℝ :=
  equalSlotLossCandidate n K (min n (K/2))

theorem equalSlotLossCandidate_le (n K s : ℕ) (hn : 0<n) (hK : 0<K) (hs : s≤n)
    (_hKs : s<K) : equalSlotLossCandidate n K s ≤ equalSlotLoss n K := by
  let t := min n (K/2)
  have hd : (0:ℝ)<(n:ℝ)*(K:ℝ) := mul_pos (by exact_mod_cast hn) (by exact_mod_cast hK)
  apply (div_le_div_iff_of_pos_right hd).mpr
  change (s:ℝ)*((K:ℝ)-(s:ℝ))≤(t:ℝ)*((K:ℝ)-(t:ℝ))
  by_cases hst : s≤t
  · have h1 : (0:ℝ)≤(t:ℝ)-(s:ℝ) := sub_nonneg.mpr (by exact_mod_cast hst)
    have h2I : s+t≤K := by dsimp [t] at *; omega
    have h2 : (0:ℝ)≤(K:ℝ)-(s:ℝ)-(t:ℝ) := by
      have h2R : (s:ℝ)+(t:ℝ)≤(K:ℝ) := by exact_mod_cast h2I
      linarith
    nlinarith [mul_nonneg h1 h2]
  · have h1 : (0:ℝ)≤(s:ℝ)-(t:ℝ) := sub_nonneg.mpr (by exact_mod_cast (le_of_not_ge hst))
    have h2I : K≤s+t := by dsimp [t] at *; omega
    have h2 : (0:ℝ)≤(s:ℝ)+(t:ℝ)-(K:ℝ) := by
      have h2R : (K:ℝ)≤(s:ℝ)+(t:ℝ) := by exact_mod_cast h2I
      linarith
    nlinarith [mul_nonneg h1 h2]

theorem equalSlotLoss_is_printed_max (n K : ℕ) (hn : 0<n) (hK : 0<K) :
    IsGreatest (equalSlotLossCandidate n K '' Set.Iic (min n (K-1))) (equalSlotLoss n K) := by
  constructor
  · refine ⟨min n (K/2),?_ ,rfl⟩
    change min n (K/2)≤min n (K-1)
    omega
  · rintro _ ⟨s,hs,rfl⟩
    change s≤min n (K-1) at hs
    exact equalSlotLossCandidate_le n K s hn hK (hs.trans (min_le_left _ _)) (by omega)

#print axioms rounding_choose_top_finset
#print axioms rounding_high_subset_average
#print axioms equalSlotLoss_is_printed_max

def integerSlotOverlap {K : ℕ} (u : Fin K→ℝ) (r : Fin K→ℕ) : ℝ :=
  ∑ i, min (u i) (r i:ℝ)

theorem rounding_integerSlots_find (n K : ℕ) (hn : 0<n) (hK : 0<K)
    (u : Fin K→ℝ) (hu : ∀ i, 0≤u i) (hSum : ∑ i,u i=(n:ℝ)) :
    ∃ r : Fin K→ℕ, (∑ i,r i)=n ∧
      (n:ℝ)-integerSlotOverlap u r ≤ (n:ℝ)*equalSlotLoss n K := by
  classical
  let a (i : Fin K) := ⌊u i⌋₊
  let f (i : Fin K) : ℝ := u i-(a i:ℝ)
  have ha (i : Fin K) : (a i:ℝ)≤u i := Nat.floor_le (hu i)
  have hf0 (i : Fin K) : 0≤f i := sub_nonneg.mpr (ha i)
  have hf1 (i : Fin K) : f i<1 := by
    have h := Nat.lt_floor_add_one (u i)
    change u i < (a i:ℝ)+1 at h
    linarith
  have hA : (∑ i,a i)≤n := by exact_mod_cast ((Finset.sum_le_sum fun i _ => ha i).trans_eq hSum)
  let s := n-∑ i,a i
  have hS (i : Fin K) : (a i:ℝ)+f i=u i := by simp [f]
  have hsEq : (∑ i,f i)=(s:ℝ) := by
    have e : (s:ℝ)=(n:ℝ)-(∑ i,a i:ℕ) := by exact_mod_cast Nat.cast_sub (R:=ℝ) hA
    simp only [f,Finset.sum_sub_distrib,hSum,e,Nat.cast_sum]
  have hsN : s≤n := Nat.sub_le ..
  have hsK : s<K := by
    have he : (∑ i,f i)<∑ i : Fin K,(1:ℝ) := by
      letI : NeZero K := ⟨Nat.ne_of_gt hK⟩
      exact Finset.sum_lt_sum_of_nonempty (s := Finset.univ) Finset.univ_nonempty (fun i _ => hf1 i)
    rw [hsEq] at he
    exact_mod_cast (show (s:ℝ)<K from by simpa using he)
  obtain ⟨B,hB,hTop⟩ := rounding_choose_top_finset f s (by simpa using hsK.le)
  let r (i : Fin K) : ℕ := a i + if i∈B then 1 else 0
  have hr : ∑ i,r i=n := by
    simp only [r,Finset.sum_add_distrib,Finset.sum_boole,Finset.filter_mem_eq_inter,Finset.univ_inter,
      hB,s]
    exact Nat.add_sub_of_le hA
  have hScore : integerSlotOverlap u r = (∑ i,a i:ℕ)+(∑ i∈B,f i) := by
    unfold integerSlotOverlap
    have he (i : Fin K) : min (u i) (r i:ℝ) = (a i:ℝ)+(if i∈B then f i else 0) := by
      by_cases h : i∈B
      · simp only [r,h,↓reduceIte,Nat.cast_add,Nat.cast_one]
        exact (min_eq_left (by unfold f at hf1; linarith [hf1 i])).trans (hS i).symm
      · simp [r,h,min_eq_right (ha i)]
    simp_rw [he]
    rw [Finset.sum_add_distrib,← Nat.cast_sum,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  have hh := rounding_high_subset_average f B hTop
  rw [hB,hsEq,Fintype.card_fin] at hh
  have hkR : (0:ℝ)<K := by exact_mod_cast hK
  have hh' : (s:ℝ)*(s:ℝ)/(K:ℝ)≤∑ i∈B,f i := (div_le_iff₀ hkR).mpr (hh.trans_eq (mul_comm _ _))
  have hSN : (s:ℝ)+(∑ i,a i:ℕ)=(n:ℝ) := by exact_mod_cast Nat.sub_add_cancel hA
  have hc : (s:ℝ)-(s:ℝ)*(s:ℝ)/(K:ℝ) = (n:ℝ)*equalSlotLossCandidate n K s := by
    unfold equalSlotLossCandidate
    have hnR : (n:ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt hn
    field_simp
  refine ⟨r,hr,?_⟩
  calc
    _ ≤ (s:ℝ)-(s:ℝ)*(s:ℝ)/(K:ℝ) := by rw [hScore]; linarith
    _ = _ := hc
    _ ≤ _ := mul_le_mul_of_nonneg_left (equalSlotLossCandidate_le n K s hn hK hsN hsK) (Nat.cast_nonneg _)

theorem rounding_integerSlots_sharp (n K : ℕ) (hn : 0<n) (hK : 0<K) :
    ∃ u : Fin K→ℝ, (∀ i, 0≤u i) ∧ (∑ i,u i=(n:ℝ)) ∧
      ∀ r : Fin K→ℕ, (∑ i,r i)≤n →
        (n:ℝ)*equalSlotLoss n K≤(n:ℝ)-integerSlotOverlap u r := by
  classical
  let z : Fin K := ⟨0,hK⟩
  let s := min n (K/2)
  let a (i : Fin K) : ℕ := if i=z then n-s else 0
  let c : ℝ := (s:ℝ)/(K:ℝ)
  let u (i : Fin K) : ℝ := (a i:ℝ)+c
  have hsN : s≤n := min_le_left _ _
  have hsK : s<K := by dsimp [s]; omega
  have hkR : (0:ℝ)<K := by exact_mod_cast hK
  have hnR : (n:ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt hn
  have hsc : (s:ℝ)≤K := by exact_mod_cast hsK.le
  have hc0 : 0≤c := div_nonneg (Nat.cast_nonneg _) hkR.le
  have hc1 : c≤1 := (div_le_iff₀ hkR).mpr (by simpa using hsc)
  have ha : (∑ i,a i)=n-s := by simp [a]
  have hcK : (K:ℝ)*c=(s:ℝ) := by dsimp [c]; field_simp
  refine ⟨u,fun i => add_nonneg (Nat.cast_nonneg _) hc0,?_ ,?_⟩
  · simp only [u,Finset.sum_add_distrib,← Nat.cast_sum,ha,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,hcK,Nat.cast_sub hsN]
    ring
  intro r hr
  let d (i : Fin K) : ℕ := min (a i) (r i)
  let q (i : Fin K) : ℕ := r i - d i
  have hD : (∑ i,d i)≤n-s := (Finset.sum_le_sum fun i _ => min_le_left _ _).trans_eq ha
  have hDQ : ((∑ i,d i):ℝ)+(∑ i,q i:ℕ)≤(n:ℝ) := by
    exact_mod_cast (show (∑ i,d i)+(∑ i,q i)≤n from by
      rw [← Finset.sum_add_distrib]
      exact (Finset.sum_le_sum (fun i _ => by
        dsimp [q,d]; omega) : (∑ i,(d i+q i))≤∑ i,r i).trans hr)
  have hL (i : Fin K) : min (u i) (r i:ℝ) ≤ (d i:ℝ)+c*(q i:ℝ) := by
    by_cases h : r i≤a i
    · simp only [d,q,min_eq_right h,Nat.sub_self,Nat.cast_zero,mul_zero,add_zero]
      exact min_le_right _ _
    · have haR : a i≤r i := le_of_lt (lt_of_not_ge h)
      have hq : (1:ℝ)≤q i := by
        exact_mod_cast (show 1≤q i from by dsimp [q,d]; omega)
      calc
        _ ≤ u i := min_le_left _ _
        _ ≤ _ := by
          simp only [u,d,min_eq_left haR]
          exact add_le_add_right ((one_mul c).symm.trans_le (mul_le_mul_of_nonneg_right hq hc0) |>.trans_eq (mul_comm _ _)) _
  have hLsum : integerSlotOverlap u r≤(∑ i,d i:ℕ)+c*(∑ i,q i:ℕ) := by
    unfold integerSlotOverlap
    have ht := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hL i)
    simpa only [Finset.sum_add_distrib,← Nat.cast_sum,← Finset.mul_sum] using ht
  have hD' : (∑ i,d i:ℕ)≤(n:ℝ)-(s:ℝ) := by
    have hd' : ((∑ i,d i : ℕ):ℝ)≤((n-s:ℕ):ℝ) := by exact_mod_cast hD
    rwa [Nat.cast_sub hsN] at hd'
  have hh : ((∑ i,q i:ℕ):ℝ)≤(n:ℝ)-((∑ i,d i:ℕ):ℝ) := by
    simp only [Nat.cast_sum] at hDQ ⊢
    linarith
  have hNeg := mul_le_mul_of_nonneg_left hh hc0
  have hDD := mul_le_mul_of_nonneg_left hD' (sub_nonneg.mpr hc1)
  have hEq : (n:ℝ)*equalSlotLoss n K = (s:ℝ)*(1-c) := by
    unfold equalSlotLoss equalSlotLossCandidate
    change (n:ℝ)*((s:ℝ)*((K:ℝ)-(s:ℝ))/((n:ℝ)*(K:ℝ))) = (s:ℝ)*(1-(s:ℝ)/(K:ℝ))
    field_simp
  rw [hEq]
  linarith

#print axioms rounding_integerSlots_find
#print axioms rounding_integerSlots_sharp
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open InvariantsAndUniversality.MeasureExtensions
open scoped ENNReal NNReal BigOperators Topology
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000

def rawSlotCount {n : ℕ} (w : Fin n→ℕ) (j : ℕ) : ℕ :=
  ∑ k, if w k=j then 1 else 0

theorem rawSlotCount_subbudget {n K : ℕ} (w : Fin n→ℕ) :
    (∑ j : Fin K, rawSlotCount w j.1)≤n := by
  classical
  unfold rawSlotCount
  rw [Finset.sum_comm]
  have h (k : Fin n) : (∑ j : Fin K, if w k=j.val then (1:ℕ) else 0)≤1 := by
    by_cases hk : w k<K
    · let i : Fin K := ⟨w k,hk⟩
      have e (j : Fin K) : (w k=j.val) ↔ i=j :=
        ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩
      simp [e]
    · have hh (j : Fin K) : w k≠j.val := fun h => hk (h.symm ▸ j.isLt)
      simp [hh]
  exact (Finset.sum_le_sum (fun k _ => h k)).trans_eq (by simp)

theorem rounding_raw_slots_exists {n K : ℕ} (hn : 0<n) (hK : 0<K)
    (u : Fin K→ℝ) (hu : ∀ i, 0≤u i) (hSum : ∑ i,u i=(n:ℝ)) :
    ∃ α : Fin n→ℕ, (∀ k, α k<K) ∧
      (n:ℝ)-integerSlotOverlap u (fun i => rawSlotCount α i.1) ≤ (n:ℝ)*equalSlotLoss n K := by
  obtain ⟨r,hr,hL⟩ := rounding_integerSlots_find n K hn hK u hu hSum
  obtain ⟨a,ha⟩ := naturalSlots r hr.le
  let α (k : Fin n) := if a k<K then a k else 0
  have hA (k : Fin n) : α k<K := by
    by_cases h : a k<K <;> simp [α,h,hK]
  refine ⟨α,hA,hL.trans' ?_⟩
  unfold integerSlotOverlap
  apply sub_le_sub_left
  apply Finset.sum_le_sum
  intro i _
  apply min_le_min le_rfl
  have hC : r i≤rawSlotCount α i.1 := (ha i).trans (Finset.sum_le_sum
    (fun k _ => by by_cases h : a k=i.val <;> simp [α,h,i.isLt]))
  exact_mod_cast hC

variable {X : Type*} [MeasurableSpace X]

def rawSlotOverlap {n : ℕ} (N : X→ℕ) (f : ℕ→X→ℝ≥0∞) (w : Fin n→ℕ) (x : X) : ℝ :=
  ∑ j∈Finset.range (N x), min ((n:ℝ)*(f j x).toReal) (rawSlotCount w j:ℝ)

theorem measurable_rawSlotOverlap {n : ℕ} {N : X→ℕ} (hN : Measurable N)
    {f : ℕ→X→ℝ≥0∞} (hf : ∀ j, Measurable (f j)) (w : Fin n→ℕ) :
    Measurable (rawSlotOverlap N f w) := by
  let g (k : ℕ) (x : X) := ∑ j∈Finset.range k,
    min ((n:ℝ)*(f j x).toReal) (rawSlotCount w j:ℝ)
  have hg (k : ℕ) : Measurable (g k) :=
    Finset.measurable_sum _ (fun j _ => (measurable_const.mul (hf j).ennreal_toReal).min measurable_const)
  intro A hA
  have he : rawSlotOverlap N f w ⁻¹' A = ⋃ k, {x | N x=k} ∩ (g k ⁻¹' A) := by
    ext x
    constructor
    · intro h
      change g (N x) x∈A at h
      exact mem_iUnion.mpr ⟨N x,rfl,h⟩
    · intro h
      obtain ⟨k,hk,hgk⟩ := mem_iUnion.mp h
      change g (N x) x∈A
      rw [show N x=k from hk]
      exact hgk
  rw [he]
  exact MeasurableSet.iUnion fun k => (hN (measurableSet_singleton k)).inter (hg k hA)

/-- The exact pointwise finite bound is realized by one jointly measurable
slot vector even when the active finite rank is not uniformly bounded. -/
theorem measurable_rawSlots_rounding {n : ℕ} (hn : 0<n) {N : X→ℕ} (hN : Measurable N)
    {f : ℕ→X→ℝ≥0∞} (hf : ∀ j, Measurable (f j))
    (hMask : ∀ x j, ¬ j<N x → f j x=0) :
    ∃ α : X→Fin n→ℕ, Measurable α ∧ ∀ x, 0<N x → (∑' j,f j x)=1 →
      (∀ k, α x k<N x) ∧ (n:ℝ)-rawSlotOverlap N f (α x) x ≤ (n:ℝ)*equalSlotLoss n (N x) := by
  classical
  obtain ⟨W,hW⟩ := countable_subset_sequence_cover (J := (Set.univ : Set (Fin n→ℕ)))
    (Set.to_countable _) (fun _ => 0)
  let E (x : X) (k : ℕ) := (∀ i, W k i<N x) ∧
    (n:ℝ)-rawSlotOverlap N f (W k) x ≤ (n:ℝ)*equalSlotLoss n (N x)
  have hE (k : ℕ) : MeasurableSet {x | E x k} := by
    have he : {x | E x k} = (⋂ i : Fin n, {x | W k i<N x}) ∩
        {x | (n:ℝ)-rawSlotOverlap N f (W k) x ≤ (n:ℝ)*equalSlotLoss n (N x)} := by
      ext x; simp [E]
    rw [he]
    exact (MeasurableSet.iInter (fun i => measurableSet_lt measurable_const hN)).inter
      (measurableSet_le (measurable_const.sub (measurable_rawSlotOverlap hN hf (W k)))
        (measurable_const.mul ((measurable_of_countable (equalSlotLoss n)).comp hN)))
  obtain ⟨b,hb,hPick⟩ := measurable_first_nat hE
  refine ⟨W∘b,(measurable_of_countable W).comp hb,?_⟩
  intro x hpos hx
  let u (j : Fin (N x)) : ℝ := (n:ℝ)*(f j.val x).toReal
  have he : (∑ j : Fin (N x), f j.val x)=1 := by
    rw [Fin.sum_univ_eq_sum_range (fun j => f j x)]
    rwa [tsum_eq_sum (s:=Finset.range (N x)) (fun j hj => hMask x j (by simpa using hj))] at hx
  have hnTop (j : Fin (N x)) : f j.val x≠⊤ :=
    ne_top_of_le_ne_top (by simp) ((ENNReal.le_tsum j.val).trans_eq hx)
  have hu : ∑ j,u j=(n:ℝ) := by
    rw [show (∑ j,u j)=(n:ℝ)*∑ j : Fin (N x),(f j.val x).toReal from (Finset.mul_sum _ _ _).symm,
      ← ENNReal.toReal_sum (fun j _ => hnTop j),he,ENNReal.toReal_one,mul_one]
  obtain ⟨a,ha,hQ⟩ := rounding_raw_slots_exists hn hpos u
    (fun j => mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg) hu
  obtain ⟨k,hk⟩ := hW (mem_univ a)
  have hh : E x k := by
    change W k=a at hk
    change (∀ i, W k i<N x) ∧
      (n:ℝ)-rawSlotOverlap N f (W k) x≤(n:ℝ)*equalSlotLoss n (N x)
    rw [hk]
    refine ⟨ha,?_⟩
    unfold rawSlotOverlap
    rw [← Fin.sum_univ_eq_sum_range (fun j => min ((n:ℝ)*(f j x).toReal) (rawSlotCount a j:ℝ))]
    exact hQ
  exact hPick x ⟨k,hh⟩

#print axioms rawSlotCount_subbudget
#print axioms measurable_rawSlots_rounding
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open InvariantsAndUniversality.MeasureExtensions
open scoped ENNReal NNReal BigOperators Topology
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 930000
variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
variable {p : S→X} (hp : Measurable p)
variable {P : Y→Measure S} [∀ j, IsFiniteMeasure (P j)]
variable {μ : Measure X} [IsFiniteMeasure μ]
variable (hP : ∀ i, (P i).map p=μ)
variable (hFull : GeneratedCompleteLiftFamily P p μ)
variable {L U : Set X} {N : X→ℕ} (M : DominationModel P p μ L U N)

theorem eventTrace_measureSum_of_base_choice {e : ℕ→Measure S} {s : X→ℕ} (hs : Measurable s)
    (hTr : ∀ j, EventTrace p (e j)) (hS : ∀ j, ∀ᵐ y ∂e j, s (p y)=j) :
    EventTrace p (Measure.sum e) := by
  intro A hA
  choose B hB hAB using fun j => hTr j A hA
  let D := ⋃ j, (s ⁻¹' {j}) ∩ B j
  refine ⟨D,MeasurableSet.iUnion (fun j => (hs (measurableSet_singleton _)).inter (hB j)),?_⟩
  apply Measure.ae_sum_iff.mpr
  intro j
  filter_upwards [hAB j,hS j] with y hAy hsy
  change (y∈A)=(p y∈D)
  apply propext
  constructor
  · intro h
    exact mem_iUnion.mpr ⟨j,hsy,(Iff.of_eq hAy).mp h⟩
  · intro h
    obtain ⟨i,hi,hbi⟩ := mem_iUnion.mp h
    have e : i=j := (show s (p y)=i from hi).symm.trans hsy
    exact (Iff.of_eq hAy).mpr (e ▸ hbi)

include hp in
theorem eventTrace_add_across_base_cut {a b : Measure S} {L : Set X} (hL : MeasurableSet L)
    (hA : EventTrace p a) (hB : EventTrace p b)
    (hSuppA : ∀ᵐ x ∂a, p x∈L) (hSuppB : ∀ᵐ x ∂b, p x∈Lᶜ) :
    EventTrace p (a+b) := by
  intro C hC
  obtain ⟨A,ha,hCA⟩ := hA C hC
  obtain ⟨B,hb,hCB⟩ := hB C hC
  let D := (A∩L)∪(B∩Lᶜ)
  refine ⟨D,(ha.inter hL).union (hb.inter hL.compl),?_⟩
  change ∀ᵐ x ∂a+b, (x∈C)=(p x∈D)
  rw [ae_add_measure_iff]
  constructor
  · filter_upwards [hCA,hSuppA] with x hA hx
    simpa [D,hx] using hA
  · filter_upwards [hCB,hSuppB] with x hB hx
    have hx' : p x∉L := hx
    simpa [D,hx'] using hB

include M hp hP hFull in
theorem DominationModel.traceOfRawSelector (e₀ : TraceLiftIndex P p) {s : X→ℕ}
    (hs : Measurable s) (hActive : ∀ᵐ x ∂μ.restrict L, s x<N x) :
    ∃ e : TraceLiftIndex P p,
      (P e.1).restrict (p ⁻¹' L)=simplexWeightLift M.simplex (simplexMaskedVertex N s) := by
  letI : Nonempty Y := ⟨e₀.1⟩
  let f := simplexMaskedVertex N s
  have hf : finiteRowWeights μ L N f := simplexMaskedVertex_valid M.measurableN hs hActive
  let g := finiteRowDensityLaw M.simplex f
  let v := Measure.sum g
  have hv : v.map p=μ.restrict L ∧ CountablyGeneratedAC P v :=
    simplexWeightLift_exact M.simplex hp M.measurableL M.measurableN hf
  have hg (j : ℕ) : g j≪M.simplex.row j := withDensity_absolutelyContinuous _ _
  have hTr (j : ℕ) : EventTrace p (g j) := by
    intro A hA
    obtain ⟨B,hB,h⟩ := M.simplex.trace j A hA
    exact ⟨B,hB,(hg j).ae_eq h⟩
  have hSupp (j : ℕ) : ∀ᵐ y ∂g j, s (p y)=j := by
    apply (ae_withDensity_iff ((hf.1 j).comp hp)).mpr
    exact Eventually.of_forall (fun y h => by
      by_contra hh
      exact h (by simp [f,simplexMaskedVertex,simplexVertexWeights,hh]))
  have hTv : EventTrace p v := eventTrace_measureSum_of_base_choice (p := p) hs hTr hSupp
  let w := (P e₀.1).restrict (p ⁻¹' Lᶜ)
  have hw : w.map p=μ.restrict Lᶜ := by
    rw [show w=_ from rfl,← Measure.restrict_map hp M.measurableL.compl,hP]
  have hTw : EventTrace p w := by
    intro A hA
    obtain ⟨B,hB,h⟩ := e₀.2 A hA
    exact ⟨B,hB,Measure.restrict_le_self.absolutelyContinuous.ae_eq h⟩
  obtain ⟨j,hj,hCut,_⟩ := domination_finitePartial_patch P hp μ hFull M.measurableL
    v hv.2 hv.1 w ((CountablyGeneratedAC.generator P e₀.1).mono Measure.restrict_le_self) hw
  have hLaws : EventTrace p (P j) := by
    rw [hj]
    apply eventTrace_add_across_base_cut hp M.measurableL hTv hTw
    · exact ae_of_ae_map hp.aemeasurable (by rw [hv.1]; exact ae_restrict_mem M.measurableL)
    · exact ae_restrict_mem (hp M.measurableL.compl)
  exact ⟨⟨j,hLaws⟩,hCut⟩

include M hp hP in
theorem DominationModel.rawSelectorOfTrace (e : TraceLiftIndex P p) :
    ∃ s : X→ℕ, Measurable s ∧ (∀ᵐ x ∂μ.restrict L, s x<N x) ∧
      (P e.1).restrict (p ⁻¹' L)=simplexWeightLift M.simplex (simplexMaskedVertex N s) := by
  classical
  obtain ⟨f,hf,he⟩ := simplexWeightLift_represents_original M.simplex hp M.measurableL M.measurableN hP e.1
  choose B hB hTr using fun j => e.2 (M.simplex.carrier j) (M.simplex.measurableCarrier j)
  have hInd (j : ℕ) : f j=ᵐ[μ.restrict L] (B j).indicator (1 : X→ℝ≥0∞) := by
    apply (withDensity_eq_iff_of_sigmaFinite (hf.1 j).aemeasurable
      ((measurable_const : Measurable (1 : X→ℝ≥0∞)).indicator (hB j)).aemeasurable).mp
    change (μ.restrict L).withDensity (f j)=(μ.restrict L).withDensity ((B j).indicator (1 : X→ℝ≥0∞))
    rw [withDensity_indicator (hB j),withDensity_one,
      ← finiteRow_density_base M.simplex hp M.measurableL M.measurableN f j (hf.1 j) (fun x => hf.2.1 x j)]
    have eR := finiteRow_density_restrict M.simplex f j
    change (simplexWeightLift M.simplex f).restrict (M.simplex.carrier j) = finiteRowDensityLaw M.simplex f j at eR
    rw [← eR,he,
      Measure.restrict_congr_set (Measure.restrict_le_self.absolutelyContinuous.ae_eq (hTr j)),
      ← Measure.restrict_map hp (hB j),← Measure.restrict_map hp M.measurableL,hP]
  have hE (j : ℕ) : MeasurableSet {x | f j x=1} :=
    measurableSet_eq_fun (hf.1 j) measurable_const
  obtain ⟨s,hs,hPick⟩ := measurable_first_nat hE
  have hGood : ∀ᵐ x ∂μ.restrict L, (f (s x) x=1 ∧ s x<N x) ∧
      ∀ j, f j x=simplexMaskedVertex N s j x := by
    filter_upwards [ae_all_iff.mpr hInd,hf.2.2] with x hx hsum
    have hAny : ∃ j, f j x=1 := by
      by_contra hn
      have h0 (j : ℕ) : f j x=0 := by
        have h := hx j
        by_cases hmem : x∈B j
        · exact (hn ⟨j,by simpa [hmem] using h⟩).elim
        · simpa [hmem] using h
      simp [h0] at hsum
    have hOne := hPick x hAny
    have hValid : s x<N x := by by_contra hh; rw [hf.2.1 x _ hh] at hOne; exact zero_ne_one hOne
    refine ⟨⟨hOne,hValid⟩,fun j => ?_⟩
    by_cases hEq : s x=j
    · simpa [simplexMaskedVertex,simplexVertexWeights,hEq,hEq ▸ hValid] using hOne
    · have hz : f j x=0 := by
        have hlt : f (s x) x + f j x≤∑' k,f k x := by
          have h := ENNReal.sum_le_tsum (f:=fun k => f k x) ({s x,j}:Finset ℕ)
          simpa [Finset.sum_pair hEq] using h
        rw [hsum,hOne] at hlt
        exact (ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp (hlt.trans_eq (add_zero _).symm)
          |> (fun hh => le_antisymm hh bot_le)
      simp [hz,simplexMaskedVertex,simplexVertexWeights,hEq]
  refine ⟨s,hs,hGood.mono fun _ h => h.1.2,he.symm.trans ?_⟩
  change Measure.sum (finiteRowDensityLaw M.simplex f) =
    Measure.sum (finiteRowDensityLaw M.simplex (simplexMaskedVertex N s))
  apply congrArg Measure.sum
  funext j
  apply withDensity_congr_ae
  have hje : ∀ᵐ x ∂(M.simplex.row j).map p, f j x=simplexMaskedVertex N s j x := by
    rw [M.simplex.marginal j]
    exact (Measure.restrict_mono inter_subset_left le_rfl).absolutelyContinuous.ae_le
      (hGood.mono fun _ h => h.2 j)
  exact ae_of_ae_map hp.aemeasurable hje

#print axioms DominationModel.traceOfRawSelector
#print axioms DominationModel.rawSelectorOfTrace
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open InvariantsAndUniversality.MeasureExtensions
open scoped ENNReal NNReal BigOperators Topology
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 940000
variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
variable {p : S→X} (hp : Measurable p)
variable {P : Y→Measure S} [∀ j, IsFiniteMeasure (P j)]
variable {μ : Measure X} [IsFiniteMeasure μ]
variable (hP : ∀ i, (P i).map p=μ)
variable (hFull : GeneratedCompleteLiftFamily P p μ)
variable {L U : Set X} {N : X→ℕ} (M : DominationModel P p μ L U N)

def equalTraceAverage (P : Y→Measure S) (p : S→X) {n : ℕ}
    (e : Fin n→TraceLiftIndex P p) : Measure S :=
  Measure.sum (fun k => ((n:ℝ≥0∞)⁻¹) • P (e k).1)

def averagedVertexWeights {n : ℕ} (N : X→ℕ) (s : Fin n→X→ℕ) (j : ℕ) (x : X) : ℝ≥0∞ :=
  ∑ k, (n:ℝ≥0∞)⁻¹ * simplexMaskedVertex N (s k) j x

theorem averagedVertexWeights_at_active {n : ℕ} (N : X→ℕ) (s : Fin n→X→ℕ)
    (j : ℕ) (x : X) (hj : j<N x) :
    averagedVertexWeights N s j x=(rawSlotCount (fun k => s k x) j : ℝ≥0∞)*(n:ℝ≥0∞)⁻¹ := by
  classical
  unfold averagedVertexWeights rawSlotCount
  rw [Nat.cast_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : s k x=j <;> simp [simplexMaskedVertex,simplexVertexWeights,hj,h]

theorem averagedVertexWeights_valid {n : ℕ} (hn : 0<n) {s : Fin n→X→ℕ} (hN : Measurable N)
    (hs : ∀ k, Measurable (s k)) (hAct : ∀ k, ∀ᵐ x ∂μ.restrict L, s k x<N x) :
    finiteRowWeights μ L N (averagedVertexWeights N s) := by
  have hv (k : Fin n) : finiteRowWeights μ L N (simplexMaskedVertex N (s k)) :=
    simplexMaskedVertex_valid hN (hs k) (hAct k)
  refine ⟨fun j => Finset.measurable_sum _ (fun k _ => measurable_const.mul ((hv k).1 j)),
    fun x j h => by simp [averagedVertexWeights,simplexMaskedVertex,h],?_⟩
  filter_upwards [ae_all_iff.mpr (fun k => (hv k).2.2)] with x hx
  have hnz : (n:ℝ≥0∞)≠0 := by exact_mod_cast Nat.ne_of_gt hn
  unfold averagedVertexWeights
  have he : (∑' j, ∑ k, (n:ℝ≥0∞)⁻¹ * simplexMaskedVertex N (s k) j x) =
      ∑ k, (n:ℝ≥0∞)⁻¹ * (∑' j,simplexMaskedVertex N (s k) j x) := by
    calc
      _ = ∑' j : ℕ, ∑' k : Fin n, (n:ℝ≥0∞)⁻¹ * simplexMaskedVertex N (s k) j x := by
        apply tsum_congr
        intro j
        rw [tsum_fintype]
      _ = ∑' k : Fin n, ∑' j : ℕ, (n:ℝ≥0∞)⁻¹ * simplexMaskedVertex N (s k) j x := ENNReal.tsum_comm
      _ = _ := by simp only [ENNReal.tsum_mul_left,tsum_fintype]
  rw [he]
  simp [hx,nsmul_eq_mul,ENNReal.mul_inv_cancel hnz (by simp)]

include hp M in
theorem DominationModel.equalTraceAverage_on_finite {n : ℕ} (e : Fin n→TraceLiftIndex P p)
    (s : Fin n→X→ℕ) (hs : ∀ k, Measurable (s k))
    (hAct : ∀ k, ∀ᵐ x ∂μ.restrict L, s k x<N x)
    (hRead : ∀ k, (P (e k).1).restrict (p ⁻¹' L)=simplexWeightLift M.simplex (simplexMaskedVertex N (s k))) :
    (equalTraceAverage P p e).restrict (p ⁻¹' L) =
      simplexWeightLift M.simplex (averagedVertexWeights N s) := by
  have hM (k : Fin n) (j : ℕ) := (simplexMaskedVertex_valid M.measurableN (hs k) (hAct k)).1 j
  unfold equalTraceAverage
  rw [Measure.restrict_sum _ (hp M.measurableL)]
  have hm (k : Fin n) : (n:ℝ≥0∞)⁻¹ • simplexWeightLift M.simplex (simplexMaskedVertex N (s k)) =
      Measure.sum (fun j => (n:ℝ≥0∞)⁻¹ • finiteRowDensityLaw M.simplex (simplexMaskedVertex N (s k)) j) := by
    ext A hA
    rw [simplexWeightLift,Measure.smul_apply,Measure.sum_apply _ hA,Measure.sum_apply _ hA,smul_eq_mul,
      ← ENNReal.tsum_mul_left]
    simp only [Measure.smul_apply,smul_eq_mul]
  simp_rw [Measure.restrict_smul,hRead,hm]
  unfold simplexWeightLift
  rw [Measure.sum_comm]
  congr 1
  funext j
  let g (k : Fin n) (x : S) :=
    (n:ℝ≥0∞)⁻¹ * simplexMaskedVertex N (s k) j (p x)
  have hg (k : Fin n) : Measurable (g k) := measurable_const.mul ((hM k j).comp hp)
  have he (k : Fin n) : ((n:ℝ≥0∞)⁻¹) • finiteRowDensityLaw M.simplex (simplexMaskedVertex N (s k)) j =
      (M.simplex.row j).withDensity (g k) := by
    unfold finiteRowDensityLaw g
    rw [← withDensity_smul _ ((hM k j).comp hp)]
    rfl
  simp_rw [he]
  rw [← withDensity_tsum hg]
  apply congrArg (Measure.withDensity (M.simplex.row j))
  funext x
  rw [Pi.tsum_apply (Pi.summable.2 fun _ => ENNReal.summable),tsum_fintype]
  rfl

theorem finiteRank_slotOverlap_real {n : ℕ} (hn : 0<n) (N : X→ℕ) (f : ℕ→X→ℝ≥0∞)
    (s : Fin n→X→ℕ) (x : X) (hMask : ∀ j, ¬ j<N x → f j x=0)
    (hSum : (∑' j, f j x)=1) :
    (∑' j, min (f j x) (averagedVertexWeights N s j x)).toReal =
      rawSlotOverlap N f (fun k => s k x) x / (n:ℝ) := by
  have hnz : (n:ℝ≥0∞)≠0 := by exact_mod_cast Nat.ne_of_gt hn
  have hnr : (0:ℝ)<n := by exact_mod_cast hn
  have hf j : f j x≠⊤ := ne_top_of_le_ne_top (by simp) ((ENNReal.le_tsum j).trans_eq hSum)
  rw [tsum_eq_sum (s := Finset.range (N x)) (fun j hj => by
    rw [hMask j (by simpa using hj),zero_min]),ENNReal.toReal_sum (fun j hj =>
      ne_top_of_le_ne_top (hf j) (min_le_left _ _)),rawSlotOverlap,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  have hNj := Finset.mem_range.mp hj
  rw [averagedVertexWeights_at_active N s j x hNj,ENNReal.toReal_min (hf j)
    (ENNReal.mul_ne_top (by simp) (ENNReal.inv_ne_top.mpr hnz)),
    ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_inv,ENNReal.toReal_natCast]
  rw [← div_eq_mul_inv,← min_div_div_right hnr.le,mul_comm (n:ℝ),mul_div_cancel_right₀ _ hnr.ne']

#print axioms DominationModel.equalTraceAverage_on_finite
#print axioms finiteRank_slotOverlap_real
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open InvariantsAndUniversality.MeasureExtensions
open scoped ENNReal NNReal BigOperators Topology
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 970000
variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
variable {p : S→X} (hp : Measurable p)
variable {P : Y→Measure S} [∀ j, IsFiniteMeasure (P j)]
variable {μ : Measure X} [IsFiniteMeasure μ]
variable (hP : ∀ i, (P i).map p=μ)
variable (hFull : GeneratedCompleteLiftFamily P p μ)
variable {L U : Set X} {N : X→ℕ} (M : DominationModel P p μ L U N)

def finiteRankRoundingLoss (n : ℕ) (μ : Measure X) (L : Set X) (N : X→ℕ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (equalSlotLoss n (N x)) ∂(μ.restrict L)

include M hp in
theorem DominationModel.finiteRoundingExactDistance
    {f g : ℕ→X→ℝ≥0∞} (hf : finiteRowWeights μ L N f) (hg : finiteRowWeights μ L N g) :
    overlapDistance (simplexWeightLift M.simplex f) (simplexWeightLift M.simplex g) =
      (∫⁻ x, 1-∑' j,min (f j x) (g j x) ∂(μ.restrict L)).toReal := by
  let a := simplexWeightLift M.simplex f
  let b := simplexWeightLift M.simplex g
  let z (x : X) := ∑' j,min (f j x) (g j x)
  let r (x : X) := 1-z x
  have hzM : Measurable z := Measurable.tsum (fun j => (hf.1 j).min (hg.1 j))
  have hrM : Measurable r := measurable_const.sub hzM
  have hz : ∀ᵐ x ∂μ.restrict L, z x≤1 := hf.2.2.mono (fun x h => (ENNReal.tsum_le_tsum
    (fun j => min_le_left _ _)).trans_eq h)
  have hr : (∫⁻ x, r x ∂μ.restrict L)+(∫⁻ x,z x ∂μ.restrict L)=(μ.restrict L) univ := by
    rw [← lintegral_add_left hrM]
    have he : (fun x => r x+z x)=ᵐ[μ.restrict L] (fun _ => (1:ℝ≥0∞)) :=
      hz.mono (fun x h => tsub_add_cancel_of_le h)
    rw [lintegral_congr_ae he,lintegral_const,one_mul]
  have haMap := (simplexWeightLift_exact M.simplex hp M.measurableL M.measurableN hf).1
  have hA : a univ=(μ.restrict L) univ := by
    have h := congrArg (fun m : Measure X => m univ) haMap
    rwa [Measure.map_apply hp MeasurableSet.univ,preimage_univ] at h
  have hOv := simplexWeightLift_pairOverlap M.simplex hp M.measurableL M.measurableN hf hg
  change (a univ).toReal-((a⊓b) univ).toReal = (∫⁻ x,r x ∂μ.restrict L).toReal
  rw [hA,hOv,← hr,ENNReal.toReal_add]
  · ring
  · exact ne_top_of_le_ne_top (measure_ne_top (μ.restrict L) univ)
      ((le_self_add : _≤_+_).trans_eq hr)
  · exact ne_top_of_le_ne_top (measure_ne_top (μ.restrict L) univ)
      ((le_add_self : _≤_+_).trans_eq hr)

theorem rawSlotLoss_converts {n : ℕ} (hn : 0<n) (N : X→ℕ) (f : ℕ→X→ℝ≥0∞)
    (s : Fin n→X→ℕ) (x : X) (hMask : ∀ j, ¬ j<N x → f j x=0) (hSum : (∑' j,f j x)=1) :
    (1-∑' j,min (f j x) (averagedVertexWeights N s j x)).toReal =
      ((n:ℝ)-rawSlotOverlap N f (fun k => s k x) x)/(n:ℝ) := by
  have hLe : (∑' j,min (f j x) (averagedVertexWeights N s j x))≤1 :=
    (ENNReal.tsum_le_tsum (fun j => min_le_left _ _)).trans_eq hSum
  rw [ENNReal.toReal_sub_of_le hLe (by simp),ENNReal.toReal_one,finiteRank_slotOverlap_real hn N f s x hMask hSum]
  have hnR : (n:ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt hn
  field_simp

theorem equalSlotLoss_le_one_ofReal (n K : ℕ) (hn : 0<n) :
    ENNReal.ofReal (equalSlotLoss n K)≤1 := by
  unfold equalSlotLoss equalSlotLossCandidate
  by_cases hK : K=0
  · simp [hK]
  · have hnR : (0:ℝ)<n := by exact_mod_cast hn
    have hNp : (0:ℝ)<K := by exact_mod_cast Nat.pos_of_ne_zero hK
    let s : ℕ := min n (K/2)
    have hq : s≤K := by dsimp [s]; omega
    have ha : (s:ℝ)≤n := by exact_mod_cast (min_le_left n (K/2))
    have hb : (0:ℝ)≤((K):ℝ)-(s:ℝ) := by
      apply sub_nonneg.mpr
      exact_mod_cast hq
    have hb' : ((K):ℝ)-(s:ℝ)≤K := by exact sub_le_self _ (Nat.cast_nonneg _)
    have h := mul_le_mul ha hb' hb hnR.le
    exact (ENNReal.ofReal_le_ofReal ((div_le_iff₀ (mul_pos hnR hNp)).mpr (by simpa only [s,one_mul] using h))).trans_eq
      ENNReal.ofReal_one

theorem finiteRankRoundingLoss_le (n : ℕ) (hn : 0<n) :
    finiteRankRoundingLoss n μ L N≤(μ.restrict L) univ :=
  (lintegral_mono (fun x => equalSlotLoss_le_one_ofReal n (N x) hn)).trans_eq (by simp)

include M hp hP hFull in
theorem DominationModel.rounding_upper (e₀ : TraceLiftIndex P p) (i : Y) {n : ℕ} (hn : 0<n) :
    ∃ e : Fin n→TraceLiftIndex P p,
      overlapDistance (P i) (equalTraceAverage P p e) ≤
        (finiteRankRoundingLoss n μ L N + μ U).toReal := by
  obtain ⟨f,hf,he⟩ := simplexWeightLift_represents_original M.simplex hp M.measurableL M.measurableN hP i
  obtain ⟨α,hα,hRounded⟩ := measurable_rawSlots_rounding hn M.measurableN hf.1 hf.2.1
  let s (k : Fin n) (x : X) := α x k
  have hs (k : Fin n) : Measurable (s k) := (measurable_pi_apply k).comp hα
  have hOk : ∀ᵐ x ∂μ.restrict L, (∀ k, s k x<N x) ∧
      (n:ℝ)-rawSlotOverlap N f (α x) x≤(n:ℝ)*equalSlotLoss n (N x) := by
    filter_upwards [M.positiveN,hf.2.2] with x hx₁ hx₂
    exact hRounded x hx₁ hx₂
  have hAct (k : Fin n) : ∀ᵐ x ∂μ.restrict L, s k x<N x := hOk.mono (fun x h => h.1 k)
  choose e heRead using fun k => M.traceOfRawSelector hp hP hFull e₀ (hs k) (hAct k)
  let g := averagedVertexWeights N s
  have hg : finiteRowWeights μ L N g :=
    averagedVertexWeights_valid hn M.measurableN hs hAct
  let v := equalTraceAverage P p e
  have hvEq : v.restrict (p ⁻¹' L)=simplexWeightLift M.simplex g :=
    M.equalTraceAverage_on_finite hp e s hs hAct heRead
  have hV : FiniteTraceMixture P p μ n v := by
    obtain ⟨j,hj,_⟩ := constant_average_of_traces hp hP hFull hn e
    refine ⟨e,fun _ _ => (n:ℝ≥0∞)⁻¹,fun _ => measurable_const,
      Eventually.of_forall (fun x => ?_),?_⟩
    · have hnz : (n : ℝ≥0∞)≠0 := by exact_mod_cast (Nat.ne_of_gt hn)
      simp [Finset.sum_const,nsmul_eq_mul,ENNReal.mul_inv_cancel hnz (by simp)]
    · simp only [v,equalTraceAverage,Function.comp_def,withDensity_const]
  letI : IsFiniteMeasure v := measure_solidHull_finite hp (hV.marginal hp hP).le
  have hPL : overlapDistance ((P i).restrict (p ⁻¹' L)) (v.restrict (p ⁻¹' L))≤
      (finiteRankRoundingLoss n μ L N).toReal := by
    rw [← he,hvEq,M.finiteRoundingExactDistance hp hf hg]
    apply ENNReal.toReal_mono
    · exact ne_top_of_le_ne_top (measure_ne_top (μ.restrict L) univ) (finiteRankRoundingLoss_le n hn)
    · refine lintegral_mono_ae ?_
      filter_upwards [hOk,hf.2.2] with x hx hsum
      have hN' : (0:ℝ)<n := by exact_mod_cast hn
      rw [← ENNReal.ofReal_toReal (a:=1-∑' j,min (f j x) (g j x)) (by finiteness)]
      apply ENNReal.ofReal_le_ofReal
      rw [rawSlotLoss_converts hn N f s x (hf.2.1 x) hsum,div_le_iff₀ hN']
      exact hx.2.trans_eq (mul_comm _ _)
  have hMass : ((P i).restrict (p ⁻¹' L)ᶜ) univ=μ U := by
    rw [← preimage_compl,← preimage_univ (f := p),← Measure.map_apply hp MeasurableSet.univ,
      ← Measure.restrict_map hp M.measurableL.compl,hP,M.complements,Measure.restrict_apply_univ]
  have hC : overlapDistance ((P i).restrict (p ⁻¹' L)ᶜ) (v.restrict (p ⁻¹' L)ᶜ)≤(μ U).toReal := by
    unfold overlapDistance
    rw [hMass]
    exact sub_le_self _ ENNReal.toReal_nonneg
  refine ⟨e,?_⟩
  rw [overlapDistance_cut_add _ _ (hp M.measurableL),ENNReal.toReal_add _ (measure_ne_top μ U)]
  · exact add_le_add hPL hC
  · exact ne_top_of_le_ne_top (measure_ne_top (μ.restrict L) univ) (finiteRankRoundingLoss_le n hn)

#print axioms DominationModel.rounding_upper

end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open InvariantsAndUniversality.MeasureExtensions
open scoped ENNReal NNReal BigOperators Topology
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1000000
variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
variable {p : S→X} (hp : Measurable p)
variable {P : Y→Measure S} [∀ j, IsFiniteMeasure (P j)]
variable {μ : Measure X} [IsFiniteMeasure μ]
variable (hP : ∀ i, (P i).map p=μ)
variable (hFull : GeneratedCompleteLiftFamily P p μ)
variable {L U : Set X} {N : X→ℕ} (M : DominationModel P p μ L U N)

theorem sharpRankWeights_exists {n : ℕ} (hn : 0<n) {N : X→ℕ} (hN : Measurable N)
    (hPos : ∀ᵐ x ∂μ.restrict L, 0<N x) :
    ∃ f : ℕ→X→ℝ≥0∞, finiteRowWeights μ L N f ∧
      ∀ x (s : Fin n→X→ℕ), 0<N x →
        ENNReal.ofReal (equalSlotLoss n (N x)) ≤ 1-∑' j,min (f j x) (averagedVertexWeights N s j x) := by
  classical
  let u (K : ℕ) : Fin K→ℝ :=
    if hk : 0<K then Classical.choose (rounding_integerSlots_sharp n K hn hk) else fun _ => 0
  have hU (K : ℕ) (hk : 0<K) :
      (∀ i, 0≤u K i) ∧ (∑ i,u K i=(n:ℝ)) ∧
      ∀ r : Fin K→ℕ, (∑ i,r i)≤n →
        (n:ℝ)*equalSlotLoss n K≤(n:ℝ)-integerSlotOverlap (u K) r := by
    simp only [u, dite_eq_left hk]
    exact Classical.choose_spec (rounding_integerSlots_sharp n K hn hk)
  let a (j K : ℕ) : ℝ≥0∞ :=
    if h : j<K then ENNReal.ofReal (u K ⟨j,h⟩/(n:ℝ)) else 0
  let f (j : ℕ) (x : X) := a j (N x)
  have hNr : (0:ℝ)<n := by exact_mod_cast hn
  have hMask (x : X) (j : ℕ) (hj : ¬ j<N x) : f j x=0 := by simp [f,a,hj]
  have hRead (x : X) (j : Fin (N x)) :
      f j.1 x=ENNReal.ofReal (u (N x) j/(n:ℝ)) := by simp [f,a,j.isLt]
  have hSum (x : X) (hk : 0<N x) : (∑' j,f j x)=1 := by
    rw [tsum_eq_sum (s := Finset.range (N x)) (fun j hj => hMask x j (by simpa using hj)),
      ← Fin.sum_univ_eq_sum_range (fun j => f j x)]
    simp_rw [hRead]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => div_nonneg ((hU _ hk).1 j) hNr.le),
      ← Finset.sum_div,(hU _ hk).2.1,div_self hNr.ne',ENNReal.ofReal_one]
  refine ⟨f,⟨fun j => (measurable_of_countable (a j)).comp hN,hMask,hPos.mono hSum⟩,?_⟩
  intro x s hk
  let w (j : Fin (N x)) := rawSlotCount (fun k => s k x) j.val
  have hSharp := (hU (N x) hk).2.2 w (rawSlotCount_subbudget _)
  have hEq : rawSlotOverlap N f (fun k => s k x) x = integerSlotOverlap (u (N x)) w := by
    unfold rawSlotOverlap integerSlotOverlap
    rw [← Fin.sum_univ_eq_sum_range (fun j => min ((n:ℝ)*(f j x).toReal) (rawSlotCount (fun k => s k x) j:ℝ))]
    apply Finset.sum_congr rfl
    intro j _
    rw [hRead,ENNReal.toReal_ofReal (div_nonneg ((hU _ hk).1 j) hNr.le),mul_div_cancel₀ _ hNr.ne']
  rw [← hEq] at hSharp
  have ht : (1-∑' j,min (f j x) (averagedVertexWeights N s j x))≠⊤ :=
    ne_top_of_le_ne_top (by simp) tsub_le_self
  rw [← ENNReal.ofReal_toReal ht]
  apply ENNReal.ofReal_le_ofReal
  rw [rawSlotLoss_converts hn N f s x (hMask x) (hSum x hk),le_div_iff₀ hNr]
  exact (mul_comm _ _).trans_le hSharp

include M hp hP in
theorem DominationModel.rounding_lower_finite {n : ℕ} (hn : 0<n) :
    ∃ f : ℕ→X→ℝ≥0∞, finiteRowWeights μ L N f ∧
      ∀ e : Fin n→TraceLiftIndex P p,
        (finiteRankRoundingLoss n μ L N).toReal ≤
          overlapDistance (simplexWeightLift M.simplex f) ((equalTraceAverage P p e).restrict (p ⁻¹' L)) := by
  obtain ⟨f,hf,hSharp⟩ := sharpRankWeights_exists hn M.measurableN M.positiveN
  refine ⟨f,hf,?_⟩
  intro e
  choose s hs hSa hRead using fun k => M.rawSelectorOfTrace hp hP (e k)
  let g := averagedVertexWeights N s
  have hg : finiteRowWeights μ L N g := averagedVertexWeights_valid hn M.measurableN hs hSa
  rw [M.equalTraceAverage_on_finite hp e s hs hSa hRead,M.finiteRoundingExactDistance hp hf hg]
  apply ENNReal.toReal_mono
  · exact ne_top_of_le_ne_top (measure_ne_top (μ.restrict L) univ)
      ((lintegral_mono (fun _ => tsub_le_self)).trans_eq (by simp))
  · exact lintegral_mono_ae (M.positiveN.mono fun x h => hSharp x s h)

#print axioms DominationModel.rounding_lower_finite
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open InvariantsAndUniversality.MeasureExtensions
open scoped ENNReal NNReal BigOperators Topology
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1060000
variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
variable {p : S→X} (hp : Measurable p)
variable {P : Y→Measure S} [∀ j, IsFiniteMeasure (P j)]
variable {μ : Measure X} [IsFiniteMeasure μ]
variable (hP : ∀ i, (P i).map p=μ)
variable (hFull : GeneratedCompleteLiftFamily P p μ)
variable {L U : Set X} {N : X→ℕ} (M : DominationModel P p μ L U N)

theorem measure_inf_add_subordinate (u v w : Measure S) [IsFiniteMeasure u] [IsFiniteMeasure v] :
    u⊓(v+w) ≤ (u⊓v)+(u⊓w) := by
  let s := u⊓(v+w)
  let a := s-v
  let b := s-a
  have hs : s≤u := inf_le_left
  have ha : a≤w := Measure.sub_le_of_le_add (by simpa [add_comm] using (show s≤v+w from inf_le_right))
  have has : a≤s := Measure.sub_le
  letI : IsFiniteMeasure s := isFiniteMeasure_of_le _ hs
  have hb : b≤v := Measure.sub_le_of_le_add <|
    (Measure.sub_le_iff_le_add (μ:=s) (ν:=v) (ξ:=a)).mp le_rfl |>.trans_eq (add_comm _ _)
  change s≤_
  rw [← Measure.sub_add_cancel_of_le has]
  exact add_le_add (le_inf (Measure.sub_le.trans hs) hb) (le_inf (has.trans hs) ha)

theorem measure_inf_finsetSum_subordinate {I : Type*} (u : Measure S) [IsFiniteMeasure u]
    (v : I→Measure S) [∀ j, IsFiniteMeasure (v j)] (J : Finset I) :
    u⊓(∑ j∈J,v j)≤∑ j∈J,u⊓v j := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | insert i J hi ih =>
    simp only [Finset.sum_insert hi]
    have h₁ : u⊓(v i+∑ j∈J,v j)≤(u⊓v i)+(u⊓(∑ j∈J,v j)) :=
      measure_inf_add_subordinate u (v i) (∑ j∈J,v j)
    exact h₁.trans (add_le_add (le_refl _) ih)

theorem finiteBandPart_finsetSum {I J : Type*} (G : I→Measure S)
    [∀ i, IsFiniteMeasure (G i)] (v : J→Measure S) [∀ j, IsFiniteMeasure (v j)] (t : Finset J) :
    finiteBandPart G (∑ j∈t,v j)=∑ j∈t,finiteBandPart G (v j) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp; exact le_antisymm (finiteBandPart_le _ _) bot_le
  | insert j t hj ih =>
    simp only [Finset.sum_insert hj]
    rw [finiteBandPart_add,ih]

def DominationModel.infiniteHead (m : ℕ) : Measure S :=
  Measure.sum (fun j : Fin m => ((m:ℝ≥0∞)⁻¹) • M.diffuseRow j.1)

include hp M in
theorem DominationModel.infiniteHead_map {m : ℕ} (hm : 0<m) :
    (M.infiniteHead m).map p=μ.restrict U := by
  have hmZ : (m:ℝ≥0∞)≠0 := by exact_mod_cast Nat.ne_of_gt hm
  unfold DominationModel.infiniteHead
  rw [Measure.map_sum hp.aemeasurable]
  have h (j : Fin m) : (((m:ℝ≥0∞)⁻¹) • M.diffuseRow j.1).map p =
      ((m:ℝ≥0∞)⁻¹) • μ.restrict U := by
    rw [Measure.map_smul _ hp.aemeasurable,(M.diffuseSpec j.1).1.2]
  simp only [h]
  ext A hA
  rw [Measure.sum_apply _ hA,tsum_fintype]
  simp only [Measure.smul_apply,smul_eq_mul,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [← mul_assoc,ENNReal.mul_inv_cancel hmZ (by simp),one_mul]

include M in
theorem DominationModel.infiniteHead_generated (m : ℕ) :
    CountablyGeneratedAC P (M.infiniteHead m) :=
  CountablyGeneratedAC.sum (fun j => (M.diffuseSpec j.1).1.1.smul _)

include hp hP M in
theorem DominationModel.infiniteHead_oneTrace_overlap {m : ℕ} (hm : 0<m) (e : TraceLiftIndex P p) :
    (M.infiniteHead m⊓P e.1) univ≤(m:ℝ≥0∞)⁻¹*μ U := by
  let a := M.diffuseRow
  let b := (P e.1).restrict (p ⁻¹' Lᶜ)
  have hbm : b.map p=μ.restrict U := by
    rw [show b=_ from rfl,← Measure.restrict_map hp M.measurableL.compl,hP,M.complements]
  have hbu : b univ=μ U := by
    rw [← preimage_univ (f := p),← Measure.map_apply hp MeasurableSet.univ,hbm,Measure.restrict_apply_univ]
  have hB : EventTrace p b := fun C hC => by
    obtain ⟨E,hE,hEq⟩ := e.2 C hC
    exact ⟨E,hE,Measure.restrict_le_self.absolutelyContinuous.ae_eq hEq⟩
  have hA (j : ℕ) : (a j).map p=μ.restrict U := (M.diffuseSpec j).1.2
  letI (j : ℕ) : IsFiniteMeasure (a j) :=
    measure_solidHull_finite hp ((hA j).trans_le Measure.restrict_le_self)
  let c : ℝ≥0 := ((m:ℝ≥0∞)⁻¹).toNNReal
  have hnz : (m:ℝ≥0∞)≠0 := by exact_mod_cast Nat.ne_of_gt hm
  have hc : (c:ℝ≥0∞)=(m:ℝ≥0∞)⁻¹ := ENNReal.coe_toNNReal (ENNReal.inv_ne_top.mpr hnz)
  let G (_ : Unit) := b
  have hAM (j : ℕ) : (a j).map p≤b.map p := (hA j).trans hbm.symm |>.le
  have hvM : (M.infiniteHead m).map p≤b.map p := (M.infiniteHead_map hp hm).trans hbm.symm |>.le
  letI : IsFiniteMeasure (M.infiniteHead m) :=
    measure_solidHull_finite hp (hvM.trans (hbm.trans_le Measure.restrict_le_self))
  have he : M.infiniteHead m⊓P e.1 = M.infiniteHead m⊓b := by
    have hS : (M.infiniteHead m) (p ⁻¹' Lᶜ)ᶜ=0 := by
      rw [← preimage_compl,← Measure.map_apply hp (M.measurableL.compl.compl),M.infiniteHead_map hp hm,
        ← M.complements,Measure.restrict_apply M.measurableL.compl.compl,compl_inter_self,measure_empty]
    exact finite_measure_supported_overlap _ _ (hp M.measurableL.compl) hS
  have hD (j : ℕ) : (a j⊓b) (M.diffuseCarrier j)ᶜ = 0 :=
    le_antisymm (((show a j⊓b≤a j from inf_le_left) _).trans_eq (M.diffuseSpec j).2) bot_le
  have hSub : Measure.sum (fun j => a j⊓b)≤b :=
    finite_measure_disjoint_sums_subordinate _ _ M.diffuseMeasurable M.diffuseDisjoint hD (fun _ => inf_le_right)
  have hSum : (∑ j : Fin m,a j.val⊓b) ≤ b := by
    apply (Measure.le_iff).mpr
    intro C hC
    rw [Measure.finsetSum_apply]
    calc
      _ = ∑ j∈Finset.range m,(a j⊓b) C := Fin.sum_univ_eq_sum_range (fun j => (a j⊓b) C) m
      _ ≤ ∑' j,(a j⊓b) C := ENNReal.sum_le_tsum _
      _ = (Measure.sum (fun j => a j⊓b)) C := (Measure.sum_apply _ hC).symm
      _ ≤ b C := hSub _
  have hV : M.infiniteHead m=(∑ j : Fin m,c • a j.val) := by
    unfold DominationModel.infiniteHead
    rw [Measure.sum_fintype,← hc]
    rfl
  rw [he,hV,← deterministic_principalPart_eq_inf hp _ b hB (by rwa [← hV]),finiteBandPart_finsetSum]
  have hProj (j : Fin m) : finiteBandPart G (c • a j.val)=c • (a j.val⊓b) := by
    rw [finiteBandPart_smul_nnreal,deterministic_principalPart_eq_inf hp _ b hB (hAM j.val)]
  change (∑ j : Fin m,finiteBandPart G (c • a j.val)) univ≤_
  rw [show (∑ j : Fin m,finiteBandPart G (c • a j.val)) =
    ∑ j : Fin m,c • (a j.val⊓b) from Finset.sum_congr rfl (fun j _ => hProj j),
    ← Finset.smul_sum,Measure.smul_apply]
  change (c:ℝ≥0∞)*(∑ j : Fin m,a j.val⊓b) univ≤_
  rw [hc,← hbu]
  gcongr

include hp hP M in
theorem DominationModel.infiniteHead_average_overlap {m n : ℕ} (hm : 0<m) (hn : 0<n)
    (e : Fin n→TraceLiftIndex P p) :
    (M.infiniteHead m⊓(equalTraceAverage P p e).restrict (p ⁻¹' Lᶜ)) univ ≤
      (n:ℝ≥0∞)*((m:ℝ≥0∞)⁻¹*μ U) := by
  let u := M.infiniteHead m
  let v := equalTraceAverage P p e
  letI : IsFiniteMeasure u := measure_solidHull_finite hp
    ((M.infiniteHead_map hp hm).trans_le Measure.restrict_le_self)
  have hi : (n:ℝ≥0∞)⁻¹≤1 := ENNReal.inv_le_one.mpr (by exact_mod_cast hn)
  have hV : v≤∑ k : Fin n,P (e k).1 := by
    apply Measure.le_iff.mpr
    intro A hA
    change (Measure.sum (fun k : Fin n => ((n:ℝ≥0∞)⁻¹) • P (e k).1)) A≤_
    rw [Measure.sum_apply _ hA,tsum_fintype,Measure.finsetSum_apply]
    exact Finset.sum_le_sum (fun j _ => by
      rw [Measure.smul_apply,smul_eq_mul]
      have hh : (n:ℝ≥0∞)⁻¹*(P (e j).1) A≤1*(P (e j).1) A := by gcongr
      simpa only [one_mul] using hh)
  calc
    _ ≤ (u⊓(∑ k : Fin n,P (e k).1)) univ :=
      (inf_le_inf le_rfl (Measure.restrict_le_self.trans hV)) _
    _ ≤ (∑ k : Fin n,u⊓P (e k).1) univ := measure_inf_finsetSum_subordinate u _ _ _
    _ ≤ _ := by
      rw [Measure.finsetSum_apply]
      exact (Finset.sum_le_sum (fun k _ => M.infiniteHead_oneTrace_overlap hp hP hm (e k))).trans_eq
        (by simp [nsmul_eq_mul])

#print axioms DominationModel.infiniteHead_average_overlap
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open InvariantsAndUniversality.MeasureExtensions
open scoped ENNReal NNReal BigOperators Topology
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1250000
variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
variable {p : S→X} (hp : Measurable p)
variable {P : Y→Measure S} [∀ j, IsFiniteMeasure (P j)]
variable {μ : Measure X} [IsFiniteMeasure μ]
variable (hP : ∀ i, (P i).map p=μ)
variable (hFull : GeneratedCompleteLiftFamily P p μ)
variable {L U : Set X} {N : X→ℕ} (M : DominationModel P p μ L U N)

include hp hP in
theorem equalTraceAverage_map {n : ℕ} (hn : 0<n) (e : Fin n→TraceLiftIndex P p) :
    (equalTraceAverage P p e).map p=μ := by
  have hnZ : (n:ℝ≥0∞)≠0 := by exact_mod_cast Nat.ne_of_gt hn
  unfold equalTraceAverage
  rw [Measure.map_sum hp.aemeasurable]
  simp_rw [Measure.map_smul _ hp.aemeasurable,hP]
  ext A hA
  rw [Measure.sum_apply _ hA,tsum_fintype]
  simp only [Measure.smul_apply,smul_eq_mul,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [← mul_assoc,ENNReal.mul_inv_cancel hnZ (by simp),one_mul]

def equalTraceBest (P : Y→Measure S) (p : S→X) (n : ℕ) (i : Y) : ℝ :=
  sInf (range fun e : Fin n→TraceLiftIndex P p => overlapDistance (P i) (equalTraceAverage P p e))

def equalTraceRadius (P : Y→Measure S) (p : S→X) (n : ℕ) : ℝ :=
  sSup (range (equalTraceBest P p n))

theorem overlapDistance_nonnegative_exact (a b : Measure S) [IsFiniteMeasure a] :
    0≤overlapDistance a b :=
  sub_nonneg.mpr (ENNReal.toReal_mono (measure_ne_top a univ)
    ((show a⊓b≤a from inf_le_left) univ))

theorem equalTraceBest_bddBelow (P : Y→Measure S) [∀ j, IsFiniteMeasure (P j)] (p : S→X)
    (n : ℕ) (i : Y) :
    BddBelow (range fun e : Fin n→TraceLiftIndex P p => overlapDistance (P i) (equalTraceAverage P p e)) := by
  refine ⟨0,?_⟩
  rintro _ ⟨e,rfl⟩
  exact overlapDistance_nonnegative_exact _ _

include hp hP hFull M in
theorem DominationModel.equalTraceRadius_exact (e₀ : TraceLiftIndex P p) {n : ℕ} (hn : 0<n) :
    equalTraceRadius P p n = (finiteRankRoundingLoss n μ L N + μ U).toReal := by
  letI : Nonempty Y := ⟨e₀.1⟩
  let A := finiteRankRoundingLoss n μ L N
  let U₀ := μ U
  let B := (A+U₀).toReal
  have hAF : A≠⊤ := ne_top_of_le_ne_top (measure_ne_top (μ.restrict L) univ)
    (finiteRankRoundingLoss_le n hn)
  have hUF : U₀≠⊤ := measure_ne_top μ U
  have hUpper (i : Y) : equalTraceBest P p n i ≤ B := by
    obtain ⟨e,he⟩ := M.rounding_upper hp hP hFull e₀ i hn
    exact (csInf_le (equalTraceBest_bddBelow P p n i) (mem_range_self e)).trans he
  have hBdd : BddAbove (range (equalTraceBest P p n)) := ⟨B,by
    rintro _ ⟨i,rfl⟩; exact hUpper i⟩
  have hNe (i : Y) : (range fun e : Fin n→TraceLiftIndex P p =>
      overlapDistance (P i) (equalTraceAverage P p e)).Nonempty := ⟨_,mem_range_self (fun _ => e₀)⟩
  refine le_antisymm (csSup_le (range_nonempty _) (by rintro _ ⟨i,rfl⟩; exact hUpper i)) ?_
  obtain ⟨f,hf,hMin⟩ := M.rounding_lower_finite hp hP hn
  let a := simplexWeightLift M.simplex f
  have ha := simplexWeightLift_exact M.simplex hp M.measurableL M.measurableN hf
  have he (m : ℕ) (hm : 0<m) :
      B-((n:ℝ≥0∞)*((m:ℝ≥0∞)⁻¹*μ U)).toReal ≤ equalTraceRadius P p n := by
    let u := M.infiniteHead m
    have hu : u.map p=μ.restrict U := M.infiniteHead_map hp hm
    letI : IsFiniteMeasure u := measure_solidHull_finite hp (hu.trans_le Measure.restrict_le_self)
    have hU : u univ=U₀ := by
      rw [← preimage_univ (f := p),← Measure.map_apply hp MeasurableSet.univ,hu,Measure.restrict_apply_univ]
    obtain ⟨i,hI,hL,hC⟩ := domination_finitePartial_patch P hp μ hFull M.measurableL
      a ha.2 ha.1 u (M.infiniteHead_generated _) (hu.trans M.complements.symm)
    apply (le_csInf (hNe i) ?_ : _≤equalTraceBest P p n i).trans
      (le_csSup hBdd (mem_range_self i))
    rintro _ ⟨e,rfl⟩
    let v := equalTraceAverage P p e
    letI : IsFiniteMeasure v := measure_solidHull_finite hp (equalTraceAverage_map hp hP hn e).le
    have hTail := M.infiniteHead_average_overlap hp hP hm hn e
    have hTop : (n:ℝ≥0∞)*((m:ℝ≥0∞)⁻¹*μ U)≠⊤ := ENNReal.mul_ne_top (by simp)
      (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by exact_mod_cast Nat.ne_of_gt hm)) hUF)
    have hr := ENNReal.toReal_mono hTop hTail
    have hb : overlapDistance u (v.restrict (p ⁻¹' Lᶜ)) ≥
        U₀.toReal-((n:ℝ≥0∞)*((m:ℝ≥0∞)⁻¹*μ U)).toReal := by
      rw [overlapDistance,hU]
      exact sub_le_sub_left hr _
    have hd := hMin e
    change B-((n:ℝ≥0∞)*((m:ℝ≥0∞)⁻¹*μ U)).toReal≤overlapDistance (P i) v
    rw [overlapDistance_cut_add _ _ (hp M.measurableL),← preimage_compl,hL,hC]
    change A.toReal≤overlapDistance a (v.restrict (p ⁻¹' L)) at hd
    rw [show B=(A+U₀).toReal from rfl,ENNReal.toReal_add hAF hUF]
    linarith
  by_contra hh
  have hh' : equalTraceRadius P p n < B := lt_of_not_ge hh
  let ε : ℝ := B-equalTraceRadius P p n
  have hε : 0<ε := sub_pos.mpr hh'
  obtain ⟨m,hm⟩ := exists_nat_gt (max 0 ((n:ℝ)*(μ U).toReal/ε))
  have hmR : (0:ℝ)<m := (le_max_left _ _).trans_lt hm
  have hmP : 0<m := by exact_mod_cast hmR
  have h := he m hmP
  have hS : ((n:ℝ≥0∞)*((m:ℝ≥0∞)⁻¹*μ U)).toReal<ε := by
    simp only [ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_natCast]
    have hm' := (le_max_right 0 ((n:ℝ)*(μ U).toReal/ε)).trans_lt hm
    have hm'' := (div_lt_iff₀ hε).mp hm'
    calc
      (n:ℝ)*((m:ℝ)⁻¹*(μ U).toReal) = ((n:ℝ)*(μ U).toReal)/(m:ℝ) := by
        rw [div_eq_mul_inv]; ring
      _ < ε := (div_lt_iff₀ hmR).mpr (hm''.trans_eq (mul_comm _ _))
  exact (not_lt_of_ge h) (by dsimp [ε] at hS; linarith)

#print axioms DominationModel.equalTraceRadius_exact
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open InvariantsAndUniversality.MeasureExtensions
open scoped ENNReal NNReal BigOperators Topology
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1050000

def scaledSlotLoss (n K : ℕ) : ℝ :=
  let s : ℕ := min n (K/2)
  (s:ℝ)*((K:ℝ)-(s:ℝ))/(K:ℝ)

theorem scaledSlotLoss_eq (n K : ℕ) (hn : 0<n) :
    scaledSlotLoss n K=(n:ℝ)*equalSlotLoss n K := by
  by_cases hK : K=0
  · simp [scaledSlotLoss,equalSlotLoss,equalSlotLossCandidate,hK]
  · have hnR : (n:ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt hn
    have hKR : (K:ℝ)≠0 := by exact_mod_cast hK
    unfold scaledSlotLoss equalSlotLoss equalSlotLossCandidate
    field_simp

theorem scaledSlotLoss_nonneg (n K : ℕ) : 0≤scaledSlotLoss n K := by
  let s : ℕ := min n (K/2)
  have hs : s≤K := by dsimp [s]; omega
  have hh : (s:ℝ)≤K := by exact_mod_cast hs
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hh)) (Nat.cast_nonneg _)

theorem equalSlotLoss_nonneg_exact (n K : ℕ) (hn : 0<n) : 0≤equalSlotLoss n K := by
  have hN : (0:ℝ)<n := by exact_mod_cast hn
  have h := scaledSlotLoss_nonneg n K
  rw [scaledSlotLoss_eq n K hn] at h
  exact nonneg_of_mul_nonneg_right h hN

theorem scaledSlotLoss_le_rank (n K : ℕ) : scaledSlotLoss n K≤(K:ℝ) := by
  by_cases hK : K=0
  · simp [scaledSlotLoss,hK]
  · let s : ℕ := min n (K/2)
    have hs : s≤K := by dsimp [s]; omega
    have hKR : (0:ℝ)<K := by exact_mod_cast Nat.pos_of_ne_zero hK
    have hh : (s:ℝ)≤K := by exact_mod_cast hs
    change (s:ℝ)*((K:ℝ)-(s:ℝ))/(K:ℝ)≤(K:ℝ)
    apply (div_le_iff₀ hKR).mpr
    exact mul_le_mul hh (sub_le_self _ (Nat.cast_nonneg _)) (sub_nonneg.mpr hh) hKR.le

theorem scaledSlotLoss_mono (K : ℕ) : Monotone (fun n => scaledSlotLoss n K) := by
  intro n m hnm
  by_cases hK : K=0
  · simp [scaledSlotLoss,hK]
  · let s : ℕ := min n (K/2)
    let t : ℕ := min m (K/2)
    have hs : s≤t := min_le_min_right _ hnm
    have htK : s+t≤K := by dsimp [s,t]; omega
    have hKR : (0:ℝ)<K := by exact_mod_cast Nat.pos_of_ne_zero hK
    have h₁ : (0:ℝ)≤(t:ℝ)-(s:ℝ) := sub_nonneg.mpr (by exact_mod_cast hs)
    have h₂ : (0:ℝ)≤(K:ℝ)-(s:ℝ)-(t:ℝ) := by
      have h : (s:ℝ)+(t:ℝ)≤K := by exact_mod_cast htK
      linarith
    apply (div_le_div_iff_of_pos_right hKR).mpr
    change (s:ℝ)*((K:ℝ)-(s:ℝ))≤(t:ℝ)*((K:ℝ)-(t:ℝ))
    nlinarith [mul_nonneg h₁ h₂]

theorem scaledSlotLoss_strict_succ {n K : ℕ} (hK : 2*n+1<K) :
    scaledSlotLoss n K < scaledSlotLoss (n+1) K := by
  have hKR : (0:ℝ)<K := by exact_mod_cast (show 0<K by omega)
  have hs : min n (K/2)=n := by omega
  have ht : min (n+1) (K/2)=n+1 := by omega
  simp only [scaledSlotLoss,hs,ht,Nat.cast_add,Nat.cast_one]
  apply (div_lt_div_iff_of_pos_right hKR).mpr
  have h : (2:ℝ)*n+1<K := by exact_mod_cast hK
  nlinarith

theorem scaledSlotLoss_plateau {n m K : ℕ} (hn : K/2≤n) (hm : K/2≤m) :
    scaledSlotLoss n K=scaledSlotLoss m K := by
  simp [scaledSlotLoss,min_eq_right hn,min_eq_right hm]

theorem scaledSlotLoss_four_lower {K n : ℕ} (hK : 0<K) (hn : K/2≤n) :
    (K:ℝ)≤1+4*scaledSlotLoss n K := by
  have hKR : (0:ℝ)<K := by exact_mod_cast hK
  let s : ℕ := K/2
  have hN₁ : (2:ℝ)*(s:ℝ)≤K := by exact_mod_cast (show 2*s≤K by dsimp [s]; omega)
  have hN₂ : (K:ℝ) ≤ (2:ℝ)*(s:ℝ)+1 := by exact_mod_cast (show K≤2*s+1 by dsimp [s]; omega)
  have hDiff : (0:ℝ)≤(K:ℝ)-2*(s:ℝ) := by linarith
  have hDiff' : (K:ℝ)-2*(s:ℝ)≤1 := by linarith
  have hh : ((K:ℝ)-2*(s:ℝ))^2≤K := by
    have h := mul_le_mul hDiff' hDiff' hDiff (by norm_num : (0:ℝ)≤1)
    have hkR : (1:ℝ)≤K := by exact_mod_cast hK
    nlinarith
  unfold scaledSlotLoss
  rw [min_eq_right hn]
  change (K:ℝ)≤1+4*((s:ℝ)*((K:ℝ)-(s:ℝ))/(K:ℝ))
  have he : ((K:ℝ)-1)*(K:ℝ)≤4*((s:ℝ)*((K:ℝ)-(s:ℝ))) := by nlinarith
  have hD := (le_div_iff₀ hKR).mpr he
  calc
    (K:ℝ) = 1+((K:ℝ)-1) := by ring
    _ ≤ 1+4*((s:ℝ)*((K:ℝ)-(s:ℝ)))/(K:ℝ) := add_le_add_right hD _
    _ = _ := by ring

#print axioms scaledSlotLoss_mono
#print axioms scaledSlotLoss_strict_succ
#print axioms scaledSlotLoss_four_lower
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open InvariantsAndUniversality.MeasureExtensions
open scoped ENNReal NNReal BigOperators Topology
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1000000
variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
variable {p : S→X} (hp : Measurable p)
variable {P : Y→Measure S} [∀ j, IsFiniteMeasure (P j)]
variable {μ : Measure X} [IsFiniteMeasure μ]
variable (hP : ∀ i, (P i).map p=μ)
variable (hFull : GeneratedCompleteLiftFamily P p μ)
variable {L U : Set X} {N : X→ℕ} (M : DominationModel P p μ L U N)

def equalSlotLossRank (n : ℕ) (k : ℕ∞) : ℝ≥0∞ :=
  ENat.recTopCoe 1 (fun K => ENNReal.ofReal (equalSlotLoss n K)) k

include hp hP hFull in
theorem equalTraceRadius_integral_exact (e₀ : TraceLiftIndex P p)
    {R : ℕ→Set X} (hRa : Antitone R)
    {N : X→ℕ} (hRank : ∀ x ∈ ⋃ j,R j \ R (j+1), x∈R (N x) \ R (N x+1))
    (M : DominationModel P p μ (⋃ j,R j \ R (j+1)) (⋂ j,R j) N)
    {n : ℕ} (hn : 0<n) :
    equalTraceRadius P p n = (∫⁻ x, equalSlotLossRank n (profileRank R x) ∂μ).toReal := by
  let L := ⋃ j,R j \ R (j+1)
  let U := ⋂ j,R j
  have hF : ∫⁻ x, equalSlotLossRank n (profileRank R x) ∂(μ.restrict L) =
      finiteRankRoundingLoss n μ L N := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem M.measurableL] with x hx
    have h := dominationRank_at_finite hRa (hRank x hx)
    rw [dominationRank_eq_profile hRa] at h
    have h' : profileRank R x=(N x:ℕ∞) := ENat.toENNReal_inj.mp (by simpa only [ENat.toENNReal_coe] using h)
    rw [h']
    rfl
  have hU : ∫⁻ x, equalSlotLossRank n (profileRank R x) ∂(μ.restrict U) = μ U := by
    have h : (fun x => equalSlotLossRank n (profileRank R x)) =ᵐ[μ.restrict U]
        (fun _ => (1:ℝ≥0∞)) := by
      filter_upwards [ae_restrict_mem M.measurableU] with x hx
      have h := dominationRank_at_infinite hx
      rw [dominationRank_eq_profile hRa] at h
      have h' : profileRank R x=⊤ := ENat.toENNReal_eq_top.mp h
      rw [h']
      rfl
    rw [lintegral_congr_ae h,lintegral_const,one_mul,Measure.restrict_apply_univ]
  rw [M.equalTraceRadius_exact hp hP hFull e₀ hn,← lintegral_add_compl _ M.measurableL,M.complements,hF,hU]

include hp hP hFull in
theorem equalTraceRadius_rankIntegral (e₀ : TraceLiftIndex P p) :
    ∃ R : ℕ→Set X, Antitone R ∧
      (∀ n, ObservationRankLevel P p μ {C | MeasurableSet C} n (R n)) ∧
      ∀ n, 0<n → equalTraceRadius P p n=(∫⁻ x, equalSlotLossRank n (profileRank R x) ∂μ).toReal := by
  letI : Nonempty Y := ⟨e₀.1⟩
  obtain ⟨R,hRa,hR,N,hN,⟨M⟩⟩ := dominationModel_exists P hp μ hP hFull
  exact ⟨R,hRa,hR,fun n hn => equalTraceRadius_integral_exact hp hP hFull e₀ hRa hN M hn⟩

#print axioms equalTraceRadius_rankIntegral
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open InvariantsAndUniversality.MeasureExtensions
open scoped ENNReal NNReal BigOperators Topology
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1150000
variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
variable {p : S→X} (hp : Measurable p)
variable {P : Y→Measure S} [∀ j, IsFiniteMeasure (P j)]
variable {μ : Measure X} [IsFiniteMeasure μ]
variable (hP : ∀ i, (P i).map p=μ)
variable (hFull : GeneratedCompleteLiftFamily P p μ)
variable {L U : Set X} {N : X→ℕ} (M : DominationModel P p μ L U N)

def finiteScaledRoundingLoss (n : ℕ) (μ : Measure X) (L : Set X) (N : X→ℕ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (scaledSlotLoss n (N x)) ∂(μ.restrict L)

theorem finiteScaledRoundingLoss_eq {n : ℕ} (hn : 0<n) :
    finiteScaledRoundingLoss n μ L N=(n:ℝ≥0∞)*finiteRankRoundingLoss n μ L N := by
  unfold finiteScaledRoundingLoss finiteRankRoundingLoss
  simp_rw [scaledSlotLoss_eq n _ hn,ENNReal.ofReal_mul (Nat.cast_nonneg n),ENNReal.ofReal_natCast]
  rw [lintegral_const_mul' _ _ (by simp)]

theorem finiteScaledRoundingLoss_ne_top {n : ℕ} (hn : 0<n) :
    finiteScaledRoundingLoss n μ L N≠⊤ := by
  rw [finiteScaledRoundingLoss_eq hn]
  exact ENNReal.mul_ne_top (by simp) (ne_top_of_le_ne_top (measure_ne_top (μ.restrict L) univ)
    (finiteRankRoundingLoss_le n hn))

include M hp hP hFull in
theorem DominationModel.scaledRadius_exact (e₀ : TraceLiftIndex P p) {n : ℕ} (hn : 0<n) :
    (n:ℝ)*equalTraceRadius P p n =
      (finiteScaledRoundingLoss n μ L N).toReal+(n:ℝ)*(μ U).toReal := by
  rw [M.equalTraceRadius_exact hp hP hFull e₀ hn,finiteScaledRoundingLoss_eq hn,ENNReal.toReal_mul,
    ENNReal.toReal_natCast,ENNReal.toReal_add (ne_top_of_le_ne_top (measure_ne_top (μ.restrict L) univ)
      (finiteRankRoundingLoss_le n hn)) (measure_ne_top μ U),mul_add]

theorem equalSlotLoss_tendsto_zero (K : ℕ) :
    Tendsto (fun n : ℕ => ENNReal.ofReal (equalSlotLoss (n+1) K)) atTop (𝓝 0) := by
  have h := tendsto_const_div_atTop_nhds_zero_nat (𝕜:=ℝ) (scaledSlotLoss (K/2) K)
  have h' := h.comp (tendsto_add_atTop_nat 1)
  have he : (fun n : ℕ => scaledSlotLoss (K/2) K / ((n+1 : ℕ):ℝ)) =ᶠ[atTop]
      fun n => equalSlotLoss (n+1) K := by
    filter_upwards [eventually_ge_atTop (K/2)] with n hn
    have hP := scaledSlotLoss_plateau (n:=K/2) (m:=n+1) (K:=K) le_rfl (hn.trans (Nat.le_succ _))
    rw [hP,scaledSlotLoss_eq _ _ (Nat.succ_pos n),mul_div_cancel_left₀ _ (by positivity : ((n+1 : ℕ):ℝ)≠0)]
  have hg : Tendsto (fun n : ℕ => equalSlotLoss (n+1) K) atTop (𝓝 0) :=
    h'.congr' he
  simpa only [ENNReal.ofReal_zero,Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp hg

include M hp hP hFull in
theorem DominationModel.equalTraceRadius_limit (e₀ : TraceLiftIndex P p) :
    Tendsto (fun n : ℕ => equalTraceRadius P p (n+1)) atTop (𝓝 ((μ U).toReal)) := by
  have hDC := tendsto_lintegral_of_dominated_convergence (μ:=μ.restrict L)
    (F:=fun n : ℕ => fun x => ENNReal.ofReal (equalSlotLoss (n+1) (N x))) (f:=fun _ => 0)
    (fun _ => 1)
    (fun n => (measurable_of_countable (fun K => ENNReal.ofReal (equalSlotLoss (n+1) K))).comp M.measurableN)
    (fun n => Eventually.of_forall fun x => equalSlotLoss_le_one_ofReal (n+1) (N x) (Nat.succ_pos _))
    (by simp)
    (Eventually.of_forall fun x => equalSlotLoss_tendsto_zero (N x))
  have hD : Tendsto (fun n : ℕ => finiteRankRoundingLoss (n+1) μ L N) atTop (𝓝 0) := by
    simpa only [finiteRankRoundingLoss,lintegral_zero] using hDC
  have he := hD.add (tendsto_const_nhds (x:=μ U))
  have hh := (ENNReal.tendsto_toReal (measure_ne_top μ U)).comp (zero_add (μ U) ▸ he)
  simpa only [Function.comp_def,← M.equalTraceRadius_exact hp hP hFull e₀ (Nat.succ_pos _)] using hh

include M hp hP hFull in
theorem DominationModel.scaledRadius_bdd_iff (e₀ : TraceLiftIndex P p) :
    BddAbove (range (fun n : ℕ => ((n+1 : ℕ):ℝ)*equalTraceRadius P p (n+1))) ↔
      μ U=0 ∧ (∫⁻ x, (N x:ℝ≥0∞) ∂(μ.restrict L))<⊤ := by
  constructor
  · rintro ⟨b,hb⟩
    have h (n : ℕ) : (finiteScaledRoundingLoss (n+1) μ L N).toReal+((n+1:ℕ):ℝ)*(μ U).toReal≤b := by
      rw [← M.scaledRadius_exact hp hP hFull e₀ (Nat.succ_pos n)]
      exact hb (mem_range_self n)
    have hU : μ U=0 := by
      by_contra hz
      have hP : 0<(μ U).toReal :=
        ENNReal.toReal_pos_iff.mpr ⟨pos_iff_ne_zero.mpr hz,(measure_lt_top μ _ )⟩
      obtain ⟨k,hk⟩ := exists_nat_gt (b/(μ U).toReal)
      have he := (div_lt_iff₀ hP).mp hk
      have hm : (k:ℝ)*(μ U).toReal≤((k+1:ℕ):ℝ)*(μ U).toReal :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hP.le
      exact (not_lt_of_ge (h k)) (he.trans_le (hm.trans (le_add_of_nonneg_left ENNReal.toReal_nonneg)))
    let v (n : ℕ) (x : X) := ENNReal.ofReal (scaledSlotLoss (n+1) (N x))
    have hVmeas (n : ℕ) : Measurable (v n) :=
      (measurable_of_countable (fun K => ENNReal.ofReal (scaledSlotLoss (n+1) K))).comp M.measurableN
    have hVmono : Monotone v := fun n m hnm x =>
      ENNReal.ofReal_le_ofReal (scaledSlotLoss_mono (N x) (Nat.succ_le_succ hnm))
    have hTop : (∫⁻ x, ⨆ n,v n x ∂μ.restrict L)≠⊤ := by
      rw [lintegral_iSup hVmeas hVmono]
      apply ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := b))
      apply iSup_le
      intro n
      have hb' : (∫⁻ x, v n x ∂μ.restrict L).toReal≤b := by
        simpa [v,finiteScaledRoundingLoss,hU] using h n
      exact (ENNReal.ofReal_toReal (finiteScaledRoundingLoss_ne_top (μ:=μ) (L:=L) (N:=N)
        (Nat.succ_pos n))).symm.trans_le (ENNReal.ofReal_le_ofReal hb')
    refine ⟨hU,?_⟩
    have hC : (∫⁻ x, (N x:ℝ≥0∞) ∂μ.restrict L)≤
      (μ.restrict L) univ + 4*(∫⁻ x, ⨆ n,v n x ∂μ.restrict L) := by
      have hc : (μ.restrict L) univ=∫⁻ _ : X, (1:ℝ≥0∞) ∂μ.restrict L := by simp
      rw [← lintegral_const_mul' _ _ (by simp),hc,← lintegral_add_left measurable_const]
      apply lintegral_mono_ae
      filter_upwards [M.positiveN] with x hx
      let k := N x/2
      have hh := scaledSlotLoss_four_lower hx (show N x/2≤k+1 by omega)
      have hhNN := ENNReal.ofReal_le_ofReal hh
      rw [ENNReal.ofReal_natCast,ENNReal.ofReal_add (by norm_num)
        (mul_nonneg (by norm_num) (scaledSlotLoss_nonneg _ _)), ENNReal.ofReal_one,
        ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat] at hhNN
      have hb : v k x≤⨆ n,v n x := le_iSup (fun n => v n x) k
      have hh' : (1:ℝ≥0∞)+4*v k x≤1+4*(⨆ n,v n x) := by
        apply add_le_add le_rfl
        gcongr
      exact hhNN.trans hh'
    exact lt_top_iff_ne_top.mpr (ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
      ⟨measure_ne_top _ _,ENNReal.mul_ne_top (by simp) hTop⟩) hC)
  · rintro ⟨hU,hN⟩
    let b := (∫⁻ x, (N x : ℝ≥0∞) ∂μ.restrict L).toReal
    refine ⟨b,?_⟩
    rintro _ ⟨n,rfl⟩
    change ((n+1:ℕ):ℝ)*equalTraceRadius P p (n+1)≤b
    rw [M.scaledRadius_exact hp hP hFull e₀ (Nat.succ_pos n),hU,ENNReal.toReal_zero,mul_zero,add_zero]
    exact ENNReal.toReal_mono hN.ne (lintegral_mono (fun x => by
      have h := ENNReal.ofReal_le_ofReal (scaledSlotLoss_le_rank (n+1) (N x))
      rwa [ENNReal.ofReal_natCast] at h))

#print axioms DominationModel.equalTraceRadius_limit
#print axioms DominationModel.scaledRadius_bdd_iff
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open InvariantsAndUniversality.MeasureExtensions
open scoped ENNReal NNReal BigOperators Topology
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1150000
variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
variable {p : S→X} (hp : Measurable p)
variable {P : Y→Measure S} [∀ j, IsFiniteMeasure (P j)]
variable {μ : Measure X} [IsFiniteMeasure μ]
variable (hP : ∀ i, (P i).map p=μ)
variable (hFull : GeneratedCompleteLiftFamily P p μ)
variable {L U : Set X} {N : X→ℕ} (M : DominationModel P p μ L U N)

include M hp hP hFull in
theorem DominationModel.scaledRadius_eventually_constant_iff (e₀ : TraceLiftIndex P p) :
    (∃ b : ℝ, ∀ᶠ n : ℕ in atTop, ((n+1:ℕ):ℝ)*equalTraceRadius P p (n+1)=b) ↔
      μ U=0 ∧ ∃ K : ℕ, ∀ᵐ x ∂μ.restrict L, N x≤K := by
  constructor
  · rintro ⟨b,hb⟩
    obtain ⟨l,hl⟩ := eventually_atTop.mp hb
    have hBound : BddAbove (range (fun n : ℕ => ((n+1 : ℕ):ℝ)*equalTraceRadius P p (n+1))) := by
      let r (n : ℕ) := ((n+1:ℕ):ℝ)*equalTraceRadius P p (n+1)
      obtain ⟨j,hj,hjmax⟩ := Finset.exists_max_image (Finset.range (l+1)) r
        ⟨0,Finset.mem_range.mpr (Nat.succ_pos l)⟩
      refine ⟨max b (r j),?_⟩
      rintro _ ⟨i,rfl⟩
      by_cases hi : l ≤ i
      · exact (hl i hi).le.trans (le_max_left _ _)
      · exact (hjmax i (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)
    have hU := ((M.scaledRadius_bdd_iff hp hP hFull e₀).mp hBound).1
    refine ⟨hU,2*(l+1)+1,?_⟩
    let f (x : X) := ENNReal.ofReal (scaledSlotLoss (l+1) (N x))
    let g (x : X) := ENNReal.ofReal (scaledSlotLoss (l+1+1) (N x))
    have fMeas : Measurable f :=
      (measurable_of_countable (fun k => ENNReal.ofReal (scaledSlotLoss (l+1) k))).comp M.measurableN
    have gMeas : Measurable g :=
      (measurable_of_countable (fun k => ENNReal.ofReal (scaledSlotLoss (l+1+1) k))).comp M.measurableN
    have hf : (∫⁻ x,f x ∂μ.restrict L)≠⊤ := finiteScaledRoundingLoss_ne_top (Nat.succ_pos l)
    have hg : (∫⁻ x,g x ∂μ.restrict L)≠⊤ := finiteScaledRoundingLoss_ne_top (Nat.succ_pos (l+1))
    have he : (∫⁻ x,f x ∂μ.restrict L)=(∫⁻ x,g x ∂μ.restrict L) := by
      apply (ENNReal.toReal_eq_toReal_iff' hf hg).mp
      have h1 := M.scaledRadius_exact hp hP hFull e₀ (Nat.succ_pos l)
      have h2 := M.scaledRadius_exact hp hP hFull e₀ (Nat.succ_pos (l+1))
      rw [hU,ENNReal.toReal_zero,mul_zero,add_zero,hl _ le_rfl] at h1
      rw [hU,ENNReal.toReal_zero,mul_zero,add_zero,hl _ (Nat.le_succ _)] at h2
      exact h1.symm.trans h2
    have eq : f =ᵐ[μ.restrict L] g := ae_eq_of_ae_le_of_lintegral_le
      (Eventually.of_forall (fun x => ENNReal.ofReal_le_ofReal (scaledSlotLoss_mono (N x) (Nat.le_succ _))))
      hf gMeas.aemeasurable he.ge
    filter_upwards [eq] with x hx
    by_contra hh
    have hStrict := scaledSlotLoss_strict_succ (lt_of_not_ge hh)
    exact (ENNReal.ofReal_lt_ofReal_iff
      ((scaledSlotLoss_nonneg (l+1) (N x)).trans_lt hStrict)).mpr hStrict |>.ne hx
  · rintro ⟨hU,K,hK⟩
    let b := (finiteScaledRoundingLoss (K+1) μ L N).toReal
    refine ⟨b,eventually_atTop.mpr ⟨K,?_⟩⟩
    intro n hn
    rw [M.scaledRadius_exact hp hP hFull e₀ (Nat.succ_pos n),hU,ENNReal.toReal_zero,mul_zero,add_zero]
    apply congrArg ENNReal.toReal
    unfold finiteScaledRoundingLoss
    apply lintegral_congr_ae
    filter_upwards [hK] with x hx
    rw [scaledSlotLoss_plateau (K:=N x) (n:=n+1) (m:=K+1) (by omega) (by omega)]

include hp hP hFull M in
theorem DominationModel.equalTraceRadius_weakCompact_iff (e₀ : TraceLiftIndex P p)
    {R : ℕ→Set X} (hR : ∀ n, ObservationRankLevel P p μ {C | MeasurableSet C} n (R n))
    (hU : U=⋂ n,R n) :
    IsCompact (range (fun y => physicalWeakRead (P y))) ↔
      Tendsto (fun n : ℕ => equalTraceRadius P p (n+1)) atTop (𝓝 0) := by
  letI : Nonempty Y := ⟨e₀.1⟩
  rw [weakCompact_iff_literal_infinite_rank P hp μ hP hFull hR,← hU]
  constructor
  · intro he
    simpa [he] using M.equalTraceRadius_limit hp hP hFull e₀
  · intro h
    have h' := tendsto_nhds_unique (M.equalTraceRadius_limit hp hP hFull e₀) h
    exact ((ENNReal.toReal_eq_zero_iff _).mp h').resolve_right (measure_ne_top _ _)

include hp hP hFull M in
theorem DominationModel.equalTraceRadius_orderBounded_iff (e₀ : TraceLiftIndex P p) :
    (∃ ξ : Measure S, IsFiniteMeasure ξ ∧ ∀ y, P y≤ξ) ↔
      BddAbove (range (fun n : ℕ => ((n+1:ℕ):ℝ)*equalTraceRadius P p (n+1))) := by
  letI : Nonempty Y := ⟨e₀.1⟩
  exact (M.upperMeasure_exact hp hP hFull).trans (M.scaledRadius_bdd_iff hp hP hFull e₀).symm

#print axioms DominationModel.equalTraceRadius_orderBounded_iff
#print axioms DominationModel.equalTraceRadius_weakCompact_iff
#print axioms DominationModel.scaledRadius_eventually_constant_iff
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open InvariantsAndUniversality.MeasureExtensions
open scoped ENNReal NNReal BigOperators Topology
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1150000
variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
variable {p : S→X} (hp : Measurable p)
variable {P : Y→Measure S} [∀ j, IsFiniteMeasure (P j)]
variable {μ : Measure X} [IsFiniteMeasure μ]
variable (hP : ∀ i, (P i).map p=μ)
variable (hFull : GeneratedCompleteLiftFamily P p μ)
variable {L U : Set X} {N : X→ℕ} (M : DominationModel P p μ L U N)

theorem equalSlotLoss_one_exact {K : ℕ} (hK : 0<K) :
    ENNReal.ofReal (equalSlotLoss 1 K) = 1-(K:ℝ≥0∞)⁻¹ := by
  by_cases hz : K=1
  · simp [hz,equalSlotLoss,equalSlotLossCandidate]
  · have he : min 1 (K/2)=1 := by omega
    unfold equalSlotLoss equalSlotLossCandidate
    simp only [he,Nat.cast_one,one_mul]
    have hkR : (0:ℝ)<K := by exact_mod_cast hK
    have he : ((K:ℝ)-1)/(K:ℝ)=1-1/(K:ℝ) := by field_simp
    rw [he,ENNReal.ofReal_sub _ (by positivity),ENNReal.ofReal_one,ENNReal.ofReal_div_of_pos hkR,
      ENNReal.ofReal_one,ENNReal.ofReal_natCast,one_div]

include M hp hP hFull in
theorem DominationModel.equalTraceRadius_one_internal (e₀ : TraceLiftIndex P p) :
    equalTraceRadius P p 1=(⨅ y, liftRadiusAt P (P y)) := by
  letI : Nonempty Y := ⟨e₀.1⟩
  rw [M.metric_radius_exact hp hP hFull,M.equalTraceRadius_exact hp hP hFull e₀ (by decide : 0<1),
    DominationModel.radius,add_comm]
  congr 2
  apply lintegral_congr_ae
  exact M.positiveN.mono (fun _ h => equalSlotLoss_one_exact h)

theorem rounding_profile_rank_cap_ae_iff {R : ℕ→Set X} (hR : Antitone R)
    (K : ℕ) : (∀ᵐ x ∂μ, profileRank R x≤(K:ℕ∞)) ↔ μ (R (K+1))=0 := by
  rw [ae_iff]
  have he : {x | ¬ profileRank R x≤(K:ℕ∞)}=R (K+1) := by
    ext x
    change ¬ profileRank R x≤(K:ℕ∞) ↔ x∈R (K+1)
    rw [← profileRank_threshold hR]
    have h (a : ℕ∞) : (K:ℕ∞)<a ↔ ((K+1:ℕ):ℕ∞)≤a :=
      ENat.recTopCoe (iff_of_true (ENat.natCast_lt_top _) le_top) (fun m => by norm_cast) a
    exact (not_le).trans (h _)
  rw [he]

include M in
theorem DominationModel.profileEssentialBound_iff {R : ℕ→Set X} (hR : Antitone R)
    (_hL : L=⋃ n,R n \ R (n+1)) (hU : U=⋂ n,R n)
    (hN : ∀ x∈L, x∈R (N x) \ R (N x+1)) :
    (∃ K : ℕ, ∀ᵐ x ∂μ, profileRank R x≤(K:ℕ∞)) ↔
      μ U=0 ∧ ∃ K : ℕ, ∀ᵐ x ∂μ.restrict L, N x≤K := by
  have hLF (x : X) (hx : x∈L) : profileRank R x=(N x:ℕ∞) := by
    have h := dominationRank_at_finite hR (hN x hx)
    rw [dominationRank_eq_profile hR] at h
    exact ENat.toENNReal_inj.mp (by simpa only [ENat.toENNReal_coe] using h)
  have hUI (x : X) (hx : x∈U) : profileRank R x=⊤ := by
    have h := dominationRank_at_infinite (hU ▸ hx)
    rw [dominationRank_eq_profile hR] at h
    exact ENat.toENNReal_eq_top.mp h
  constructor
  · rintro ⟨K,hK⟩
    have hZ := (rounding_profile_rank_cap_ae_iff hR K).mp hK
    have hS : U⊆R (K+1) := by rw [hU]; exact iInter_subset _ _
    refine ⟨measure_mono_null hS hZ,⟨K,?_⟩⟩
    filter_upwards [ae_restrict_of_ae hK,ae_restrict_mem M.measurableL] with x hx hxl
    rw [hLF x hxl] at hx
    exact_mod_cast hx
  · rintro ⟨hz,K,hK⟩
    refine ⟨K,ae_of_ae_restrict_of_ae_restrict_compl L ?_ ?_⟩
    · filter_upwards [hK,ae_restrict_mem M.measurableL] with x hx hxl
      rw [hLF x hxl]
      exact_mod_cast hx
    · rw [M.complements,Measure.restrict_eq_zero.mpr hz]
      simp

include M hp hP hFull in
theorem DominationModel.equalTraceRadius_ideals_iff (e₀ : TraceLiftIndex P p)
    {R : ℕ→Set X} (hR : Antitone R)
    (hLv : ∀ n, ObservationRankLevel P p μ {C | MeasurableSet C} n (R n))
    (hL : L=⋃ n,R n \ R (n+1)) (hU : U=⋂ n,R n)
    (hN : ∀ x∈L, x∈R (N x) \ R (N x+1)) :
    GeneratedSignedIdeal P (fun _ => True)=GeneratedSignedIdeal P (IdealAffineExtreme P) ↔
      ∃ b : ℝ, ∀ᶠ n : ℕ in atTop, ((n+1:ℕ):ℝ)*equalTraceRadius P p (n+1)=b := by
  letI : Nonempty Y := ⟨e₀.1⟩
  obtain ⟨T,hT,hTL,hIdeals,_⟩ := algebraicIdeals_rank_exact P hp μ hP hFull
  have hEq (j : ℕ) : R j=ᵐ[μ]T j := by
    filter_upwards [rankLevel_ae_antitone (hLv j) (hTL j) le_rfl,
      rankLevel_ae_antitone (hTL j) (hLv j) le_rfl] with x hx hy
    exact propext ⟨hx,hy⟩
  have hTransfer :
      (∃ K : ℕ, ∀ᵐ x ∂μ, profileRank T x≤(K:ℕ∞)) ↔
        (∃ K : ℕ, ∀ᵐ x ∂μ, profileRank R x≤(K:ℕ∞)) := by
    apply exists_congr
    intro K
    rw [rounding_profile_rank_cap_ae_iff hT,rounding_profile_rank_cap_ae_iff hR,measure_congr (hEq (K+1))]
  exact hIdeals.trans (hTransfer.trans ((M.profileEssentialBound_iff hR hL hU hN).trans
    (M.scaledRadius_eventually_constant_iff hp hP hFull e₀).symm))

#print axioms DominationModel.equalTraceRadius_one_internal
#print axioms DominationModel.equalTraceRadius_ideals_iff
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open InvariantsAndUniversality.MeasureExtensions
open scoped ENNReal NNReal BigOperators Topology
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1200000
variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
variable {p : S→X} (hp : Measurable p)
variable {P : Y→Measure S} [∀ j, IsFiniteMeasure (P j)]
variable {μ : Measure X} [IsFiniteMeasure μ]
variable (hP : ∀ i, (P i).map p=μ)
variable (hFull : GeneratedCompleteLiftFamily P p μ)

include hp hP hFull in
/-- Printed 11.5.2 with the physical equal-weight average, and the actual
essential rank of all original measurable partitions. -/
theorem printed_equal_weights_rounding (e₀ : TraceLiftIndex P p) :
    (∃ R : ℕ→Set X, Antitone R ∧
      (∀ n, ObservationRankLevel P p μ {C | MeasurableSet C} n (R n)) ∧
      ∀ n, 0<n → equalTraceRadius P p n=(∫⁻ x, equalSlotLossRank n (profileRank R x) ∂μ).toReal) ∧
    (equalTraceRadius P p 1=(⨅ y, liftRadiusAt P (P y))) ∧
    (IsCompact (range (fun y => physicalWeakRead (P y))) ↔
      Tendsto (fun n : ℕ => equalTraceRadius P p (n+1)) atTop (𝓝 0)) ∧
    ((∃ ξ : Measure S, IsFiniteMeasure ξ ∧ ∀ y, P y≤ξ) ↔
      BddAbove (range (fun n : ℕ => ((n+1:ℕ):ℝ)*equalTraceRadius P p (n+1)))) ∧
    (GeneratedSignedIdeal P (fun _ => True)=GeneratedSignedIdeal P (IdealAffineExtreme P) ↔
      ∃ b : ℝ, ∀ᶠ n : ℕ in atTop, ((n+1:ℕ):ℝ)*equalTraceRadius P p (n+1)=b) := by
  letI : Nonempty Y := ⟨e₀.1⟩
  obtain ⟨R,hRa,hR,N,hN,⟨M⟩⟩ := dominationModel_exists P hp μ hP hFull
  exact ⟨⟨R,hRa,hR,fun n hn => equalTraceRadius_integral_exact hp hP hFull e₀ hRa hN M hn⟩,
    M.equalTraceRadius_one_internal hp hP hFull e₀,
    M.equalTraceRadius_weakCompact_iff hp hP hFull e₀ hR rfl,
    M.equalTraceRadius_orderBounded_iff hp hP hFull e₀,
    M.equalTraceRadius_ideals_iff hp hP hFull e₀ hRa hR rfl rfl hN⟩

#print axioms printed_equal_weights_rounding
end
end InvariantsAndUniversality.MeasureGeometry
