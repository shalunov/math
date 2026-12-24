import PrintedClassHitTestIncidence843
import MarkedFinal
import Mathlib.Data.Nat.Bitwise
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Probability.ProductMeasure
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Topology.CompactOpen
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Topology.UniformSpace.Pi

open Set Filter Function Topology TopologicalSpace
open scoped Topology Uniformity

namespace InvariantsUniversality.MarkedFreeze.RowFiniteChoice
open JPCube (Cantor)
open FreshExtract (Baire residual_frozen_continuity_slice)
open FreshHull (dummy)

abbrev Rows := ℕ → Cantor

def flipRow (g : ℕ) (x : Cantor) : Cantor := fun i => x i != g.testBit i

def flipRows (g : Baire) (x : Rows) : Rows := fun n => flipRow (g n) (x n)

theorem flipRow_involutive (g : ℕ) (x : Cantor) : flipRow g (flipRow g x) = x := by
  funext i
  cases hx : x i <;> cases hg : g.testBit i <;> simp [flipRow,hx,hg]

theorem flipRows_continuous : Continuous (fun p : Rows × Baire => flipRows p.2 p.1) := by
  apply continuous_pi
  intro n
  apply continuous_pi
  intro i
  let localBit (a : Bool × ℕ) := a.1 != a.2.testBit i
  have hrow : Continuous (fun p : Rows × Baire => p.1 n) :=
    (continuous_apply n : Continuous (fun r : Rows => r n)).comp continuous_fst
  have hbit : Continuous (fun p : Rows × Baire => p.1 n i) :=
    (continuous_apply i : Continuous (fun r : Cantor => r i)).comp hrow
  have hmask : Continuous (fun p : Rows × Baire => p.2 n) :=
    (continuous_apply n : Continuous (fun r : Baire => r n)).comp continuous_snd
  have ha : Continuous (fun p : Rows × Baire => (p.1 n i,p.2 n)) := hbit.prodMk hmask
  exact (continuous_of_discreteTopology : Continuous localBit).comp ha

/-- This is the actual diagonal group-action change of variables, not just
a map with dense image. An individual row uses a finite natural-number mask. -/
def flipWarp : Rows × Baire ≃ₜ Rows × Baire where
  toEquiv :=
    ⟨fun p => (flipRows p.2 p.1,p.2),fun p => (flipRows p.2 p.1,p.2),
      fun p => Prod.ext (funext fun n => flipRow_involutive (p.2 n) (p.1 n)) rfl,
      fun p => Prod.ext (funext fun n => flipRow_involutive (p.2 n) (p.1 n)) rfl⟩
  continuous_toFun := flipRows_continuous.prodMk continuous_snd
  continuous_invFun := flipRows_continuous.prodMk continuous_snd

def rowRelation (x y : Rows) : Prop := ∀ n : ℕ, TauCeti.eZero (x n) (y n)

theorem flipRows_related (g : Baire) (x : Rows) : rowRelation x (flipRows g x) := by
  intro n
  apply TauCeti.eZero_iff.mpr
  refine eventually_atTop.mpr ⟨g n + 1,?_⟩
  intro i hi
  have hpow : i < 2 ^ i := Nat.lt_two_pow_self
  have hp : g n < 2 ^ i := (Nat.le_of_lt (lt_of_lt_of_le (Nat.lt_succ_self _) hi)).trans_lt hpow
  simp [flipRows,flipRow,Nat.testBit_eq_false_of_lt hp]

def rowMask (x y : Cantor) : ℕ → ℕ
  | 0 => 0
  | n + 1 => if x n = y n then rowMask x y n else rowMask x y n ^^^ 2^n

theorem rowMask_bit (x y : Cantor) (m i : ℕ) :
    (rowMask x y m).testBit i = if i < m then x i != y i else false := by
  induction m with
  | zero => simp [rowMask]
  | succ n ih =>
    by_cases h : i = n
    · subst i
      cases hx : x n <;> cases hy : y n <;>
        simp [rowMask,hx,hy,ih,Nat.testBit_xor]
    · have hlt : i < n + 1 ↔ i < n := by omega
      by_cases he : x n = y n
      · rw [rowMask,ite_eq_left he,ih]
        simp only [hlt]
      · rw [rowMask,ite_eq_right he,Nat.testBit_xor,Nat.testBit_two_pow_of_ne (Ne.symm h),ih]
        simp [hlt]

theorem rowMask_hits (x y : Cantor) {m i : ℕ} (h : i < m) :
    flipRow (rowMask x y m) x i = y i := by
  rw [flipRow,rowMask_bit,ite_eq_left h]
  cases x i <;> cases y i <;> rfl

theorem rowFlip_hits_open (x y : Cantor) {O : Set Cantor} (hO : IsOpen O) (hy : y ∈ O) :
    ∃ k : ℕ, flipRow k x ∈ O := by
  obtain ⟨I,V,hV,hVO⟩ := isOpen_pi_iff.mp hO y hy
  obtain ⟨N,hN⟩ := I.bddAbove
  refine ⟨rowMask x y (N+1),hVO ?_⟩
  intro i hi
  rw [rowMask_hits x y (Nat.lt_succ_of_le (hN hi))]
  exact (hV i hi).2

def rowSlice (n : ℕ) (y : Rows) : Set Rows := {x | ∀ j : Fin n, x j.val = y j.val}

theorem flipWarp_stays_in_slice (x : Rows) (z t : Baire) (n : ℕ)
    (h : ∀ i : Fin n, t i.val = z i.val) :
    (flipWarp (x,t)).1 ∈ rowSlice n (flipWarp (x,z)).1 := by
  intro j
  change flipRow (t j.val) (x j.val) = flipRow (z j.val) (x j.val)
  rw [h j]

theorem flipWarp_dense_in_slice (x : Rows) (z : Baire) (n : ℕ) (U : Set Rows)
    (hU : IsOpen U) (hne : (U ∩ rowSlice n (flipWarp (x,z)).1).Nonempty) :
    ∃ t : Baire, (∀ i : Fin n, t i.val = z i.val) ∧ (flipWarp (x,t)).1 ∈ U := by
  classical
  obtain ⟨y,hyU,hyS⟩ := hne
  obtain ⟨I,W,hW,hWU⟩ := isOpen_pi_iff.mp hU y hyU
  have hHit (i : ℕ) (hi : i ∈ I) : ∃ k, flipRow k (x i) ∈ W i :=
    rowFlip_hits_open (x i) (y i) (hW i hi).1 (hW i hi).2
  let t (i : ℕ) : ℕ := if h : i < n then z i else if hi : i ∈ I then (hHit i hi).choose else 0
  refine ⟨t,fun i => dite_eq_left i.isLt,hWU ?_⟩
  intro i hi
  change flipRow (t i) (x i) ∈ W i
  by_cases h : i < n
  · have hEq := hyS ⟨i,h⟩
    change y i = flipRow (z i) (x i) at hEq
    rw [show t i = z i from dite_eq_left h,←hEq]
    exact (hW i hi).2
  · rw [show t i = (hHit i hi).choose from by simp [t,h,show i ∈ I from hi]]
    exact (hHit i hi).choose_spec

theorem finite_rows_capture_category {f : Rows → ℕ → Cantor} (hf : Measurable f)
    (hInv : ∀ x y : Rows, rowRelation x y → range (f x) = range (f y)) :
    ∃ C : Set Rows, IsGδ C ∧ ∀ᶠ y in residual Rows, f y 0 ≠ dummy →
      ∃ n,
      (∀ U : Set Rows, IsOpen U → (U ∩ rowSlice n y).Nonempty →
        (U ∩ (C ∩ rowSlice n y)).Nonempty) ∧
        ∀ q ∈ C ∩ rowSlice n y, f q 0 = f y 0 := by
  have hm : Measurable (fun x : Rows => f x 0) := (measurable_pi_apply 0).comp hf
  apply residual_frozen_continuity_slice flipWarp (fun x : Rows => f x 0) hm _ rowSlice
    flipWarp_stays_in_slice (Eventually.of_forall flipWarp_dense_in_slice)
  intro x
  refine (countable_range (f x)).mono ?_
  rintro y ⟨g,rfl⟩
  change f (flipRows g x) 0 ∈ range (f x)
  rw [hInv x _ (flipRows_related g x)]
  exact mem_range_self 0

end InvariantsUniversality.MarkedFreeze.RowFiniteChoice

#print axioms InvariantsUniversality.MarkedFreeze.RowFiniteChoice.flipRows_related
#print axioms InvariantsUniversality.MarkedFreeze.RowFiniteChoice.flipWarp_dense_in_slice
#print axioms InvariantsUniversality.MarkedFreeze.RowFiniteChoice.finite_rows_capture_category


open Set Filter Function Topology TopologicalSpace MeasureTheory
open scoped Topology ENNReal

namespace InvariantsUniversality.MarkedFreeze.RowFiniteChoice
open JPCube (Cantor fairHaar)
open FreshExtract (residual_preserved)
open FreshHull (dummy)
open Chapter8.ClassHitTests
noncomputable section

def flipRowHomeo (g : ℕ) : Cantor ≃ₜ Cantor where
  toEquiv := ⟨flipRow g,flipRow g,flipRow_involutive g,flipRow_involutive g⟩
  continuous_toFun := by
    apply continuous_pi
    intro i
    let op (b : Bool) := b != g.testBit i
    exact (continuous_of_discreteTopology : Continuous op).comp (continuous_apply i)
  continuous_invFun := by
    apply continuous_pi
    intro i
    let op (b : Bool) := b != g.testBit i
    exact (continuous_of_discreteTopology : Continuous op).comp (continuous_apply i)

theorem flipRow_zero (x : Cantor) : flipRow 0 x = x := by
  funext i
  simp [flipRow]

theorem flipRow_xor (a b : ℕ) (x : Cantor) :
    flipRow a (flipRow b x) = flipRow (a ^^^ b) x := by
  funext i
  rw [flipRow,flipRow,flipRow,Nat.testBit_xor]
  cases x i <;> cases a.testBit i <;> cases b.testBit i <;> rfl

theorem rowMask_of_eZero {x y : Cantor} (h : TauCeti.eZero x y) :
    ∃ g : ℕ, flipRow g x = y := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp (TauCeti.eZero_iff.mp h)
  refine ⟨rowMask x y n,?_⟩
  funext i
  by_cases hni : i < n
  · exact rowMask_hits x y hni
  · rw [flipRow,rowMask_bit,ite_eq_right hni]
    simpa using hn i (Nat.le_of_not_gt hni)

theorem exists_eZero_invariant_comeager_null :
    ∃ H : Set Cantor, MeasurableSet H ∧ H ∈ residual Cantor ∧ fairHaar H = 0 ∧
      (∀ x y : Cantor, TauCeti.eZero x y → (x ∈ H ↔ y ∈ H)) := by
  let b (n : ℕ) : ℝ≥0∞ := ((n+1 : ℕ) : ℝ≥0∞)⁻¹
  have hPos (n : ℕ) : 0 < b n := ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
  choose U hUo hUd hUb using fun n => dense_open_budget (b n) (hPos n)
  let G : Set Cantor := ⋂ n, U n
  have hGB : MeasurableSet G := MeasurableSet.iInter fun n => (hUo n).measurableSet
  have hGr : G ∈ residual Cantor := by
    filter_upwards [eventually_countable_forall.mpr (fun n => residual_of_dense_open (hUo n) (hUd n))] with x hx
    exact mem_iInter.mpr hx
  have hGzero : fairHaar G = 0 := by
    by_contra hn
    obtain ⟨n,hn⟩ := ENNReal.exists_inv_nat_lt hn
    have hle : b n ≤ (n : ℝ≥0∞)⁻¹ :=
      ENNReal.inv_le_inv.mpr (by exact_mod_cast Nat.le_succ n)
    exact (not_lt_of_ge ((measure_mono (iInter_subset U n)).trans ((hUb n).trans hle))) hn
  let H : Set Cantor := ⋂ g : ℕ, flipRow g ⁻¹' G
  refine ⟨H,MeasurableSet.iInter (fun g => hGB.preimage (flipRowHomeo g).continuous.measurable),?_,?_,?_⟩
  · filter_upwards [eventually_countable_forall.mpr
      (fun g : ℕ => residual_preserved (flipRowHomeo g) hGr)] with x hx
    exact mem_iInter.mpr hx
  · refine le_antisymm ?_ bot_le
    have hsub : H ⊆ G := by
      intro x hx
      have hh := mem_iInter.mp hx 0
      change flipRow 0 x ∈ G at hh
      rwa [flipRow_zero] at hh
    exact (measure_mono hsub).trans_eq hGzero
  · intro x y hxy
    obtain ⟨g,hg⟩ := rowMask_of_eZero hxy
    have hg' : flipRow g y = x := by rw [←hg,flipRow_involutive]
    constructor <;> intro h
    · apply mem_iInter.mpr
      intro t
      change flipRow t y ∈ G
      rw [←hg,flipRow_xor]
      exact mem_iInter.mp h (t ^^^ g)
    · apply mem_iInter.mpr
      intro t
      change flipRow t x ∈ G
      rw [←hg',flipRow_xor]
      exact mem_iInter.mp h (t ^^^ g)

def rowHit (H : Set Cantor) : Set (Rows × Cantor) :=
  {p | ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ rawXor (p.1 n) p.2 ∈ H}

theorem rowHit_borel {H : Set Cantor} (hH : MeasurableSet H) : MeasurableSet (rowHit H) := by
  have he : rowHit H = ⋂ N : ℕ, ⋃ n : ℕ,
      {p : Rows × Cantor | N ≤ n ∧ rawXor (p.1 n) p.2 ∈ H} := by ext p; simp [rowHit]
  rw [he]
  refine MeasurableSet.iInter (fun N => MeasurableSet.iUnion fun n => ?_)
  by_cases h : N ≤ n
  · have heq : {p : Rows × Cantor | N ≤ n ∧ rawXor (p.1 n) p.2 ∈ H} =
          (fun p : Rows × Cantor => rawXor (p.1 n) p.2) ⁻¹' H := by ext p; simp [h]
    rw [heq]
    have hr : Continuous (fun p : Rows × Cantor => p.1 n) :=
      (continuous_apply n : Continuous (fun r : Rows => r n)).comp continuous_fst
    have hm : Measurable (fun p : Rows × Cantor => rawXor (p.1 n) p.2) :=
      (rawXor_cont.comp (hr.prodMk continuous_snd)).measurable
    exact hH.preimage hm
  · have heq : {p : Rows × Cantor | N ≤ n ∧ rawXor (p.1 n) p.2 ∈ H} = ∅ := by
      ext p; simp [h]
    rw [heq]
    exact MeasurableSet.empty

theorem rowHit_invariant {H : Set Cantor}
    (hH : ∀ x y : Cantor, TauCeti.eZero x y → (x ∈ H ↔ y ∈ H))
    {x x' : Rows} (hx : rowRelation x x') (y : Cantor) :
    (x,y) ∈ rowHit H ↔ (x',y) ∈ rowHit H := by
  have hs (n : ℕ) : rawXor (x n) y ∈ H ↔ rawXor (x' n) y ∈ H := by
    apply hH
    apply TauCeti.eZero_iff.mpr
    filter_upwards [TauCeti.eZero_iff.mp (hx n)] with i hi
    simp [rawXor,hi]
  constructor <;> intro h N <;> obtain ⟨i,hi,hb⟩ := h N
  · exact ⟨i,hi,(hs i).mp hb⟩
  · exact ⟨i,hi,(hs i).mpr hb⟩

theorem rowMiss_conull_sections {H : Set Cantor} (hH : MeasurableSet H) (hz : fairHaar H = 0)
    (x : Rows) : ∀ᵐ y ∂fairHaar, (x,y) ∉ rowHit H := by
  have he (n : ℕ) : ∀ᵐ y ∂fairHaar, rawXor (x n) y ∉ H := by
    apply ae_iff.mpr
    rw [show {a | ¬ rawXor (x n) a ∉ H} = rawXor (x n) ⁻¹' H from by ext a; simp]
    exact (fairHaar_preimage_xor (x n) hH).trans hz
  filter_upwards [ae_all_iff.mpr he] with y hy hm
  obtain ⟨n,_,hn⟩ := hm 0
  exact hy n hn

abbrev RowHead (n : ℕ) := {j : ℕ // j < n} → Cantor
abbrev RowTail (n : ℕ) := {j : ℕ // ¬ j < n} → Cantor

def rowSplit (n : ℕ) : Rows ≃ₜ RowHead n × RowTail n :=
  Homeomorph.piEquivPiSubtypeProd (fun j : ℕ => j < n) (fun _ => Cantor)

theorem rowSplit_inverse_head (n : ℕ) (a : RowHead n) (b : RowTail n) (j : ℕ) (h : j < n) :
    (rowSplit n).symm (a,b) j = a ⟨j,h⟩ := by
  simp [rowSplit,Homeomorph.piEquivPiSubtypeProd,Equiv.piEquivPiSubtypeProd,h]

theorem rowSplit_inverse_tail (n : ℕ) (a : RowHead n) (b : RowTail n) (j : ℕ) (h : ¬ j < n) :
    (rowSplit n).symm (a,b) j = b ⟨j,h⟩ := by
  simp [rowSplit,Homeomorph.piEquivPiSubtypeProd,Equiv.piEquivPiSubtypeProd,h]

theorem rowHit_residual_tail {H : Set Cantor} (hH : H ∈ residual Cantor)
    (n : ℕ) (a : RowHead n) (c : Cantor) :
    ∀ᶠ b in residual (RowTail n), ((rowSplit n).symm (a,b),c) ∈ rowHit H := by
  have hEvery (j : {j : ℕ // ¬ j < n}) :
      ∀ᶠ b in residual (RowTail n), rawXor c (b j) ∈ H := by
    obtain ⟨e,he⟩ := rawXor_homeomorph c
    have hr : rawXor c ⁻¹' H ∈ residual Cantor := by
      rw [← he]
      exact residual_preserved e hH
    exact (tendsto_residual_of_isOpenMap
      (continuous_apply j : Continuous (Function.eval j : RowTail n → Cantor))
      (isOpenMap_eval (X := fun _ : {j : ℕ // ¬ j < n} => Cantor) j)) hr
  filter_upwards [eventually_countable_forall.mpr hEvery] with b hb N
  let k := max n N
  have hk : ¬ k < n := Nat.not_lt_of_le (le_max_left _ _)
  refine ⟨k,le_max_right _ _,?_⟩
  change rawXor ((rowSplit n).symm (a,b) k) c ∈ H
  rw [rowSplit_inverse_tail n a b k hk,rawXor_comm]
  exact hb ⟨k,hk⟩

theorem rowHit_residual_fixed_label {H : Set Cantor} (hH : H ∈ residual Cantor) (c : Cantor) :
    ∀ᶠ x in residual Rows, (x,c) ∈ rowHit H := by
  have hEvery (j : ℕ) : ∀ᶠ x in residual Rows, rawXor c (x j) ∈ H := by
    obtain ⟨e,he⟩ := rawXor_homeomorph c
    have hr : rawXor c ⁻¹' H ∈ residual Cantor := by
      rw [← he]
      exact residual_preserved e hH
    exact (tendsto_residual_of_isOpenMap
      (continuous_apply j : Continuous (Function.eval j : Rows → Cantor))
      (isOpenMap_eval (X := fun _ : ℕ => Cantor) j)) hr
  filter_upwards [eventually_countable_forall.mpr hEvery] with x hx N
  refine ⟨N,le_rfl,?_⟩
  rw [rawXor_comm]
  exact hx N

theorem rowContinuity_has_residual_tail {C : Set Rows} (hC : C ∈ residual Rows) (n : ℕ) :
    ∀ᶠ x in residual Rows,
      ∀ᶠ b in residual (RowTail n), (rowSplit n).symm ((rowSplit n x).1,b) ∈ C := by
  have hh := TauCeti.eventually_eventually_left_of_mem_residual
    (residual_preserved (rowSplit n).symm hC)
  exact (tendsto_residual_of_isOpenMap (rowSplit n).continuous (rowSplit n).isOpenMap)
    (FreshExtract.residual_prod_left hh)

theorem rowMiss_no_invariant_borel_choice {H : Set Cantor} (hH : H ∈ residual Cantor)
    {f : Rows → ℕ → Cantor} (hf : Measurable f)
    (hInv : ∀ x y : Rows, rowRelation x y → range (f x) = range (f y))
    (hSel : ∀ x i,(x,f x i) ∉ rowHit H) : False := by
  obtain ⟨C,hCG,hC⟩ := finite_rows_capture_category hf hInv
  have hdum : ∀ᶠ x in residual Rows, f x 0 ≠ dummy := by
    filter_upwards [rowHit_residual_fixed_label hH dummy] with x hx he
    exact hSel x 0 (he.symm ▸ hx)
  have hg : ∀ᶠ x in residual Rows, ∃ n, (∀ U : Set Rows, IsOpen U →
        (U ∩ rowSlice n x).Nonempty → (U ∩ (C ∩ rowSlice n x)).Nonempty) ∧
        ∀ q ∈ C ∩ rowSlice n x, f q 0 = f x 0 := by
    filter_upwards [hC,hdum] with x hx hx'
    exact hx hx'
  have hd : Dense C := by
    refine dense_iff_inter_open.mpr ?_
    intro U hU hne
    obtain ⟨x,hx,hxU⟩ := (dense_of_mem_residual hg).exists_mem_open hU hne
    obtain ⟨n,hN,_⟩ := hx
    obtain ⟨q,hq⟩ := hN U hU ⟨x,hxU,fun _ => rfl⟩
    exact ⟨q,hq.1,hq.2.1⟩
  have ht := eventually_countable_forall.mpr fun n => rowContinuity_has_residual_tail
    (residual_of_dense_Gδ hCG hd) n
  obtain ⟨x,⟨hx,hxt⟩⟩ := (dense_of_mem_residual (hg.and ht)).nonempty
  obtain ⟨n,_,hn⟩ := hx
  let a := (rowSplit n x).1
  obtain ⟨b,hbC,hbH⟩ := (dense_of_mem_residual ((hxt n).and
      (rowHit_residual_tail hH n a (f x 0)))).nonempty
  let q := (rowSplit n).symm (a,b)
  have hqs : q ∈ rowSlice n x := by
    intro j
    change (rowSplit n).symm (a,b) j.val = x j.val
    rw [rowSplit_inverse_head n a b j.val j.isLt]
    rfl
  have hbH' : (q,f x 0) ∈ rowHit H := hbH
  rw [← hn q ⟨hbC,hqs⟩] at hbH'
  exact hSel q 0 hbH'

end
end InvariantsUniversality.MarkedFreeze.RowFiniteChoice

#print axioms InvariantsUniversality.MarkedFreeze.RowFiniteChoice.exists_eZero_invariant_comeager_null
#print axioms InvariantsUniversality.MarkedFreeze.RowFiniteChoice.rowHit_invariant
#print axioms InvariantsUniversality.MarkedFreeze.RowFiniteChoice.rowMiss_conull_sections
#print axioms InvariantsUniversality.MarkedFreeze.RowFiniteChoice.rowMiss_no_invariant_borel_choice

namespace InvariantsUniversality.MarkedFreeze.RowFiniteChoice
open Set Filter Function Topology TopologicalSpace MeasureTheory
open scoped Topology
open JPCube (Cantor fairHaar)
open Chapter8.ClassHitTests (rawXor rawXor_homeomorph)
open FreshExtract (residual_preserved)

theorem rowRelation_eq_EThree (x y : Rows) : rowRelation x y ↔ CubeTrace.E3 x y := by
  constructor
  · intro h n
    exact TauCeti.eZero_iff_finite.mp (h n)
  · intro h n
    exact TauCeti.eZero_iff_finite.mpr (h n)

theorem rowHit_residual_sections {H : Set Cantor} (hH : H ∈ residual Cantor) (x : Rows) :
    ∀ᶠ y in residual Cantor, (x,y) ∈ rowHit H := by
  have hs (n : ℕ) : ∀ᶠ y in residual Cantor, rawXor (x n) y ∈ H := by
    obtain ⟨e,he⟩ := rawXor_homeomorph (x n)
    have hh := residual_preserved e hH
    change (e : Cantor→Cantor) ⁻¹' H ∈ residual Cantor at hh
    rwa [he] at hh
  filter_upwards [eventually_countable_forall.mpr hs] with y hy N
  exact ⟨N,le_rfl,hy N⟩

/-- The exact conull obstruction in the printed two-field theorem;
the same Borel invariant field's complement has comeager sections.
This declaration does not assert the separate no-choice result for
that complement. -/
theorem printed_row_conull_no_invariant_countable_choice :
    ∃ P : Set (Rows×Cantor), MeasurableSet P ∧
      (∀ x x' : Rows, CubeTrace.E3 x x' → Prod.mk x ⁻¹' P = Prod.mk x' ⁻¹' P) ∧
      (∀ x, ∀ᵐ y ∂fairHaar, (x,y) ∈ P) ∧
      (∀ x, ∀ᶠ y in residual Cantor, (x,y) ∈ Pᶜ) ∧
      ¬ ∃ f : Rows → ℕ → Cantor, Measurable f ∧
        (∀ x n,(x,f x n) ∈ P) ∧
        (∀ x x' : Rows, CubeTrace.E3 x x' → range (f x)=range (f x')) := by
  obtain ⟨H,hB,hR,h0,hInv⟩ := exists_eZero_invariant_comeager_null
  refine ⟨(rowHit H)ᶜ,(rowHit_borel hB).compl,?_,rowMiss_conull_sections hB h0,?_,?_⟩
  · intro x x' h
    ext y
    exact not_congr (rowHit_invariant hInv ((rowRelation_eq_EThree _ _).mpr h) y)
  · intro x
    simpa only [compl_compl] using rowHit_residual_sections hR x
  · rintro ⟨f,hf,hS,hI⟩
    exact rowMiss_no_invariant_borel_choice hR hf
      (fun x y h=>hI x y ((rowRelation_eq_EThree _ _).mp h)) hS

end InvariantsUniversality.MarkedFreeze.RowFiniteChoice

#print axioms InvariantsUniversality.MarkedFreeze.RowFiniteChoice.printed_row_conull_no_invariant_countable_choice

namespace InvariantsUniversality.MarkedFreeze.RowFiniteChoice
open Set Filter Function Topology TopologicalSpace MeasureTheory
open scoped Topology
open FreshExtract (Baire residual_preserved)
open FreshHull (exists_captured_cell isCaptured)
open CubeTrace (actualCylinder isOpen_actualCylinder)
open JPCube (Cantor)

noncomputable section

def maskShift (a g : Baire) : Baire := fun n => g n ^^^ a n

theorem maskShift_involutive (a g : Baire) : maskShift a (maskShift a g) = g := by
  funext n
  simp [maskShift]

def maskShiftHomeo (a : Baire) : Baire ≃ₜ Baire where
  toEquiv := ⟨maskShift a,maskShift a,maskShift_involutive a,maskShift_involutive a⟩
  continuous_toFun := by
    refine continuous_pi fun n => ?_
    let F (m : ℕ) : ℕ := m ^^^ a n
    exact (continuous_of_discreteTopology : Continuous F).comp (continuous_apply n)
  continuous_invFun := by
    refine continuous_pi fun n => ?_
    let F (m : ℕ) : ℕ := m ^^^ a n
    exact (continuous_of_discreteTopology : Continuous F).comp (continuous_apply n)

theorem flipRows_shift (a g : Baire) (x : Rows) :
    flipRows (maskShift a g) x = flipRows g (flipRows a x) := by
  funext n
  exact (flipRow_xor (g n) (a n) (x n)).symm

theorem rowRelation_iff_flipRows (x y : Rows) :
    rowRelation x y ↔ ∃ g : Baire, flipRows g x = y := by
  constructor
  · intro h
    choose g hg using fun n => rowMask_of_eZero (h n)
    exact ⟨g,funext hg⟩
  · rintro ⟨g,rfl⟩
    exact flipRows_related g x


end
end InvariantsUniversality.MarkedFreeze.RowFiniteChoice


open Set Filter Function Topology TopologicalSpace MeasureTheory
open scoped Topology ENNReal BigOperators

namespace InvariantsUniversality.MarkedFreeze.RowFiniteChoice
open JPCube (Cantor fairHaar)
open Chapter8.ClassHitTests

noncomputable section

/-- The actual independent product law of fair Haar rows. -/
def fairRows : Measure Rows := Measure.infinitePi fun _ : ℕ => fairHaar
def fairHead (n : ℕ) : Measure (RowHead n) := Measure.infinitePi fun _ => fairHaar
def fairTail (n : ℕ) : Measure (RowTail n) := Measure.infinitePi fun _ => fairHaar

instance : IsProbabilityMeasure fairRows := by unfold fairRows; infer_instance
instance (n : ℕ) : IsProbabilityMeasure (fairHead n) := by unfold fairHead; infer_instance
instance (n : ℕ) : IsProbabilityMeasure (fairTail n) := by unfold fairTail; infer_instance

theorem fairMerge (n : ℕ) :
    MeasurePreserving (rowSplit n).symm ((fairHead n).prod (fairTail n)) fairRows := by
  refine ⟨(rowSplit n).symm.continuous.measurable,?_⟩
  unfold fairRows
  refine Measure.eq_infinitePi (fun _ => fairHaar) ?_
  intro I V hV
  let p (j : ℕ) := j < n
  let A : Set (RowHead n) := ((I.subtype p : Finset {j : ℕ // j < n}) : Set _).pi
    (fun j=>V j.val)
  let B : Set (RowTail n) := ((I.subtype (fun j=>¬ p j) : Finset {j : ℕ // ¬ j < n}) : Set _).pi
    (fun j=>V j.val)
  have he : (rowSplit n).symm ⁻¹' (I : Set ℕ).pi V = A×ˢ B := by
    ext ⟨a,b⟩
    constructor
    · intro h
      refine ⟨?_ ,?_⟩
      · intro j hj
        have hj' : j.val∈I := Finset.mem_subtype.mp hj
        have hh := h j.val hj'
        rwa [rowSplit_inverse_head n a b j.val j.property] at hh
      · intro j hj
        have hj' : j.val∈I := Finset.mem_subtype.mp hj
        have hh := h j.val hj'
        rwa [rowSplit_inverse_tail n a b j.val j.property] at hh
    · rintro ⟨ha,hb⟩ j hj
      by_cases ht : j<n
      · rw [rowSplit_inverse_head n a b j ht]
        exact ha ⟨j,ht⟩ (Finset.mem_subtype.mpr hj)
      · rw [rowSplit_inverse_tail n a b j ht]
        exact hb ⟨j,ht⟩ (Finset.mem_subtype.mpr hj)
  rw [Measure.map_apply (rowSplit n).symm.continuous.measurable
    (MeasurableSet.pi I.countable_toSet (fun i _=>hV i)),he,Measure.prod_prod]
  have eA : fairHead n A = ∏ j ∈ I.subtype p, fairHaar (V j.val) :=
    Measure.infinitePi_pi _ (fun j _=>hV j.val)
  have eB : fairTail n B = ∏ j ∈ I.subtype (fun i=>¬ p i), fairHaar (V j.val) :=
    Measure.infinitePi_pi _ (fun j _=>hV j.val)
  rw [eA,eB]
  have eP : (∏ j ∈ I.subtype p, fairHaar (V j.val)) =
      ∏ j ∈ I with p j, fairHaar (V j) :=
    Finset.prod_subtype_eq_prod_filter (s:=I) (p:=p) (fun j=>fairHaar (V j))
  have eQ : (∏ j ∈ I.subtype (fun i=>¬p i), fairHaar (V j.val)) =
      ∏ j ∈ I with ¬p j, fairHaar (V j) :=
    Finset.prod_subtype_eq_prod_filter (s:=I) (p:=fun i=>¬p i) (fun j=>fairHaar (V j))
  rw [eP,eQ]
  exact Finset.prod_filter_mul_prod_filter_not I p (fun j=>fairHaar (V j))

theorem fairSplit (n : ℕ) : MeasurePreserving (rowSplit n) fairRows ((fairHead n).prod (fairTail n)) := by
  refine ⟨(rowSplit n).continuous.measurable,?_⟩
  rw [← (fairMerge n).map_eq,Measure.map_map (rowSplit n).continuous.measurable
    (rowSplit n).symm.continuous.measurable]
  have he : (rowSplit n : Rows→_) ∘ (rowSplit n).symm = id :=
    funext (rowSplit n).apply_symm_apply
  rw [he,Measure.map_id]

def xorRows (q x : Rows) : Rows := fun n=>rawXor (q n) (x n)

theorem xorRows_joint_cont : Continuous (fun p : Rows×Rows => xorRows p.1 p.2) := by
  apply continuous_pi
  intro i
  have h1 : Continuous (fun p : Rows×Rows => p.1 i) :=
    (continuous_apply i : Continuous (Function.eval i : Rows→Cantor)).comp continuous_fst
  have h2 : Continuous (fun p : Rows×Rows => p.2 i) :=
    (continuous_apply i : Continuous (Function.eval i : Rows→Cantor)).comp continuous_snd
  exact rawXor_cont.comp (h1.prodMk h2)

theorem fairRows_xor (q : Rows) : MeasurePreserving (xorRows q) fairRows fairRows := by
  refine ⟨(xorRows_joint_cont.comp (continuous_const.prodMk continuous_id)).measurable,?_⟩
  unfold fairRows
  rw [show xorRows q = fun x n=>rawXor (q n) (x n) from rfl,
    Measure.infinitePi_map_pi _ (fun i=>(rawXor_translate_cont (q i)).measurable)]
  congr 1
  funext i
  exact InvariantsUniversality.JPCube.fairHaar_translate (q i)

theorem flipRow_as_rawXor (g : ℕ) (x : Cantor) :
    flipRow g x = rawXor (fun i=>g.testBit i) x := by
  funext i
  simp only [flipRow,rawXor]
  by_cases h : g.testBit i = true
  · rw [ite_eq_left h]
    cases x i <;> simp [h]
  · rw [ite_eq_right h]
    have h' : g.testBit i = false := Bool.eq_false_of_not_eq_true h
    cases x i <;> simp [h']

theorem fairRows_flip (q : Baire) : MeasurePreserving (flipRows q) fairRows fairRows := by
  rw [show flipRows q = xorRows (fun n i=>(q n).testBit i) from
    funext fun x=>funext fun n=>flipRow_as_rawXor (q n) (x n)]
  exact fairRows_xor _

end
end InvariantsUniversality.MarkedFreeze.RowFiniteChoice

#print axioms InvariantsUniversality.MarkedFreeze.RowFiniteChoice.fairSplit
#print axioms InvariantsUniversality.MarkedFreeze.RowFiniteChoice.fairRows_flip

/-
Copyright (c) 2024 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov
-/


/-!
# Continuity of the preimage of a set under a measure-preserving continuous function

In this file we prove that the preimage of a null measurable set `s : Set Y`
under a measure-preserving continuous function `f : C(X, Y)` is continuous in `f`
in the sense that `μ ((f a ⁻¹' s) ∆ (g ⁻¹' s))` tends to zero as `f a` tends to `g`.

As a corollary, we show that
for a continuous family of continuous maps `f z : C(X, Y)`,
a null measurable set `s`, and a null measurable set `t` of finite measure,
the set of parameters `z` such that `f z ⁻¹' t` is a.e. equal to `s` is a closed set.
-/


open Filter Set
open scoped ENNReal symmDiff Topology

namespace MeasureTheory

variable {α X Y Z : Type*}
  [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [R1Space X]
  [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [R1Space Y]
  [TopologicalSpace Z]
  {μ : Measure X} {ν : Measure Y} [μ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure ν]

/-- Let `X` and `Y` be R₁ topological spaces
with Borel σ-algebras and measures `μ` and `ν`, respectively.
Suppose that `μ` is inner regular for finite measure sets with respect to compact sets
and `ν` is a locally finite measure.
Let `f : α → C(X, Y)` be a family of continuous maps
that converges to a continuous map `g : C(X, Y)` in the compact-open topology along a filter `l`.
Suppose that `g` is a measure-preserving map
and `f a` is a measure-preserving map eventually along `l`.
Then for any finite measure measurable set `s`,
the preimages `f a ⁻¹' s` tend to the preimage `g ⁻¹' s` in measure.
More precisely, the measure of the symmetric difference of these two sets tends to zero. -/
theorem tendsto_measure_symmDiff_preimage_nhds_zero
    {l : Filter α} {f : α → C(X, Y)} {g : C(X, Y)} {s : Set Y} (hfg : Tendsto f l (𝓝 g))
    (hf : ∀ᶠ a in l, MeasurePreserving (f a) μ ν) (hg : MeasurePreserving g μ ν)
    (hs : NullMeasurableSet s ν) (hνs : ν s ≠ ∞) :
    Tendsto (fun a ↦ μ ((f a ⁻¹' s) ∆ (g ⁻¹' s))) l (𝓝 0) := by
  have : ν.InnerRegularCompactLTTop := by
    rw [← hg.map_eq]
    exact .map_of_continuous (map_continuous _)
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  -- Without loss of generality, `s` is an open set.
  wlog hso : IsOpen s generalizing s ε
  · have H : 0 < ε / 3 := ENNReal.div_pos hε.ne' ENNReal.coe_ne_top
    -- Indeed, we can choose an open set `U` such that `ν (U ∆ s) < ε / 3`,
    -- apply the lemma to `U`, then use the triangle inequality for `μ (_ ∆ _)`.
    rcases hs.exists_isOpen_symmDiff_lt hνs H.ne' with ⟨U, hUo, hU, hUs⟩
    have hmU : NullMeasurableSet U ν := hUo.measurableSet.nullMeasurableSet
    replace hUs := hUs.le
    filter_upwards [hf, this hmU hU.ne _ H hUo] with a hfa ha
    calc
      μ ((f a ⁻¹' s) ∆ (g ⁻¹' s))
        ≤ μ ((f a ⁻¹' s) ∆ (f a ⁻¹' U)) + μ ((f a ⁻¹' U) ∆ (g ⁻¹' U))
          + μ ((g ⁻¹' U) ∆ (g ⁻¹' s)) := by
        refine (measure_symmDiff_le _ (g ⁻¹' U) _).trans ?_
        gcongr
        apply measure_symmDiff_le
      _ ≤ ε / 3 + ε / 3 + ε / 3 := by
        gcongr
        · rwa [← preimage_symmDiff, hfa.measure_preimage (hs.symmDiff hmU), symmDiff_comm]
        · rwa [← preimage_symmDiff, hg.measure_preimage (hmU.symmDiff hs)]
      _ = ε := by simp
  -- Take a compact closed subset `K ⊆ g ⁻¹' s` of almost full measure,
  -- `μ (g ⁻¹' s \ K) < ε / 2`.
  have hνs' : μ (g ⁻¹' s) ≠ ∞ := by rwa [hg.measure_preimage hs]
  obtain ⟨K, hKg, hKco, hKcl, hKμ⟩ :
      ∃ K, MapsTo g K s ∧ IsCompact K ∧ IsClosed K ∧ μ (g ⁻¹' s \ K) < ε / 2 :=
    (hg.measurable hso.measurableSet).exists_isCompact_isClosed_sdiff_lt hνs' <| by simp [hε.ne']
  have hKm : NullMeasurableSet K μ := hKcl.nullMeasurableSet
  -- Take `a` such that `f a` is measure preserving and maps `K` to `s`.
  -- This is possible, because `K` is a compact set and `s` is an open set.
  filter_upwards [hf, ContinuousMap.tendsto_nhds_compactOpen.mp hfg K hKco s hso hKg] with a hfa ha
  -- Then each of the sets `g ⁻¹' s ∆ K = g ⁻¹' s \ K` and `f a ⁻¹' s ∆ K = f a ⁻¹' s \ K`
  -- have measure at most `ε / 2`, thus `f a ⁻¹' s ∆ g ⁻¹' s` has measure at most `ε`.
  rw [← ENNReal.add_halves ε]
  refine (measure_symmDiff_le _ K _).trans ?_
  rw [symmDiff_of_ge ha.subset_preimage, symmDiff_of_le hKg.subset_preimage]
  gcongr
  have hK' : μ K ≠ ∞ := ne_top_of_le_ne_top hνs' <| measure_mono hKg.subset_preimage
  rw [measure_sdiff_le_iff_le_add hKm ha.subset_preimage hK', hfa.measure_preimage hs,
    ← hg.measure_preimage hs, ← measure_sdiff_le_iff_le_add hKm hKg.subset_preimage hK']
  exact hKμ.le

/-- Let `f : Z → C(X, Y)` be a continuous (in the compact open topology) family
of continuous measure-preserving maps.
Let `t : Set Y` be a null measurable set of finite measure.
Then for any `s`, the set of parameters `z`
such that the preimage of `t` under `f_z` is a.e. equal to `s`
is a closed set.

In particular, if `X = Y` and `s = t`,
then we see that the a.e. stabilizer of a set is a closed set. -/
theorem isClosed_setOfPred_preimage_ae_eq {f : Z → C(X, Y)} (hf : Continuous f)
    (hfm : ∀ z, MeasurePreserving (f z) μ ν) (s : Set X)
    {t : Set Y} (htm : NullMeasurableSet t ν) (ht : ν t ≠ ∞) :
    IsClosed {z | f z ⁻¹' t =ᵐ[μ] s} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro z hz
  replace hz : ∀ᶠ ε : ℝ≥0∞ in 𝓝 0, ε < μ ((f z ⁻¹' t) ∆ s) := by
    apply gt_mem_nhds
    rwa [pos_iff_ne_zero, ne_eq, measure_symmDiff_eq_zero_iff]
  filter_upwards [(tendsto_measure_symmDiff_preimage_nhds_zero (hf.tendsto z)
    (.of_forall hfm) (hfm z) htm ht).eventually hz] with w hw
  intro (hw' : f w ⁻¹' t =ᵐ[μ] s)
  rw [measure_congr (hw'.symmDiff .rfl), symmDiff_comm] at hw
  exact hw.false

@[deprecated (since := "2026-07-09")]
alias isClosed_setOf_preimage_ae_eq := isClosed_setOfPred_preimage_ae_eq

end MeasureTheory


open Set Filter Function MeasureTheory Topology TopologicalSpace
open scoped ENNReal Topology symmDiff

namespace InvariantsUniversality.MarkedFreeze.RowFiniteChoice

noncomputable section

universe u
variable {X : Type u} [MeasurableSpace X]

def disagreement {Y : Type*} (μ : Measure X) (f g : X→Y) : ℝ≥0∞ :=
  μ {x | f x ≠ g x}

theorem disagreement_triangle {Y : Type*} (μ : Measure X) (f g h : X→Y) :
    disagreement μ f h ≤ disagreement μ f g + disagreement μ g h := by
  refine (measure_mono (show {x | f x ≠ h x} ⊆
    {x | f x ≠ g x} ∪ {x | g x ≠ h x} from ?_)).trans (measure_union_le _ _)
  intro x hx
  by_cases he : f x = g x
  · exact Or.inr fun eh=>hx (he.trans eh)
  · exact Or.inl he

theorem disagreement_symm {Y : Type*} (μ : Measure X) (f g : X→Y) :
    disagreement μ f g = disagreement μ g f := congrArg μ (Set.ext fun _=>ne_comm)

/-- Finite tables covering all measurable discrete readings up to any
given positive probability of a wrong value. The tables are independent
of the reading and do not assume countable range for the real labels. -/
theorem exists_countable_discrete_read_bank (μ : Measure X) [IsProbabilityMeasure μ]
    [MeasureTheory.IsSeparable μ] :
    ∃ A : Set (X→ℕ),A.Countable ∧ ∀ f : X→ℕ,Measurable f → ∀ ε : ℝ,0 < ε →
      ∃ a ∈ A, disagreement μ f a < ENNReal.ofReal ε := by
  classical
  obtain ⟨T,hTc,hTd⟩ := MeasureTheory.exists_countable_measureDense μ
  let : Countable T := hTc.to_subtype
  let step (n : ℕ) (t : Fin n→T) (x : X) : ℕ :=
    if h : ∃ i : ℕ,∃ hi : i<n,x∈(t ⟨i,hi⟩).val then Nat.find h else n
  let A := range (fun p : Σ n : ℕ,Fin n→T => step p.1 p.2)
  refine ⟨A,countable_range _,?_⟩
  intro f hf ε hε
  have hhalf : 0<ε/2 := half_pos hε
  let tail (n : ℕ) : Set X := {x | n≤f x}
  have hm (n : ℕ) : MeasurableSet (tail n) := measurableSet_le measurable_const hf
  have hn : Antitone tail := fun _ _ e _ hx=>e.trans hx
  have hNil : (⋂ n : ℕ,tail n) = ∅ := by
    ext x
    exact iff_false_intro (fun hx=>Nat.not_succ_le_self (f x) (mem_iInter.mp hx (f x+1)))
  have hTails : Tendsto (fun n : ℕ=>μ (tail n)) atTop (𝓝 0) := by
    simpa only [hNil,measure_empty,Function.comp_def] using tendsto_measure_iInter_atTop (fun n=>(hm n).nullMeasurableSet) hn
      ⟨0,measure_ne_top μ (tail 0)⟩
  obtain ⟨n,ht⟩ := eventually_atTop.mp (hTails.eventually_lt_const (ENNReal.ofReal_pos.mpr hhalf))
  let N := n+1
  let δ : ℝ := ε / (2 * (N+1 : ℕ))
  have hδ : 0<δ := by dsimp [δ]; positivity
  let S (i : Fin N) : Set X := {x | f x=i.val}
  have hSm (i : Fin N) : MeasurableSet (S i) := measurableSet_eq_fun hf measurable_const
  choose t htT hT_err using fun i : Fin N => hTd.approx (S i) (hSm i) (measure_ne_top μ _) δ hδ
  let u (i : Fin N) : T := ⟨t i,htT i⟩
  refine ⟨step N u,⟨⟨N,u⟩,rfl⟩,?_⟩
  have hsubset : {x | f x ≠ step N u x} ⊆ tail N ∪ ⋃ i : Fin N,S i ∆ t i := by
    intro x hx
    by_contra! hh
    have hN : f x<N := Nat.lt_of_not_ge (fun h=>hh (Or.inl h))
    have hno (i : Fin N) : x ∉ S i ∆ t i := fun h=>hh (Or.inr (mem_iUnion.mpr ⟨i,h⟩))
    have htest (i : Fin N) : (x ∈ t i) ↔ f x = i.val := by
      have hh := hno i
      change ¬((x ∈ S i ∧ x ∉ t i) ∨ (x ∈ t i ∧ x ∉ S i)) at hh
      change x∈t i ↔ x∈S i
      tauto
    have hex : ∃ i : ℕ,∃ hi : i<N,x∈(u ⟨i,hi⟩).val :=
      ⟨f x,hN,(htest ⟨f x,hN⟩).mpr rfl⟩
    obtain ⟨hbound,hFind⟩ := Nat.find_spec hex
    exact hx (by
      change f x = if h : ∃ i : ℕ,∃ hi : i<N,x∈(u ⟨i,hi⟩).val then Nat.find h else N
      rw [dite_eq_left hex]
      exact (htest ⟨Nat.find hex,hbound⟩).mp hFind)
  have hErr : μ (⋃ i : Fin N,S i ∆ t i) ≤ ENNReal.ofReal (ε/2) := by
    refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum fun i=>(hT_err i).le).trans ?_)
    rw [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
    apply ENNReal.ofReal_le_ofReal
    dsimp [δ]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : (0:ℝ) < 2 * (N+1 : ℕ))).mpr
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg N : (0:ℝ) ≤ N) hε.le]
  have hTail : μ (tail N) < ENNReal.ofReal (ε/2) := ht N (Nat.le_succ n)
  have hb : μ (tail N)+ENNReal.ofReal (ε/2) < ENNReal.ofReal (ε/2)+ENNReal.ofReal (ε/2) :=
    (ENNReal.add_lt_add_iff_right ENNReal.ofReal_ne_top).mpr hTail
  exact (measure_mono hsubset).trans_lt
    ((measure_union_le _ _).trans_lt
      ((add_le_add le_rfl hErr).trans_lt
        (hb.trans_le (by rw [← ENNReal.ofReal_add hhalf.le hhalf.le,add_halves]))))

end
end InvariantsUniversality.MarkedFreeze.RowFiniteChoice

#print axioms InvariantsUniversality.MarkedFreeze.RowFiniteChoice.exists_countable_discrete_read_bank

namespace InvariantsUniversality.MarkedFreeze.RowFiniteChoice
open Set Filter Function Topology TopologicalSpace MeasureTheory
open scoped Topology ENNReal symmDiff BigOperators
open JPCube (Cantor)
noncomputable section

universe u v
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [R1Space X]
  [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [R1Space Y]
  [MeasurableSpace Y] [BorelSpace Y] {μ : Measure X} {ν : Measure Y}
  [μ.InnerRegularCompactLTTop] [IsFiniteMeasure ν]

theorem finite_reader_disagreement_tendsto_zero
    {T : Type*} [Fintype T] [MeasurableSpace T] [MeasurableSingletonClass T]
    {ι : Type*} {l : Filter ι} {u : ι→C(X,Y)} {b : C(X,Y)}
    (hu : Tendsto u l (𝓝 b)) (hm : ∀ᶠ i in l, MeasurePreserving (u i) μ ν)
    (hb : MeasurePreserving b μ ν) {f : Y→T} (hf : Measurable f) :
    Tendsto (fun i=>disagreement μ (f ∘ u i) (f ∘ b)) l (𝓝 0) := by
  classical
  let V (t : T) : Set Y := f ⁻¹' {t}
  let E (i : ι) (t : T) : Set X := (u i ⁻¹' V t) ∆ (b ⁻¹' V t)
  have hE (i : ι) :
      {x | (f ∘ u i) x ≠ (f ∘ b) x} ⊆ ⋃ t,E i t := by
    intro x hx
    let t := f (u i x)
    refine mem_iUnion.mpr ⟨t,Or.inl ⟨rfl,?_⟩⟩
    exact fun hi=>hx hi.symm
  have hEV (i : ι) : disagreement μ (f ∘ u i) (f ∘ b) ≤ ∑ t,μ (E i t) :=
    (measure_mono (hE i)).trans (by simpa only [tsum_fintype] using measure_iUnion_le (E i))
  have ht (t : T) : Tendsto (fun i=>μ (E i t)) l (𝓝 0) :=
    tendsto_measure_symmDiff_preimage_nhds_zero hu hm hb ((hf (measurableSet_singleton t)).nullMeasurableSet)
      (measure_ne_top ν (V t))
  have hs : Tendsto (fun i=>∑ t,μ (E i t)) l (𝓝 0) := by
    simpa using (tendsto_finsetSum (Finset.univ : Finset T) (fun t _=>ht t))
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε=>?_ 
  filter_upwards [ENNReal.tendsto_nhds_zero.mp hs ε hε] with i hi
  exact (hEV i).trans hi

def capPrefix (n : ℕ) (x : Cantor) : Fin n→Bool := fun j=>x j.val

theorem capPrefix_measurable (n : ℕ) : Measurable (capPrefix n) :=
  measurable_pi_iff.mpr fun i=>measurable_pi_apply i.val

omit [TopologicalSpace X] [R1Space X] [BorelSpace X] in
theorem disagreement_is_iSup_prefix (μ : Measure X) (g h : X→Cantor) :
    disagreement μ g h = ⨆ n : ℕ,disagreement μ (capPrefix n ∘ g) (capPrefix n ∘ h) := by
  let D (n : ℕ) : Set X := {x | capPrefix n (g x) ≠ capPrefix n (h x)}
  have hm : Monotone D := by
    intro n m le x hx hn
    apply hx
    funext i
    exact congrFun hn ⟨i.val,i.isLt.trans_le le⟩
  have he : {x | g x ≠ h x} = ⋃ n,D n := by
    ext x
    constructor
    · intro hx
      by_contra hn
      apply hx
      funext j
      have eq : capPrefix (j+1) (g x) = capPrefix (j+1) (h x) := by
        by_contra hf
        exact hn (mem_iUnion.mpr ⟨j+1,hf⟩)
      exact congrFun eq ⟨j,Nat.lt_succ_self _⟩
    · intro hx heq
      obtain ⟨n,hn⟩ := mem_iUnion.mp hx
      exact hn (congrArg (capPrefix n) heq)
  change μ {x | g x ≠ h x} = ⨆ n,μ (D n)
  rw [he,hm.measure_iUnion]

/-- Separate fixed-marginal Borel readout is legitimate here, despite
the reader not being continuous: every finite output prefix is
controlled in measure, then the finite disagreement tests increase
to the literal nonequality event. -/
theorem disagreement_bound_at_compactOpen_limit
    {ι : Type*} {l : Filter ι} [NeBot l] {u : ι→C(X,Y)} {b : C(X,Y)}
    (hu : Tendsto u l (𝓝 b)) (hm : ∀ᶠ i in l, MeasurePreserving (u i) μ ν)
    (hb : MeasurePreserving b μ ν) {f : Y→Cantor} (hf : Measurable f)
    {g : X→Cantor} {c : ℝ≥0∞}
    (hC : ∀ᶠ i in l, disagreement μ (f ∘ u i) g ≤ c) :
    disagreement μ (f ∘ b) g ≤ c := by
  rw [disagreement_is_iSup_prefix]
  apply iSup_le
  intro n
  let fe : Y→Fin n→Bool := capPrefix n ∘ f
  let ge : X→Fin n→Bool := capPrefix n ∘ g
  let Δ (i : ι) := disagreement μ (fe ∘ u i) (fe ∘ b)
  have hΔ : Tendsto Δ l (𝓝 0) :=
    finite_reader_disagreement_tendsto_zero hu hm hb ((capPrefix_measurable n).comp hf)
  have he (i : ι) : disagreement μ (fe ∘ u i) ge ≤ disagreement μ (f ∘ u i) g :=
    measure_mono (fun x hx hEq=>hx (congrArg (capPrefix n) hEq))
  have hv : Tendsto (fun i=>c+Δ i) l (𝓝 c) := by
    simpa only [add_zero] using tendsto_const_nhds.add hΔ
  have hLe : ∀ᶠ i in l,disagreement μ (fe ∘ b) ge ≤ c+Δ i := by
    filter_upwards [hC] with i hi
    calc
      disagreement μ (fe ∘ b) ge ≤
          disagreement μ (fe ∘ b) (fe ∘ u i) + disagreement μ (fe ∘ u i) ge :=
        disagreement_triangle μ (fe ∘ b) (fe ∘ u i) ge
      _ = disagreement μ (fe ∘ u i) ge + Δ i := by
        exact (congrArg (fun t=>t+disagreement μ (fe ∘ u i) ge)
          (disagreement_symm μ (fe ∘ b) (fe ∘ u i))).trans (add_comm _ _)
      _ ≤ c+Δ i := add_le_add ((he i).trans hi) le_rfl
  exact ge_of_tendsto hv hLe

end
end InvariantsUniversality.MarkedFreeze.RowFiniteChoice

#print axioms InvariantsUniversality.MarkedFreeze.RowFiniteChoice.disagreement_bound_at_compactOpen_limit


open Set Filter Function Topology TopologicalSpace MeasureTheory
open scoped Topology Uniformity

namespace InvariantsUniversality.MarkedFreeze.RowFiniteChoice
open JPCube (Cantor)
open Chapter8.ClassHitTests (rawXor)
open FreshExtract (Baire)

noncomputable section

theorem compactOpen_rows_of_eventual_uniform_bits {X ι : Type*} [TopologicalSpace X] {l : Filter ι}
    {u : ι→C(X,Rows)} {b : C(X,Rows)}
    (hu : ∀ j i : ℕ,∀ᶠ t in l,∀ x : X,u t x j i=b x j i) :
    Tendsto u l (𝓝 b) := by
  apply ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr
  intro K _
  apply TendstoUniformly.tendstoUniformlyOn
  apply tendstoUniformly_iff_tendsto.mpr
  rw [Pi.uniformity]
  apply tendsto_iInf.mpr
  intro j
  rw [tendsto_comap_iff,Pi.uniformity]
  apply tendsto_iInf.mpr
  intro i
  rw [tendsto_comap_iff]
  intro U hU
  have h := (tendsto_fst : Tendsto (Prod.fst : ι×X→ι) (l×ˢ(⊤ : Filter X)) l).eventually (hu j i)
  exact mem_map.mpr (h.mono fun p hp=>by
    change (b p.2 j i,u p.1 p.2 j i) ∈ U
    rw [hp p.2]
    exact refl_mem_uniformity hU)

def untruncatedRows (n : ℕ) (z : Rows) : Rows :=
  fun j i=>if n≤j then z j i else false

def truncatedRows (n m : ℕ) (z : Rows) : Rows :=
  fun j i=>if n≤j ∧ i<m then z j i else false

def drawPrefixCode (n m : ℕ) (z : Rows) : Baire :=
  fun j=>if n≤j then rowMask (fun _=>false) (z j) m else 0

theorem drawPrefixCode_bits (n m : ℕ) (z : Rows) (j i : ℕ) :
    (drawPrefixCode n m z j).testBit i = truncatedRows n m z j i := by
  by_cases h : n≤j <;> by_cases hi : i<m <;> simp [drawPrefixCode,truncatedRows,rowMask_bit,h,hi]

theorem truncatedRows_continuous (n m : ℕ) : Continuous (truncatedRows n m) := by
  apply continuous_pi
  intro j
  apply continuous_pi
  intro i
  by_cases h : n≤j ∧ i<m
  · simpa [truncatedRows,h,Function.comp_def] using
      ((continuous_apply i : Continuous (Function.eval i : Cantor→Bool)).comp
        (continuous_apply j : Continuous (Function.eval j : Rows→Cantor)))
  · simpa [truncatedRows,h,Function.comp_def] using (continuous_const : Continuous (fun _ : Rows=>false))

theorem untruncatedRows_continuous (n : ℕ) : Continuous (untruncatedRows n) := by
  apply continuous_pi
  intro j
  apply continuous_pi
  intro i
  by_cases h : n≤j
  · simpa [untruncatedRows,h,Function.comp_def] using
      ((continuous_apply i : Continuous (Function.eval i : Cantor→Bool)).comp
        (continuous_apply j : Continuous (Function.eval j : Rows→Cantor)))
  · simpa [untruncatedRows,h,Function.comp_def] using (continuous_const : Continuous (fun _ : Rows=>false))

noncomputable def samplePartial (n m : ℕ) : C(Rows×Rows,Rows) where
  toFun p := xorRows (truncatedRows n m p.1) p.2
  continuous_toFun := xorRows_joint_cont.comp
    (((truncatedRows_continuous n m).comp continuous_fst).prodMk continuous_snd)

noncomputable def sampleFull (n : ℕ) : C(Rows×Rows,Rows) where
  toFun p := xorRows (untruncatedRows n p.1) p.2
  continuous_toFun := xorRows_joint_cont.comp
    (((untruncatedRows_continuous n).comp continuous_fst).prodMk continuous_snd)

theorem samplePartial_as_flip (n m : ℕ) (z x : Rows) :
    samplePartial n m (z,x)=flipRows (drawPrefixCode n m z) x := by
  funext j i
  change rawXor (truncatedRows n m z j) (x j) i = flipRow (drawPrefixCode n m z j) (x j) i
  rw [flipRow_as_rawXor]
  simp only [rawXor,drawPrefixCode_bits]

theorem samplePartial_tendsto_full (n : ℕ) :
    Tendsto (samplePartial n) atTop (𝓝 (sampleFull n)) := by
  apply compactOpen_rows_of_eventual_uniform_bits
  intro j i
  filter_upwards [eventually_ge_atTop (i+1)] with m hm p
  have hi : i<m := Nat.lt_of_succ_le hm
  change rawXor (truncatedRows n m p.1 j) (p.2 j) i =
    rawXor (untruncatedRows n p.1 j) (p.2 j) i
  simp [rawXor,truncatedRows,untruncatedRows,hi]

end
end InvariantsUniversality.MarkedFreeze.RowFiniteChoice

#print axioms InvariantsUniversality.MarkedFreeze.RowFiniteChoice.samplePartial_as_flip
#print axioms InvariantsUniversality.MarkedFreeze.RowFiniteChoice.samplePartial_tendsto_full

namespace InvariantsUniversality.MarkedFreeze.RowFiniteChoice
open Set Filter Function Topology TopologicalSpace MeasureTheory
open scoped Topology ENNReal
open JPCube (Cantor)
open FreshExtract (Baire prefix_sub_open)
open CubeTrace (actualCylinder)

noncomputable section

def flipOperator (a : Baire) : C(Rows,Rows) where
  toFun := flipRows a
  continuous_toFun := flipRows_continuous.comp (continuous_id.prodMk continuous_const)

theorem flipOperator_continuous : Continuous flipOperator :=
  ContinuousMap.continuous_of_continuous_uncurry _ (flipRows_continuous.comp continuous_swap)

def rowLabelDistance (f : Rows→Cantor) (a b : Baire) : ℝ≥0∞ :=
  disagreement fairRows (f ∘ flipRows a) (f ∘ flipRows b)

theorem rowLabelDistance_triangle (f : Rows→Cantor) (a b c : Baire) :
    rowLabelDistance f a c ≤ rowLabelDistance f a b + rowLabelDistance f b c :=
  disagreement_triangle _ _ _ _

theorem rowLabelDistance_shift {f : Rows→Cantor} (hf : Measurable f) (a b c : Baire) :
    rowLabelDistance f (maskShift c a) (maskShift c b) = rowLabelDistance f a b := by
  let V : Set Rows := {x | f (flipRows a x) ≠ f (flipRows b x)}
  have hV : MeasurableSet V :=
    (measurableSet_eq_fun (hf.comp (fairRows_flip a).measurable)
      (hf.comp (fairRows_flip b).measurable)).compl
  have he : {x | f (flipRows (maskShift c a) x) ≠ f (flipRows (maskShift c b) x)} =
     flipRows c ⁻¹' V := by
    ext x
    simp [V,flipRows_shift]
  change fairRows {x | f (flipRows (maskShift c a) x) ≠ f (flipRows (maskShift c b) x)}=fairRows V
  rw [he]
  exact (fairRows_flip c).measure_preimage hV.nullMeasurableSet

theorem rowLabelDistance_ball_closed {f : Rows→Cantor} (hf : Measurable f)
    (a : Baire) (r : ℝ≥0∞) : IsClosed {g | rowLabelDistance f g a≤r} := by
  refine IsSeqClosed.isClosed ?_
  intro u z hu hz
  have ht : Tendsto (fun n=>flipOperator (u n)) atTop (𝓝 (flipOperator z)) :=
    (flipOperator_continuous.tendsto z).comp hz
  have hm : ∀ᶠ n in atTop,MeasurePreserving (flipOperator (u n)) fairRows fairRows :=
    Eventually.of_forall fun n=>fairRows_flip (u n)
  exact disagreement_bound_at_compactOpen_limit ht hm (fairRows_flip z) hf
    (Eventually.of_forall hu)

theorem existsOrbitIndex {f : Rows→ℕ→Cantor}
    (hInv : ∀ x y : Rows,rowRelation x y → range (f x)=range (f y))
    (g : Baire) (x : Rows) : ∃ n,f x n=f (flipRows g x) 0 := by
  change f (flipRows g x) 0 ∈ range (f x)
  rw [hInv x _ (flipRows_related g x)]
  exact mem_range_self 0

def firstOrbitIndex {f : Rows→ℕ→Cantor}
    (hInv : ∀ x y : Rows,rowRelation x y → range (f x)=range (f y))
    (g : Baire) (x : Rows) : ℕ := by
  classical
  exact Nat.find (existsOrbitIndex hInv g x)

theorem firstOrbitIndex_eq {f : Rows→ℕ→Cantor}
    (hInv : ∀ x y : Rows,rowRelation x y→ range (f x)=range (f y))
    (g : Baire) (x : Rows) : f x (firstOrbitIndex hInv g x)=f (flipRows g x) 0 := by
  classical
  exact (Nat.find_spec (existsOrbitIndex hInv g x))

theorem firstOrbitIndex_measurable {f : Rows→ℕ→Cantor}
    (hf : Measurable f) (hInv : ∀ x y : Rows,rowRelation x y→ range (f x)=range (f y))
    (g : Baire) : Measurable (firstOrbitIndex hInv g) := by
  classical
  refine measurable_find (existsOrbitIndex hInv g) fun n=>?_
  have h0 : Measurable (fun x=>f (flipRows g x) 0) :=
    ((measurable_pi_apply 0).comp hf).comp (fairRows_flip g).measurable
  exact measurableSet_eq_fun ((measurable_pi_apply n).comp hf) h0

theorem firstOrbitIndex_same_iff {f : Rows→ℕ→Cantor}
    (hInv : ∀ x y : Rows,rowRelation x y→ range (f x)=range (f y))
    (g b : Baire) (x : Rows) :
    firstOrbitIndex hInv g x = firstOrbitIndex hInv b x ↔ f (flipRows g x) 0=f (flipRows b x) 0 := by
  constructor
  · intro h
    have xg := firstOrbitIndex_eq hInv g x
    have xb := firstOrbitIndex_eq hInv b x
    rwa [h,xb,eq_comm] at xg
  · intro h
    classical
    apply le_antisymm
    · exact Nat.find_min' (existsOrbitIndex hInv g x)
        ((firstOrbitIndex_eq hInv b x).trans h.symm)
    · exact Nat.find_min' (existsOrbitIndex hInv b x)
        ((firstOrbitIndex_eq hInv g x).trans h)

theorem firstOrbitIndex_distance {f : Rows→ℕ→Cantor}
    (hInv : ∀ x y : Rows,rowRelation x y→ range (f x)=range (f y))
    (g b : Baire) :
    rowLabelDistance (fun x=> f x 0) g b =
      disagreement fairRows (firstOrbitIndex hInv g) (firstOrbitIndex hInv b) := by
  exact congrArg fairRows (Set.ext fun x=>not_congr (firstOrbitIndex_same_iff hInv g b x).symm)

theorem zero_mask_identity (x : Rows) : flipRows (fun _=>0) x=x := funext fun n=>flipRow_zero (x n)

theorem rowLabel_small_on_finite_stabilizer {f : Rows→ℕ→Cantor}
    (hf : Measurable f) (hInv : ∀ x y : Rows,rowRelation x y→ range (f x)=range (f y)) :
    ∃ n : ℕ,∀ g : Baire,(∀ i : Fin n,g i.val=0) →
      rowLabelDistance (fun x=>f x 0) g (fun _=>0) ≤ 1/4 := by
  classical
  let : MeasureTheory.IsSeparable fairRows := MeasureTheory.isSeparable_of_sigmaFinite _
  obtain ⟨A,hAc,hA⟩ := exists_countable_discrete_read_bank fairRows
  let : Countable A := hAc.to_subtype
  let b : ℝ≥0∞ := ENNReal.ofReal (1/16:ℝ)
  let r : ℝ≥0∞ := b+b
  let ind (g : Baire) := firstOrbitIndex hInv g
  let Near (g : Baire) (a : A) := disagreement fairRows (ind g) a.val < b
  let center (a : A) : Baire := if h : ∃ g,Near g a then h.choose else fun _=>0
  let C (a : A) : Set Baire := {g | rowLabelDistance (fun x=>f x 0) g (center a) ≤ r}
  have mF : Measurable (fun x=>f x 0) := (measurable_pi_apply 0).comp hf
  have hC (a : A) : IsClosed (C a) := rowLabelDistance_ball_closed mF (center a) r
  have hAll : (⋃ a,C a)=univ := by
    apply Set.eq_univ_of_forall
    intro g
    obtain ⟨u,hu,hgu⟩ := hA (ind g) (firstOrbitIndex_measurable hf hInv g)
      (1/16:ℝ) (by norm_num)
    let a : A := ⟨u,hu⟩
    have hN : ∃ g',Near g' a := ⟨g,hgu⟩
    refine mem_iUnion.mpr ⟨a,?_⟩
    have hca : Near (center a) a := by unfold center; rw [dite_eq_left hN]; exact hN.choose_spec
    change rowLabelDistance (fun x=>f x 0) g (center a) ≤ r
    rw [firstOrbitIndex_distance]
    refine (disagreement_triangle _ _ a.val _).trans (add_le_add hgu.le ?_)
    rw [disagreement_symm]
    exact hca.le
  have he : ∃ a : A,(interior (C a)).Nonempty := by
    by_contra! hno
    have hm (a : A) : IsMeagre (C a) := by
      apply IsNowhereDense.isMeagre
      change interior (closure (C a))=∅
      rw [(hC a).closure_eq]
      exact hno a
    have hU := isMeagre_iUnion hm
    rw [hAll] at hU
    exact (not_isMeagre_of_isOpen isOpen_univ univ_nonempty) hU
  obtain ⟨a,z,hz⟩ := he
  obtain ⟨n,hn⟩ := prefix_sub_open isOpen_interior hz
  have hzC := interior_subset hz
  refine ⟨n,fun g hg=>?_⟩
  have hMem : maskShift z g ∈ interior (C a) := by
    apply hn
    intro i
    change g i.val ^^^ z i.val=z i.val
    simp [hg i]
  have hmC := interior_subset hMem
  have hZero : maskShift z (fun _=>0)=z := funext fun i=>Nat.zero_xor (z i)
  have h := rowLabelDistance_triangle (fun x=>f x 0) (maskShift z g) (center a) z
  have hsymm : rowLabelDistance (fun x=>f x 0) (center a) z =
      rowLabelDistance (fun x=>f x 0) z (center a) := disagreement_symm _ _ _
  have heq : rowLabelDistance (fun x=>f x 0) (maskShift z g) z =
      rowLabelDistance (fun x=>f x 0) g (fun _=>0) := by
    calc
      _ = rowLabelDistance (fun x=>f x 0) (maskShift z g) (maskShift z (fun _=>0)) :=
        congrArg (rowLabelDistance (fun x=>f x 0) (maskShift z g)) hZero.symm
      _ = _ := rowLabelDistance_shift mF g (fun _=>0) z
  rw [heq,hsymm] at h
  have hr : r+r ≤ (1/4:ℝ≥0∞) := by
    have hB : ENNReal.ofReal (1/16:ℝ) + ENNReal.ofReal (1/16:ℝ) =
        ENNReal.ofReal (1/8:ℝ) := by
      rw [←ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    have hR : r = ENNReal.ofReal (1/8:ℝ) := hB
    have hQ : ENNReal.ofReal (1/4:ℝ) = (1/4:ℝ≥0∞) := by
      rw [ENNReal.ofReal_div_of_pos (show (0:ℝ)<4 by norm_num),ENNReal.ofReal_one]
      norm_num
    rw [hR,←hQ,←ENNReal.ofReal_add (by norm_num) (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  exact h.trans ((add_le_add hmC hzC).trans hr)

end
end InvariantsUniversality.MarkedFreeze.RowFiniteChoice

#print axioms InvariantsUniversality.MarkedFreeze.RowFiniteChoice.rowLabel_small_on_finite_stabilizer

namespace InvariantsUniversality.MarkedFreeze.RowFiniteChoice
open Set Filter Function Topology TopologicalSpace MeasureTheory
open scoped Topology ENNReal
open JPCube (Cantor fairHaar)
open Chapter8.ClassHitTests
open FreshExtract (Baire)

noncomputable section

theorem preserve_rows_by_fibre {F : Rows×Rows→Rows}
    (mF : Measurable F) (hF : ∀ z,MeasurePreserving (fun x=>F (z,x)) fairRows fairRows) :
    MeasurePreserving F (fairRows.prod fairRows) fairRows := by
  refine ⟨mF,?_⟩
  ext U hU
  rw [Measure.map_apply mF hU,Measure.prod_apply (mF hU)]
  have he (z : Rows) : fairRows (Prod.mk z ⁻¹' (F ⁻¹' U)) = fairRows U :=
    (hF z).measure_preimage hU.nullMeasurableSet
  simp only [he,lintegral_const,measure_univ,mul_one]

theorem samplePartial_preserves (n m : ℕ) :
    MeasurePreserving (samplePartial n m) (fairRows.prod fairRows) fairRows :=
  preserve_rows_by_fibre (samplePartial n m).continuous.measurable
    (fun z=>fairRows_xor (truncatedRows n m z))

theorem sampleFull_preserves (n : ℕ) :
    MeasurePreserving (sampleFull n) (fairRows.prod fairRows) fairRows :=
  preserve_rows_by_fibre (sampleFull n).continuous.measurable
    (fun z=>fairRows_xor (untruncatedRows n z))

def spliceNewTail (n : ℕ) (z x : Rows) : Rows :=
  (rowSplit n).symm ((rowSplit n x).1,(rowSplit n z).2)

theorem spliceNewTail_cont (n : ℕ) : Continuous (fun p : Rows×Rows=>spliceNewTail n p.1 p.2) := by
  apply (rowSplit n).symm.continuous.comp
  exact (continuous_fst.comp ((rowSplit n).continuous.comp continuous_snd)).prodMk
    (continuous_snd.comp ((rowSplit n).continuous.comp continuous_fst))

theorem sampleFull_is_splice (n : ℕ) (z x : Rows) :
    sampleFull n (z,x)=spliceNewTail n (xorRows z x) x := by
  funext j
  change rawXor (untruncatedRows n z j) (x j) =
    (rowSplit n).symm ((rowSplit n x).1,(rowSplit n (xorRows z x)).2) j
  by_cases h : j<n
  · rw [rowSplit_inverse_head n _ _ j h]
    have he : untruncatedRows n z j = fun _=>false := by
      funext i
      exact ite_eq_right (Nat.not_le_of_gt h)
    rw [he]
    rfl
  · rw [rowSplit_inverse_tail n _ _ j h]
    have he : untruncatedRows n z j=z j := funext fun _=>ite_eq_left (Nat.le_of_not_gt h)
    rw [he]
    rfl

theorem xor_sample_twist_preserves :
    MeasurePreserving (fun p : Rows×Rows=>(xorRows p.1 p.2,p.2))
      (fairRows.prod fairRows) (fairRows.prod fairRows) := by
  have hMeas : Measurable (fun p : Rows×Rows=>xorRows p.2 p.1) :=
    (xorRows_joint_cont.comp continuous_swap).measurable
  have hF (a : Rows) : MeasurePreserving (fun z=>xorRows z a) fairRows fairRows := by
    have he : (fun z=>xorRows z a)=xorRows a :=
      funext fun z=>funext fun j=>rawXor_comm (z j) (a j)
    rw [he]
    exact fairRows_xor a
  have hz := (MeasurePreserving.id fairRows).skew_product hMeas
    (ae_of_all _ fun a=>(hF a).map_eq)
  exact Measure.measurePreserving_swap.comp (hz.comp Measure.measurePreserving_swap)

theorem otherwise_tail_hit_ae_null {H : Set Cantor} (mH : MeasurableSet H) (hH : fairHaar H=0)
    (n : ℕ) (a : RowHead n) (c : Cantor) :
    ∀ᵐ t ∂fairTail n, ((rowSplit n).symm (a,t),c) ∉ rowHit H := by
  have hNull : ∀ᵐ x ∂fairHaar, rawXor x c ∉ H := by
    apply ae_iff.mpr
    have he : {x | ¬rawXor x c ∉ H} = rawXor c ⁻¹' H := by
      ext x
      simp [rawXor_comm x c]
    rw [he]
    exact (fairHaar_preimage_xor c mH).trans hH
  have ht (j : {j : ℕ // ¬ j < n}) :
      ∀ᵐ t ∂fairTail n,rawXor (t j) c ∉ H :=
    (measurePreserving_eval_infinitePi (fun _ : {j : ℕ // ¬ j < n}=>fairHaar) j).quasiMeasurePreserving.ae hNull
  filter_upwards [ae_all_iff.mpr ht] with t ht'
  intro h
  obtain ⟨j,hj,hY⟩ := h n
  have hj' := Nat.not_lt_of_le hj
  apply ht' ⟨j,hj'⟩
  change rawXor ((rowSplit n).symm (a,t) j) c ∈ H at hY
  rwa [rowSplit_inverse_tail n a t j hj'] at hY

theorem rowHit_independent_splice_ae_null {H : Set Cantor} (mH : MeasurableSet H) (hH : fairHaar H=0)
    {f : Rows→Cantor} (hf : Measurable f) (n : ℕ) :
    ∀ᵐ p ∂fairRows.prod fairRows, (p.2,f (spliceNewTail n p.1 p.2))∉rowHit H := by
  have mHit := rowHit_borel mH
  have mp : Measurable (fun p : Rows×Rows=>(p.2,f (spliceNewTail n p.1 p.2))) :=
    measurable_snd.prodMk (hf.comp (spliceNewTail_cont n).measurable)
  apply (Measure.ae_prod_iff_ae_ae (mHit.compl.preimage mp)).mpr
  refine ae_of_all _ fun z=>?_ 
  have me : Measurable (fun x : Rows=>(x,f (spliceNewTail n z x))) :=
    measurable_id.prodMk (hf.comp ((spliceNewTail_cont n).comp
      (continuous_const.prodMk continuous_id)).measurable)
  rw [←(fairMerge n).map_eq]
  apply (ae_map_iff (fairMerge n).measurable.aemeasurable (mHit.compl.preimage me)).mpr
  apply (Measure.ae_prod_iff_ae_ae ((mHit.compl.preimage me).preimage
    (fairMerge n).measurable)).mpr
  apply ae_of_all
  intro a
  let c := f ((rowSplit n).symm (a,(rowSplit n z).2))
  filter_upwards [otherwise_tail_hit_ae_null mH hH n a c] with t ht
  change ((rowSplit n).symm (a,t),f (spliceNewTail n z ((rowSplit n).symm (a,t))))∉rowHit H
  unfold spliceNewTail
  rw [(rowSplit n).apply_symm_apply]
  exact ht

theorem sampleFull_avoids_actual_rowHit {H : Set Cantor} (mH : MeasurableSet H) (hH : fairHaar H=0)
    {f : Rows→Cantor} (hf : Measurable f) (n : ℕ) :
    ∀ᵐ p ∂fairRows.prod fairRows, (p.2,f (sampleFull n p))∉rowHit H := by
  filter_upwards [xor_sample_twist_preserves.quasiMeasurePreserving.ae
    (rowHit_independent_splice_ae_null mH hH hf n)] with p hp
  rw [sampleFull_is_splice n p.1 p.2]
  exact hp

theorem rowHit_no_invariant_borel_choice {H : Set Cantor} (mH : MeasurableSet H) (hH : fairHaar H=0)
    {f : Rows→ℕ→Cantor} (hf : Measurable f)
    (hInv : ∀ x y : Rows,rowRelation x y → range (f x) = range (f y))
    (hSel : ∀ x i,(x,f x i) ∈ rowHit H) : False := by
  obtain ⟨n,hn⟩ := rowLabel_small_on_finite_stabilizer hf hInv
  let F (x : Rows) := f x 0
  have mF : Measurable F := (measurable_pi_apply 0).comp hf
  let g (p : Rows×Rows) := F p.2
  have mg : Measurable g := mF.comp measurable_snd
  have hPrefix (m : ℕ) :
      disagreement (fairRows.prod fairRows) (F ∘ samplePartial n m) g ≤ 1/4 := by
    let V : Set (Rows×Rows) := {p | F (samplePartial n m p) ≠ g p}
    have mV : MeasurableSet V :=
      (measurableSet_eq_fun (mF.comp (samplePartial n m).continuous.measurable) mg).compl
    change (fairRows.prod fairRows) V ≤ 1/4
    rw [Measure.prod_apply mV]
    have hB (z : Rows) : fairRows (Prod.mk z ⁻¹' V) ≤ 1/4 := by
      let a := drawPrefixCode n m z
      have hHead (i : Fin n) : a i.val=0 := ite_eq_right (Nat.not_le_of_gt i.isLt)
      have hb := hn a hHead
      have he : Prod.mk z ⁻¹' V = {x | F (flipRows a x) ≠ F x} := by
        ext x
        change F (samplePartial n m (z,x)) ≠ F x ↔ F (flipRows a x) ≠ F x
        rw [samplePartial_as_flip]
      rw [he]
      simpa [rowLabelDistance,disagreement,zero_mask_identity] using hb
    have hInt : (∫⁻ z, fairRows (Prod.mk z ⁻¹' V) ∂fairRows) ≤
        ∫⁻ _ : Rows, (1/4 : ℝ≥0∞) ∂fairRows := lintegral_mono hB
    simpa using hInt
  let : (uniformity Bool).IsCountablyGenerated := by
    change (𝓟 (SetRel.id : Set (Bool×Bool))).IsCountablyGenerated
    infer_instance
  let : IsCompletelyPseudoMetrizableSpace Bool :=
    IsCompletelyPseudoMetrizableSpace.of_completeSpace_pseudometrizable
  let : BorelSpace Cantor := inferInstanceAs (BorelSpace (ℕ→Bool))
  let : BorelSpace Rows := inferInstanceAs (BorelSpace (ℕ→Cantor))
  let : BorelSpace (Rows×Rows) := Prod.borelSpace
  let : (fairRows.prod fairRows).InnerRegularCompactLTTop :=
    MeasureTheory.instInnerRegularCompactLTTopOfIsCompletelyPseudoMetrizableSpace _
  have hFinal : disagreement (fairRows.prod fairRows) (F ∘ sampleFull n) g ≤ 1/4 :=
    disagreement_bound_at_compactOpen_limit (samplePartial_tendsto_full n)
      (Eventually.of_forall (samplePartial_preserves n)) (sampleFull_preserves n) mF
      (Eventually.of_forall hPrefix)
  have ha : ∀ᵐ p ∂fairRows.prod fairRows,F (sampleFull n p) ≠ g p := by
    filter_upwards [sampleFull_avoids_actual_rowHit mH hH mF n] with p hp he
    exact hp (he.symm ▸ hSel p.2 0)
  have hMass : disagreement (fairRows.prod fairRows) (F ∘ sampleFull n) g = 1 := by
    have h := (ae_iff_measure_eq
      ((measurableSet_eq_fun (mF.comp (sampleFull n).continuous.measurable) mg).compl.nullMeasurableSet)).mp ha
    simpa [disagreement] using h
  rw [hMass] at hFinal
  norm_num at hFinal

end
end InvariantsUniversality.MarkedFreeze.RowFiniteChoice

#print axioms InvariantsUniversality.MarkedFreeze.RowFiniteChoice.rowHit_no_invariant_borel_choice

namespace InvariantsUniversality.MarkedFreeze.RowFiniteChoice
open Set Function Filter Topology TopologicalSpace MeasureTheory
open JPCube (Cantor fairHaar)

abbrev NoRowInvariantCountableChoice (P : Set (Rows×Cantor)) : Prop :=
  ¬ ∃ f : Rows→ℕ→Cantor,Measurable f ∧ (∀ x n,(x,f x n)∈P) ∧
    ∀ x x' : Rows,CubeTrace.E3 x x' → range (f x)=range (f x')

/-- The printed conull and comeager two-field theorem, with the exact
E₀^ω carrier and everywhere Borel lists. The comeager field is the
literal complement of the conull field. -/
theorem printed_row_two_field_obstruction_2_1_2 :
    ∃ P Q : Set (Rows×Cantor), MeasurableSet P ∧ MeasurableSet Q ∧
      (∀ x x' : Rows, CubeTrace.E3 x x' → Prod.mk x ⁻¹' P = Prod.mk x' ⁻¹' P) ∧
      (∀ x x' : Rows, CubeTrace.E3 x x' → Prod.mk x ⁻¹' Q = Prod.mk x' ⁻¹' Q) ∧
      (∀ x, ∀ᵐ y ∂fairHaar, (x,y)∈P) ∧
      (∀ x, ∀ᶠ y in residual Cantor, (x,y)∈Q) ∧
      NoRowInvariantCountableChoice P ∧ NoRowInvariantCountableChoice Q := by
  obtain ⟨H,hB,hR,h0,hI⟩ := exists_eZero_invariant_comeager_null
  have hInv (x x' : Rows) (h : CubeTrace.E3 x x') :
      Prod.mk x ⁻¹' rowHit H = Prod.mk x' ⁻¹' rowHit H :=
    Set.ext fun y=>rowHit_invariant hI ((rowRelation_eq_EThree _ _).mpr h) y
  refine ⟨(rowHit H)ᶜ,rowHit H,(rowHit_borel hB).compl,rowHit_borel hB,?_,hInv,
    rowMiss_conull_sections hB h0,rowHit_residual_sections hR,?_ ,?_⟩
  · intro x x' h
    ext y
    exact not_congr (Set.ext_iff.mp (hInv x x' h) y)
  · rintro ⟨f,hf,hSel,hI⟩
    exact rowMiss_no_invariant_borel_choice hR hf
      (fun x x' h=>hI x x' ((rowRelation_eq_EThree _ _).mp h)) hSel
  · rintro ⟨f,hf,hSel,hI⟩
    exact rowHit_no_invariant_borel_choice hB h0 hf
      (fun x x' h=>hI x x' ((rowRelation_eq_EThree _ _).mp h)) hSel

end InvariantsUniversality.MarkedFreeze.RowFiniteChoice

#print axioms InvariantsUniversality.MarkedFreeze.RowFiniteChoice.printed_row_two_field_obstruction_2_1_2
