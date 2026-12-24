module
public import CyclicCompletionBorelExact

@[expose] public section
namespace InvariantsUniversality.BorelTensors
open scoped Classical DirectSum BigOperators LevelDivision.Code
open Function Set MeasureTheory
open Coordinates LevelDivision LevelDivision.Code IU.Root.Ch17.JointGroups
noncomputable section

def stageActualCoordinate {X : Type*} (o : X → ℕ) {m : ℕ} (i : X) (h : o i ∣ m) :
    Modulo (CyclicSum o) m →+ IntCyclic (o i) :=
  QuotientAddGroup.lift _ (AddMonoidHom.mk' (fun x : CyclicSum o => x i) (fun a b => DFinsupp.add_apply a b i)) (fun a ⟨z,hz⟩ => by
    apply AddMonoidHom.mem_ker.mpr
    rw [← hz]
    change (m • z) i = 0
    rw [DFinsupp.nsmul_apply]
    exact cyclicNatDivKill h _)

@[simp] theorem stageActualCoordinate_mk {X : Type*} (o : X → ℕ) {m : ℕ} (i : X) (h : o i ∣ m)
    (x : CyclicSum o) : stageActualCoordinate o i h (quotientMod _ _ x) = x i := rfl

theorem stageActualCoordinate_natural {X : Type*} (o : X → ℕ) {m n : ℕ} (i : X)
    (h : o i ∣ m) (hmn : m ∣ n) (x : Modulo (CyclicSum o) n) :
    stageActualCoordinate o i (h.trans hmn) x = stageActualCoordinate o i h (moduloReduction _ hmn x) := by
  obtain ⟨y,rfl⟩ := quotientMod_surjective _ _ x
  rfl

def actualCoordinate {X : Type*} (o : X → ℕ) (ho : ∀ i, 0 < o i) (i : X) :
    ModularCompletion (CyclicSum o) →+ IntCyclic (o i) :=
  (stageActualCoordinate o i (Nat.dvd_factorial (ho i) le_rfl)).comp (readModularStage (o i))

theorem actualCoordinate_late {X : Type*} (o : X → ℕ) (ho : ∀ i, 0 < o i) (i : X)
    (n : ℕ) (hn : o i ≤ n) (x : ModularCompletion (CyclicSum o)) :
    actualCoordinate o ho i x = stageActualCoordinate o i (Nat.dvd_factorial (ho i) hn) (x.val n) := by
  change stageActualCoordinate o i (Nat.dvd_factorial (ho i) (le_refl (o i))) (x.val (o i)) = _
  symm
  rw [stageActualCoordinate_natural o i (Nat.dvd_factorial (ho i) le_rfl)
    (Nat.factorial_dvd_factorial hn),x.property (o i) n hn]

theorem actualCoordinate_late_digit {X : Type*} (o : X → ℕ) (ho : ∀ i, 0 < o i) (i : X)
    (n : ℕ) (hn : o i ≤ n) (x : ModularCompletion (CyclicSum o)) :
    (intCyclicZMod (o i) (actualCoordinate o ho i x)).val =
      (modularStageDigits o _ (Nat.factorial_pos n) (x.val n)).val i := by
  rw [actualCoordinate_late o ho i n hn]
  obtain ⟨y,hy⟩ := quotientMod_surjective _ _ (x.val n)
  rw [← hy,stageActualCoordinate_mk]
  obtain ⟨c,rfl⟩ := cyclicPack_surjective o y
  change _ = (digitEquiv _ (gcdOrders_pos o (Nat.factorial_pos n))
    (gcdCyclicReduction o _ (cyclicPack o c))).val i
  rw [gcdCyclicReduction_pack,digitEquiv_value,cyclicPack_apply,cyclicPack_apply,
    intCyclicZMod_mk,intCyclicZMod_mk]
  have h : gcdOrders o (Nat.factorial n) i = o i := Nat.gcd_eq_right (Nat.dvd_factorial (ho i) hn)
  rw [h]

def selectedCyclicCoordinates {X : Type*} (o : X → ℕ) (ho : ∀ i, 0 < o i)
    (s : Finset X) (x : ModularCompletion (CyclicSum o)) : CyclicSum o :=
  DFinsupp.mk s (fun i => actualCoordinate o ho i.val x)

theorem selectedCyclicCoordinates_killed {X : Type*} (o : X → ℕ) (ho : ∀ i, 0 < o i)
    (s : Finset X) {x : ModularCompletion (CyclicSum o)} (a : ℕ) (h : a • x = 0) :
    a • selectedCyclicCoordinates o ho s x = 0 := by
  ext i
  rw [DFinsupp.nsmul_apply,DFinsupp.zero_apply]
  by_cases hi : i∈s
  · rw [selectedCyclicCoordinates,DFinsupp.mk_of_mem hi,← map_nsmul,h,map_zero]
  · rw [selectedCyclicCoordinates,DFinsupp.mk_of_notMem hi,nsmul_zero]

def visibleCyclicCoordinates {X : Type*} (o : X → ℕ) (x : ModularCompletion (CyclicSum o))
    (m : ℕ) (hm : 0 < m) : Finset X :=
  (modularStageDigits o m hm (reduceModular m hm x)).val.support

def clippedCyclicTruncation {X : Type*} (o : X → ℕ) (ho : ∀ i, 0 < o i)
    (m : ℕ) (hm : 0 < m) (x : ModularCompletion (CyclicSum o)) : CyclicSum o :=
  selectedCyclicCoordinates o ho (visibleCyclicCoordinates o x m hm) x


theorem gcdOrders_dvd_original {X : Type*} (o : X → ℕ) (m : ℕ) (i : X) :
    gcdOrders o m i ∣ o i := Nat.gcd_dvd_right _ _

theorem gcdCyclicReduction_asDivMap {X : Type*} (o : X → ℕ) (m : ℕ) (a : CyclicSum o) :
    gcdCyclicReduction o m a = cyclicDivMap (o := o) (p := gcdOrders o m) (gcdOrders_dvd_original o m) a := by
  obtain ⟨c,rfl⟩ := cyclicPack_surjective o a
  rw [gcdCyclicReduction_pack,cyclicDivMap_pack]

theorem modularStageDigits_mk_value {X : Type*} (o : X → ℕ) (m : ℕ) (hm : 0 < m)
    (a : CyclicSum o) (i : X) :
    (modularStageDigits o m hm (quotientMod _ m a)).val i =
      (intCyclicZMod (gcdOrders o m i) (gcdCyclicReduction o m a i)).val := by
  unfold modularStageDigits
  rw [Equiv.trans_apply,digitEquiv_value]
  rfl

theorem clippedCyclicTruncation_rep {X : Type*} (o : X → ℕ) (ho : ∀ i, 0 < o i)
    (m : ℕ) (hm : 0 < m) (x : ModularCompletion (CyclicSum o)) :
    quotientMod _ m (clippedCyclicTruncation o ho m hm x) = reduceModular m hm x := by
  let S := visibleCyclicCoordinates o x m hm
  let N := max m (S.sup o)
  have hN : m ≤ N := Nat.le_max_left _ _
  obtain ⟨a,ha⟩ := quotientMod_surjective _ _ (x.val N)
  have ea : quotientMod _ m a = reduceModular m hm x := by
    rw [reduceModular_late m hm hN x,← ha,moduloReduction_quotient]
  apply (modularStageDigits o m hm).injective
  apply Subtype.ext
  ext i
  by_cases hi : i∈S
  · have hei : o i ≤ N := (Finset.le_sup hi).trans (Nat.le_max_right _ _)
    have hx : actualCoordinate o ho i x = a i := by
      rw [actualCoordinate_late o ho i N hei x,← ha,stageActualCoordinate_mk]
    have eqi : clippedCyclicTruncation o ho m hm x i = a i := by
      unfold clippedCyclicTruncation selectedCyclicCoordinates
      rwa [DFinsupp.mk_of_mem hi]
    rw [← ea,modularStageDigits_mk_value,modularStageDigits_mk_value,
      gcdCyclicReduction_asDivMap,gcdCyclicReduction_asDivMap,
      cyclicDivMap_apply,cyclicDivMap_apply,eqi]
  · have hiz := Finsupp.notMem_support_iff.mp hi
    rw [hiz]
    have h0 : clippedCyclicTruncation o ho m hm x i = 0 := by
      unfold clippedCyclicTruncation selectedCyclicCoordinates
      exact DFinsupp.mk_of_notMem hi
    rw [modularStageDigits_mk_value,gcdCyclicReduction_asDivMap,cyclicDivMap_apply,h0,map_zero,map_zero,
      ZMod.val_zero]


end
end InvariantsUniversality.BorelTensors

#print axioms InvariantsUniversality.BorelTensors.clippedCyclicTruncation_rep
