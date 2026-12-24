module
public import CyclicDigitOperationsExact
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public section
namespace InvariantsUniversality.BorelTensors
open scoped Classical DirectSum BigOperators LevelDivision.Code
open Function Set MeasureTheory
open Coordinates LevelDivision LevelDivision.Code IU.Root.Ch17.JointGroups
noncomputable section

theorem cyclicDivMap_pack {X : Type*} {o p : X → ℕ} (h : ∀ i, p i ∣ o i)
    (a : X →₀ ℤ) : cyclicDivMap h (cyclicPack o a) = cyclicPack p a :=
  cyclicAssemble_pack _ _ _

theorem gcdOrders_dvd {X : Type*} (o : X → ℕ) {m n : ℕ} (h : m ∣ n) (i : X) :
    gcdOrders o m i ∣ gcdOrders o n i :=
  Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans h) (Nat.gcd_dvd_right _ _)

theorem gcdCyclicQuotient_natural {X : Type*} (o : X → ℕ) {m n : ℕ} (h : m ∣ n)
    (x : Modulo (CyclicSum o) n) :
    gcdCyclicQuotientEquiv o m (moduloReduction _ h x) =
      cyclicDivMap (gcdOrders_dvd o h) (gcdCyclicQuotientEquiv o n x) := by
  obtain ⟨b,rfl⟩ := quotientMod_surjective _ n x
  obtain ⟨a,rfl⟩ := cyclicPack_surjective o b
  change gcdCyclicReduction o m (cyclicPack o a) =
    cyclicDivMap (gcdOrders_dvd o h) (gcdCyclicReduction o n (cyclicPack o a))
  rw [gcdCyclicReduction_pack,gcdCyclicReduction_pack,cyclicDivMap_pack]

theorem gcdOrders_pos {X : Type*} (o : X → ℕ) {m : ℕ} (hm : 0 < m) (i : X) :
    0 < gcdOrders o m i := Nat.gcd_pos_of_pos_left _ hm

def modularStageDigits {X : Type*} (o : X → ℕ) (m : ℕ) (hm : 0 < m) :
    Modulo (CyclicSum o) m ≃ cyclicDigits (gcdOrders o m) :=
  (gcdCyclicQuotientEquiv o m).toEquiv.trans (digitEquiv _ (gcdOrders_pos o hm))

def stageDigitReduce {X : Type*} (o : X → ℕ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (h : m ∣ n) (x : cyclicDigits (gcdOrders o n)) : cyclicDigits (gcdOrders o m) :=
  digitEquiv _ (gcdOrders_pos o hm)
    (cyclicDivMap (gcdOrders_dvd o h) ((digitEquiv _ (gcdOrders_pos o hn)).symm x))

theorem modularStageDigits_natural {X : Type*} (o : X → ℕ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (h : m ∣ n) (x : Modulo (CyclicSum o) n) :
    modularStageDigits o m hm (moduloReduction _ h x) =
      stageDigitReduce o hm hn h (modularStageDigits o n hn x) := by
  unfold modularStageDigits stageDigitReduce
  simp only [Equiv.trans_apply, AddEquiv.toEquiv_eq_coe, Equiv.symm_apply_apply,
    AddEquiv.coe_toEquiv, gcdCyclicQuotient_natural]

abbrev sequentialStageDigits {X : Type*} (o : X → ℕ) (n : ℕ) :=
  cyclicDigits (gcdOrders o (Nat.factorial n))

abbrev digitStageReduceSucc {X : Type*} (o : X → ℕ) (n : ℕ) :
    sequentialStageDigits o (n+1) → sequentialStageDigits o n :=
  stageDigitReduce o (Nat.factorial_pos n) (Nat.factorial_pos (n+1))
    (Nat.factorial_dvd_factorial (Nat.le_succ n))

def digitCompatible {X : Type*} (o : X → ℕ) : Set (∀ n : ℕ, sequentialStageDigits o n) :=
  {x | ∀ n, digitStageReduceSucc o n (x (n+1)) = x n}

theorem modular_consecutive {B : Type*} [AddCommGroup B]
    (z : ∀ n, Modulo B (Nat.factorial n))
    (h : ∀ n, moduloReduction B (Nat.factorial_dvd_factorial (Nat.le_succ n)) (z (n+1)) = z n) :
    z ∈ modularCompatible B := by
  intro a b hab
  induction b,hab using Nat.le_induction with
  | base =>
    obtain ⟨t,ht⟩ := quotientMod_surjective _ _ (z a)
    rw [← ht]
    rfl
  | succ b h' ih =>
    change moduloReduction B (Nat.factorial_dvd_factorial (Nat.le_succ_of_le h')) (z (b+1)) = z a
    rw [← ih,← h b]
    let h₁ := Nat.factorial_dvd_factorial h'
    let h₂ := Nat.factorial_dvd_factorial (Nat.le_succ b)
    exact (moduloReduction_chain (A := B) h₁ h₂ (z (b+1))).symm

def digitCompletionEquiv {X : Type*} (o : X → ℕ) :
    ModularCompletion (CyclicSum o) ≃ digitCompatible o where
  toFun x := ⟨fun n => modularStageDigits o _ (Nat.factorial_pos n) (x.val n),fun n => by
    change stageDigitReduce o (Nat.factorial_pos n) (Nat.factorial_pos (n+1)) _
      (modularStageDigits o _ _ (x.val (n+1))) = _
    rw [← modularStageDigits_natural,x.property n (n+1) (Nat.le_succ n)]⟩
  invFun y :=
    ⟨fun n => (modularStageDigits o _ (Nat.factorial_pos n)).symm (y.val n),
      modular_consecutive _ (fun n => by
        apply (modularStageDigits o _ (Nat.factorial_pos n)).injective
        rw [modularStageDigits_natural,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
        exact y.property n)⟩
  left_inv x := by
    apply Subtype.ext
    funext n
    exact Equiv.symm_apply_apply (modularStageDigits o _ (Nat.factorial_pos n)) _
  right_inv x := by
    apply Subtype.ext
    funext n
    exact Equiv.apply_symm_apply (modularStageDigits o _ (Nat.factorial_pos n)) _


section Borel
variable {X : Type*} [LinearOrder X] [Inhabited X] [MeasurableSpace X] [StandardBorelSpace X]

omit [LinearOrder X] [Inhabited X] [StandardBorelSpace X] in
theorem gcdOrders_measurable (o : X → ℕ) (ho : Measurable o) (m : ℕ) :
    Measurable (gcdOrders o m) := (measurable_of_countable (Nat.gcd m)).comp ho

theorem digitCompatible_measurable (hX : MeasurableSet {p : X×X | p.1<p.2}) (o : X → ℕ)
    (ho : Measurable o) : MeasurableSet (digitCompatible o) := by
  let : ∀ n, StandardBorelSpace (sequentialStageDigits o n) :=
    fun n => cyclicDigits_standardBorel hX _ (gcdOrders_pos o (Nat.factorial_pos n)) (gcdOrders_measurable o ho _)
  have : ∀ n, Measurable (digitStageReduceSucc o n) := fun _ =>
    cyclicDigitReduction_measurable hX _ _ (gcdOrders_measurable o ho _) _
  exact measurable_forall _ (fun n => measurableSet_eq_fun ((this n).comp (measurable_pi_apply (n+1)))
    (measurable_pi_apply n))

theorem digitCompatible_standardBorel (hX : MeasurableSet {p : X×X | p.1<p.2}) (o : X → ℕ)
    (ho : Measurable o) : StandardBorelSpace (digitCompatible o) := by
  let : ∀ n, StandardBorelSpace (sequentialStageDigits o n) :=
    fun n => cyclicDigits_standardBorel hX _ (gcdOrders_pos o (Nat.factorial_pos n)) (gcdOrders_measurable o ho _)
  exact (digitCompatible_measurable hX o ho).standardBorel

end Borel

end
end InvariantsUniversality.BorelTensors

#print axioms InvariantsUniversality.BorelTensors.digitCompletionEquiv
