import IUCantorHaarCylinderSamplingStock
import Mathlib.Data.Nat.Pairing

namespace InvariantsUniversality.Chapter4.Eggleston
open Set Filter Topology MeasureTheory MeasurableSpace ProbabilityTheory Function
open JPCube (fairHaar)
open scoped Classical Topology ProbabilityTheory ENNReal
noncomputable section

def cantorBlockWord (m l : ℕ) (x : Cantor) : BinaryWord l :=
  fun i=>x (m+i.val)

def cantorBlockCell (m l : ℕ) (w : BinaryWord l) : Set Cantor :=
  {x | cantorBlockWord m l x=w}

theorem cantorBlockWord_continuous (m l : ℕ) : Continuous (cantorBlockWord m l) :=
  continuous_pi fun i=>continuous_apply (m+i.val)

theorem cantorBlockCell_isClopen (m l : ℕ) (w : BinaryWord l) :
    IsClopen (cantorBlockCell m l w) :=
  ⟨isClosed_singleton.preimage (cantorBlockWord_continuous m l),
    (isOpen_discrete {w}).preimage (cantorBlockWord_continuous m l)⟩

private theorem cantorBlockCell_shift (m l : ℕ) (v w : BinaryWord l) :
    fairHaar (cantorBlockCell m l v)=fairHaar (cantorBlockCell m l w) := by
  let t : Cantor := fun i =>
    if h : m ≤ i ∧ i < m+l then
      cantorBitXor (v ⟨i-m,by omega⟩) (w ⟨i-m,by omega⟩)
    else false
  have hBit : ∀ a b c : Bool, cantorBitXor (cantorBitXor a b) c=b ↔ c=a := by decide
  have tw (i : Fin l) : t (m+i.val)=cantorBitXor (v i) (w i) := by
    have h : m≤m+i.val ∧ m+i.val<m+l := ⟨Nat.le_add_right _ _,Nat.add_lt_add_left i.isLt _⟩
    simp [t,h]
  have eq : cantorXorShift t ⁻¹' cantorBlockCell m l w=cantorBlockCell m l v := by
    ext x
    change cantorBlockWord m l (cantorXorShift t x)=w ↔ cantorBlockWord m l x=v
    constructor
    · intro h
      funext i
      have e := congrFun h i
      change cantorBitXor (t (m+i.val)) (x (m+i.val))=w i at e
      rw [tw i] at e
      exact (hBit _ _ _).mp e
    · intro h
      funext i
      change cantorBitXor (t (m+i.val)) (x (m+i.val))=w i
      rw [tw i]
      exact (hBit _ _ _).mpr (congrFun h i)
  rw [←eq,←Measure.map_apply (measurable_cantorXorShift t) (cantorBlockCell_isClopen m l w).2.measurableSet]
  exact congrArg (fun μ : Measure Cantor=>μ (cantorBlockCell m l w)) (JPCube.fairHaar_translate t)

theorem cantorBlockCell_mass (m l : ℕ) (w : BinaryWord l) :
    fairHaar (cantorBlockCell m l w)=((2 : ℝ≥0∞)⁻¹)^l := by
  let c := cantorBlockCell m l
  have cover : ⋃ v,c v=univ := by
    ext x
    exact ⟨fun _=>mem_univ _,fun _=>mem_iUnion.mpr ⟨cantorBlockWord m l x,rfl⟩⟩
  have dis : Pairwise (Disjoint on c) := by
    intro v u h
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact h (hx.symm.trans hy)
  have e (v : BinaryWord l) : fairHaar (c v)=fairHaar (c w) := cantorBlockCell_shift m l v w
  have sum := measure_iUnion (μ:=fairHaar) dis (fun w=>(cantorBlockCell_isClopen m l w).2.measurableSet)
  simp only [cover,measure_univ,e,tsum_fintype,Finset.sum_const,nsmul_eq_mul,Finset.card_univ] at sum
  have hcard : (Fintype.card (BinaryWord l) : ℝ≥0∞) = (2:ℝ≥0∞)^l := by
    simp
  rw [hcard] at sum
  have hn : (2:ℝ≥0∞)^l≠0 := pow_ne_zero _ (by norm_num)
  have ht : (2:ℝ≥0∞)^l≠∞ := ENNReal.pow_ne_top (by norm_num)
  rw [←ENNReal.inv_pow]
  apply (ENNReal.mul_right_inj hn ht).mp
  rw [ENNReal.mul_inv_cancel hn ht]
  exact sum.symm

theorem cantorPrefixCell_exact_mass (l : ℕ) (x : Cantor) :
    fairHaar (PiNat.cylinder x l)=((2 : ℝ≥0∞)⁻¹)^l := by
  rw [←cantorBlockCell_mass 0 l (cantorPrefix l x)]
  congr 1
  ext f
  rw [PiNat.mem_cylinder_iff]
  change (∀ i<l, f i=x i) ↔ (fun i : Fin l=>f (0+i.val))=cantorPrefix l x
  exact ⟨fun h=>funext fun i=>by simpa [cantorPrefix] using h i i.isLt,
    fun h i hi=>by simpa [cantorPrefix] using (congrFun h ⟨i,hi⟩ : _)⟩

def boundaryBlockStart : ℕ→ℕ
  | 0 => 0
  | n+1 => boundaryBlockStart n+(boundaryBlockStart n+n+3)

def boundaryBlockLength (n : ℕ) : ℕ := boundaryBlockStart n+n+3

theorem boundaryBlockStart_succ (n : ℕ) :
    boundaryBlockStart (n+1)=boundaryBlockStart n+boundaryBlockLength n := rfl

theorem boundaryBlockLength_pos (n : ℕ) : 0<boundaryBlockLength n := by
  unfold boundaryBlockLength
  omega

theorem boundaryBlockStart_strict : StrictMono boundaryBlockStart :=
  strictMono_nat_of_lt_succ fun n=>by
    rw [boundaryBlockStart_succ]
    exact Nat.lt_add_of_pos_right (boundaryBlockLength_pos n)

theorem le_boundaryBlockStart (n : ℕ) : n≤boundaryBlockStart n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => exact ih.trans_lt (boundaryBlockStart_strict (Nat.lt_succ_self n)) |> Nat.succ_le_of_lt

def boundaryBlockLabel (j : ℕ) : ℕ := (Nat.unpair j).1

theorem boundaryBlockLabel_occurs_above (k n : ℕ) : ∃ j≥n,boundaryBlockLabel j=k :=
  ⟨Nat.pair k n,Nat.right_le_pair _ _,by simp [boundaryBlockLabel]⟩

def boundarySentinel (n : ℕ) (b : Bool) : Set Cantor :=
  cantorBlockCell (boundaryBlockStart n) (boundaryBlockLength n) (fun _=>b)

theorem boundarySentinel_isClopen (n : ℕ) (b : Bool) : IsClopen (boundarySentinel n b) :=
  cantorBlockCell_isClopen .. 

theorem boundarySentinel_exact_mass (n : ℕ) (b : Bool) :
    fairHaar (boundarySentinel n b)=((2 : ℝ≥0∞)⁻¹)^(boundaryBlockLength n) :=
  cantorBlockCell_mass .. 

theorem boundarySentinels_disjoint (n : ℕ) (b : Bool) :
    Disjoint (boundarySentinel n b) (boundarySentinel n (!b)) := by
  refine Set.disjoint_left.mpr fun x h h' => ?_
  have e : b=(!b) := congrFun (h.symm.trans h') ⟨0,boundaryBlockLength_pos n⟩
  cases b <;> cases e

#print axioms cantorBlockCell_mass
#print axioms boundarySentinels_disjoint

end
end InvariantsUniversality.Chapter4.Eggleston
