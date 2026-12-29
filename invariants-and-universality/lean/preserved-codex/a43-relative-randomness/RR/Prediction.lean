import RR.Graph
import IUYuStageNames

open Set MeasureTheory Encodable
open scoped ENNReal
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape Word tapePrefix prefix_length rawCylinder)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.InvariantChoice.RelativeRandomness
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open RR.Enum
namespace RR.Prediction
noncomputable section
open scoped Classical
local notation "R" => ActualTotalRecursiveIn
variable {O : Set (ℕ →. ℕ)} {x z : Tape}

/-- A partial numerical program returning a prescribed answer precisely
on the domain of a positive witness test. -/
theorem guard {P : ℕ → Prop} (h : Semi O P) {a : ℕ → ℕ} (ha : R O a) :
    ∃ f : ℕ →. ℕ, Nat.RecursiveIn O f ∧ ∀ i v, v ∈ f i ↔ P i ∧ v = a i := by
  obtain ⟨T,d,e⟩ := h
  let g : ℕ →. ℕ := fun i => Nat.rfind fun j =>
    (fun v : ℕ => decide (v = 0)) <$> Part.some (flag (¬ T (Nat.pair i j).unpair.1
      (Nat.pair i j).unpair.2))
  have hg : Nat.RecursiveIn O g := .rfind d.not
  have u (i : ℕ) : (g i).Dom ↔ P i := by
    unfold g
    refine Iff.trans (Nat.rfind_dom (p:=fun j => (fun v : ℕ => decide (v = 0)) <$> Part.some (flag (¬ T (Nat.pair i j).unpair.1 (Nat.pair i j).unpair.2)))) ?_
    rw [e]
    simp [flag,Functor.map]
  refine ⟨_,Nat.RecursiveIn.comp Nat.RecursiveIn.left (.pair ha hg),fun i v => ?_⟩
  rw [← u]
  change v ∈ (Nat.pair <$> Part.some (a i) <*> g i).bind
    (fun n => Part.some n.unpair.1) ↔ _
  simp [Part.mem_bind_iff,Part.dom_iff_mem,Functor.map,Seq.seq]

def word (k m : ℕ) := tapePrefix m.testBit (k + 2)

def hits (P : ℕ → ℕ → Prop) (k : ℕ) : Set Tape :=
  {y | ∃ m, P k m ∧ y ∈ rawCylinder (word k m)}

theorem hits_mass {P : ℕ → ℕ → Prop}
    (unique : ∀ k a b, P k a → P k b → word k a = word k b) (k : ℕ) :
    fairHaar (hits P k) ≤ ((2 : ℝ≥0∞)⁻¹)^(k+2) := by
  by_cases h : ∃ m, P k m
  · obtain ⟨m,hm⟩ := h
    have hs : hits P k ⊆ rawCylinder (word k m) := by
      rintro y ⟨n,hn,hy⟩
      rwa [unique k m n hm hn]
    refine (measure_mono hs).trans (le_of_eq ?_)
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (by finiteness)).mp
    rw [← measureReal_def,word_mass,word,prefix_length]
    simp
  have he : hits P k = ∅ := Set.eq_empty_of_forall_notMem fun _ ⟨m,u,_⟩ => h ⟨m,u⟩
  simp [he]

theorem tail_mass {P : ℕ → ℕ → Prop}
    (unique : ∀ k a b, P k a → P k b → word k a = word k b) (l : ℕ) :
    fairHaar (⋃ j : ℕ, hits P (j+l)) ≤ fairTestBudget l := by
  refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum fun j =>
    hits_mass unique (j+l)).trans (le_of_eq ?_))
  simp_rw [Nat.add_assoc, pow_add _ _ (l+2)]
  rw [ENNReal.tsum_mul_right,ENNReal.tsum_geometric_two,
    show l+2=l+1+1 by omega,pow_succ',← mul_assoc,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  rfl

theorem prediction {P : ℕ → ℕ → Prop} (h : Semi (tapeOracle x) (fun n =>
      P n.unpair.1 n.unpair.2))
    (unique : ∀ k a b, P k a → P k b → word k a = word k b)
    (ml : MartinLofRelative x z) : ∃ l, ∀ k ≥ l, z ∉ hits P k := by
  let A (n : ℕ) := n.unpair.1 ≤ n.unpair.2.unpair.1 ∧
    P n.unpair.2.unpair.1 n.unpair.2.unpair.2
  have u : Semi (tapeOracle x) A :=
    (semi_check (Check.le .left (projL .right))).and (h.sub .right)
  let B (n : ℕ) := encode (word n.unpair.2.unpair.1 n.unpair.2.unpair.2)
  have v : R (tapeOracle x) B := prefix_r (projR .right) (.sum (projL .right) (.const 2))
  obtain ⟨f,hf,e⟩ := guard u v
  have he (l : ℕ) : oracleEnumeratedLevel f l = ⋃ j : ℕ, hits P (j+l) := by
    ext y
    simp only [oracleEnumeratedLevel,Set.mem_ofPred_eq,e,A,B,Nat.unpair_pair,
      encode_injective.eq_iff,Set.mem_iUnion]
    constructor
    · rintro ⟨i,w,⟨⟨le,t⟩,rfl⟩,hy⟩
      refine ⟨i.unpair.1-l,?_⟩
      rw [Nat.sub_add_cancel le]
      exact ⟨_,t,hy⟩
    rintro ⟨j,m,p,g⟩
    exact ⟨Nat.pair (j+l) m,word (j+l) m,by simp [p],g⟩
  obtain ⟨l,hl⟩ := ml f hf (fun n => he n ▸ tail_mass unique n)
  rw [he,Set.mem_iUnion,not_exists] at hl
  refine ⟨l,fun k hk => ?_⟩
  simpa [Nat.sub_add_cancel hk] using hl (k-l)

end
end RR.Prediction
