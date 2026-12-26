import HeadFairSide

open IU823
open ZFSet (pair)
open Function
open scoped Classical
noncomputable section
namespace InternalRHead
variable {M : IU823.U} {Z : IU823.TransitiveZF M} {α β γ : Type}
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
open InvariantsUniversality.Chapter8
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions (actualDegree ActualDegrees)
open IU1082 (nat)
variable {I : Type} {A : SortM Z I} {T : Box Z α} {x y : α → ℕ}
open Set MeasureTheory
open scoped ENNReal
open InvariantsUniversality.JPCube (fairHaar)
variable {S : Setoid (R M)} {hS : Internal Z S}
open InvariantsUniversality.JPCube (exists_prefix)

theorem depth_clopen {V : Set Tape} (h : IsClopen V) (d : ℕ) :
    ∃ k ≥ d, ∀ x ∈ V, ∀ y : Tape, (∀ i < k, y i = x i) → y ∈ V := by
  choose n _ hn using fun x : V => exists_prefix h.2 x.property d
  let C := fun x : V => PiNat.cylinder x.val (n x)
  have sub : V ⊆ ⋃ x, C x := fun x hx =>
    mem_iUnion.mpr ⟨⟨x,hx⟩,PiNat.mem_cylinder_iff.mpr fun _ _ => rfl⟩
  obtain ⟨F,hF⟩ := h.1.isCompact.elim_finite_subcover C
    (fun x => PiNat.isOpen_cylinder _ _ _) sub
  obtain ⟨k,hk⟩ := (F.finite_toSet.image n).bddAbove
  refine ⟨max k d,le_max_right _ _,fun x hx y hy => ?_⟩
  obtain ⟨u,hu⟩ := mem_iUnion.mp (hF hx)
  obtain ⟨uf,cu⟩ := mem_iUnion.mp hu
  apply hn u
  have le : n u ≤ max k d := (hk ⟨u,uf,rfl⟩).trans (le_max_left _ _)
  exact PiNat.mem_cylinder_iff.mpr fun i hi =>
    (hy i (hi.trans_le le)).trans (PiNat.mem_cylinder_iff.mp cu i hi)

def fixedWord (k : ℕ) (a : Fin k → Bool) := {x : Tape | ∀ j : Fin k, x j.val = a j}

theorem fixed_meas (k : ℕ) (a : Fin k → Bool) : MeasurableSet (fixedWord k a) := by
  have h : fixedWord k a = ⋂ j : Fin k, (fun x : Tape => x j.val) ⁻¹' {a j} := by
    ext x
    simp [fixedWord]
  rw [h]
  exact MeasurableSet.iInter fun j =>
    (continuous_apply j.val : Continuous (fun x : Tape => x j.val)).measurable
      (measurableSet_singleton _)

theorem ban_capacity {d l : ℕ} (F : Finset (Fin (d+l) → Bool))
    (h : fairHaar (⋃ a ∈ F, fixedWord (d+l) a) ≤ ((2 : ℝ≥0∞)^d)⁻¹) :
    F.card ≤ 2^l := by
  have disj : Set.PairwiseDisjoint (↑F : Set (Fin (d+l) → Bool)) (fixedWord (d+l)) := by
    intro a _ b _ ne
    exact disjoint_left.mpr fun _ ha hb => ne (funext fun j => (ha j).symm.trans (hb j))
  have c (a : Fin (d+l) → Bool) :
      fairHaar (fixedWord (d+l) a) = ((2 : ℝ≥0∞)^(d+l))⁻¹ :=
    ClassHitTests.originalFairPrefix844 _ a
  rw [measure_biUnion_finset disj (fun a _ => fixed_meas _ a)] at h
  simp only [c,Finset.sum_const,nsmul_eq_mul] at h
  have l' := mul_le_mul_left h ((2:ℝ≥0∞)^(d+l))
  rw [mul_assoc,ENNReal.inv_mul_cancel (by simp) (by finiteness),mul_one,
    pow_add,← mul_assoc,ENNReal.inv_mul_cancel (by simp) (by finiteness),one_mul] at l'
  exact_mod_cast l'

theorem mask_ban (d l : ℕ) (F : Finset (Fin (d+l) → Bool)) (h : F.card ≤ 2^l) :
    ∃ b, ∀ x ∈ ⋃ a ∈ F, fixedWord (d+l) a, banned d b x := by
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le (α:=↥F) (β:=Fin (2^l)) (by simpa using h)
  let entry := fun (a : ↥F) (i : ℕ) => if hi : i < d+l then a.val ⟨i,hi⟩ else false
  let table : ℕ → ℕ → Bool := Function.extend (fun a => (g a).val) entry (fun _ _ => false)
  let bits : Tape := fun k => if k.unpair.2 = 0 then true else table k.unpair.1 (k.unpair.2-1)
  obtain ⟨b,hb⟩ := mask bits (Nat.pair (2^l) (d+l+1))
  refine ⟨Nat.pair l b,fun x hx => ?_⟩
  obtain ⟨a,ha⟩ := mem_iUnion.mp hx
  obtain ⟨af,t⟩ := mem_iUnion.mp ha
  let u : ↥F := ⟨a,af⟩
  let j := (g u).val
  have lt : j < 2^l := (g u).isLt
  have w (i : ℕ) (hi : i < d+l+1) :
      b.testBit (Nat.pair j i) = bits (Nat.pair j i) :=
    hb _ ((Nat.pair_lt_pair_left i lt).trans (Nat.pair_lt_pair_right _ hi))
  simp only [banned,Nat.unpair_pair]
  refine ⟨j,lt,by rw [w _ (by omega)]; simp [bits],fun i hi => ?_⟩
  have inj : Injective (fun a => (g a).val) := Fin.val_injective.comp g.injective
  have e : table j = entry u := inj.extend_apply entry _ u
  rw [word,Nat.unpair_pair,w _ (by omega)]
  simp only [bits,Nat.unpair_pair,Nat.add_one_ne_zero,Nat.add_sub_cancel,e,
    entry,dite_eq_left hi]
  exact t ⟨i,hi⟩

theorem clopen_bannable {V : Set Tape} (h : IsClopen V) (d : ℕ)
    (cost : fairHaar V ≤ ((2 : ℝ≥0∞)^d)⁻¹) :
    ∃ b, ∀ x ∈ V, banned d b x := by
  obtain ⟨k,hk,t⟩ := depth_clopen h d
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hk
  let F := Finset.univ.filter (fun a => fixedWord (d+l) a ⊆ V)
  have eq : V = ⋃ a ∈ F, fixedWord (d+l) a := by
    ext x
    simp only [mem_iUnion,F,Finset.mem_filter,Finset.mem_univ,true_and,exists_prop]
    constructor
    · intro hx
      exact ⟨fun j => x j.val,fun y hy => t x hx y fun i hi => hy ⟨i,hi⟩,fun _ => rfl⟩
    · exact fun ⟨_,u,r⟩ => u r
  rw [eq] at cost ⊢
  exact mask_ban d l F (ban_capacity F cost)

end InternalRHead
