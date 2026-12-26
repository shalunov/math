import IUYuOrbitFinish

open Set MeasureTheory
open scoped ENNReal
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape Word tapePrefix prefix_length rawCylinder)
open InvariantsUniversality.Chapter8.ClassHitTests (ClopenCode originalFairPrefix844)
open InvariantsUniversality.Chapter8.DegreeObstructions (tapeNat tapeOracle ActualTuringLe)
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.InvariantChoice.RelativeRandomness

namespace InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
noncomputable section
open scoped Classical

open InvariantsUniversality.Chapter8.ClassHitTests (rawCylinder_at)
universe u
variable {X : Type u} [MeasurableSpace X]

/-- A negative code is a sequence of rectangles with measurable bases and
    open vertical sides. Their union removes exactly the unwanted points. -/
def Field (K : Set (X × Tape)) : Prop :=
  ∃ (A : ℕ → Set X) (V : ℕ → Set Tape), (∀ n, MeasurableSet (A n)) ∧ (∀ n, IsOpen (V n)) ∧
    ∀ x y, (x,y) ∉ K ↔ ∃ n, x ∈ A n ∧ y ∈ V n

variable {K L : Set (X × Tape)}
theorem Field.meas (hk : Field K) : MeasurableSet K := by
  obtain ⟨A,V,ma,mv,h⟩ := hk
  have he : Kᶜ = ⋃ n, A n ×ˢ V n := by
    ext ⟨x,y⟩
    simp only [mem_compl_iff,mem_iUnion,mem_prod,h]
  exact MeasurableSet.of_compl (he.symm ▸ MeasurableSet.iUnion
    (fun n => (ma n).prod (mv n).measurableSet) : MeasurableSet Kᶜ)

theorem Field.union (hk : Field K) (hl : Field L) : Field (K ∪ L) := by
  obtain ⟨A,V,ma,mv,h⟩ := hk
  obtain ⟨B,W,mb,mw,g⟩ := hl
  refine ⟨fun n => A n.unpair.1 ∩ B n.unpair.2,fun n => V n.unpair.1 ∩ W n.unpair.2,
    fun _ => (ma _).inter (mb _),fun _ => (mv _).inter (mw _),fun x y => ?_⟩
  rw [mem_union,not_or,h,g]
  constructor
  · rintro ⟨⟨i,hi,hv⟩,⟨j,hj,hw⟩⟩
    exact ⟨Nat.pair i j,by simpa only [Nat.unpair_pair, mem_inter_iff] using And.intro hi hj,
      by simpa only [Nat.unpair_pair, mem_inter_iff] using And.intro hv hw⟩
  · rintro ⟨n,⟨hi,hj⟩,hv,hw⟩
    exact ⟨⟨_,hi,hv⟩,_,hj,hw⟩

theorem Field.interSeq {C : ℕ → Set (X × Tape)} (hc : ∀ n, Field (C n)) :
    Field (⋂ n, C n) := by
  choose A V ma mv h using hc
  refine ⟨fun n => A n.unpair.1 n.unpair.2,fun n => V n.unpair.1 n.unpair.2,
    fun _ => ma _ _,fun _ => mv _ _,fun x y => ?_⟩
  simp only [mem_iInter,not_forall,h]
  constructor
  · rintro ⟨i,j,hj⟩
    exact ⟨Nat.pair i j,by simpa only [Nat.unpair_pair] using hj⟩
  · rintro ⟨n,hn⟩
    exact ⟨_,_,hn⟩

theorem Field.initial {C : ℕ → Set (X × Tape)} (hc : ∀ n, Field (C n)) (n : ℕ) :
    Field (accumulate C n) := by
  induction n with
  | zero =>
    have he : accumulate C 0 = C 0 := by ext; simp [accumulate]
    rw [he]
    exact hc _
  | succ n ih => rw [accumulate_succ]; exact ih.union (hc _)

theorem Field.selectRow {C : ℕ → Set (X × Tape)} (hc : ∀ n, Field (C n)) {r : X → ℕ}
    (hr : Measurable r) : Field {p : X × Tape | p ∈ C (r p.1)} := by
  choose A V ma mv h using hc
  refine ⟨fun n => (r ⁻¹' {n.unpair.1}) ∩ A n.unpair.1 n.unpair.2,
    fun n => V n.unpair.1 n.unpair.2,fun _ =>
      ((measurableSet_singleton _).preimage hr).inter (ma _ _),fun _ => mv _ _,fun x y => ?_⟩
  simp only [mem_ofPred_eq,h,mem_inter_iff,mem_preimage,mem_singleton_iff]
  constructor
  · rintro ⟨i,hi,hv⟩
    exact ⟨Nat.pair (r x) i,by simp [hi,hv]⟩
  · rintro ⟨n,⟨he,ha⟩,hv⟩
    rw [he]
    exact ⟨_,ha,hv⟩

theorem Field.asTree (hk : Field K) :
    ∃ h : X → Tape, Measurable h ∧ ∀ x, treeBody (h x) = Prod.mk x ⁻¹' K := by
  obtain ⟨A,V,ma,mv,h⟩ := hk
  let reject (k : ℕ) := ⋃ (w : Word) (n : ℕ),
    (if Encodable.encode w = k ∧ rawCylinder w ⊆ V n then A n else ∅)
  have mr (k) : MeasurableSet (reject k) := by
    apply MeasurableSet.iUnion
    intro w
    apply MeasurableSet.iUnion
    intro n
    split
    · exact ma _
    exact MeasurableSet.empty
  let code := fun x : X => fun k : ℕ => decide (x ∉ reject k)
  refine ⟨code,measurable_pi_iff.mpr fun k => ?_,fun x => ?_⟩
  · apply measurable_to_countable'
    intro b
    change MeasurableSet {x | code x k = b}
    cases b
    · simpa [code] using mr k
    · simpa only [code,decide_eq_true_eq,Set.compl_def] using (mr k).compl
  · ext y
    change (∀ n, code x (Encodable.encode (tapePrefix y n)) = true) ↔ (x,y) ∈ K
    simp only [code,decide_eq_true_eq]
    constructor
    · intro good
      by_contra bad
      obtain ⟨j,hj,hy⟩ := (h x y).mp bad
      obtain ⟨n,_,hn⟩ := InvariantsUniversality.JPCube.exists_prefix (mv j) hy 0
      apply good n
      apply mem_iUnion.mpr
      refine ⟨tapePrefix y n,mem_iUnion.mpr ⟨j,?_⟩⟩
      rw [ite_eq_left ⟨rfl,by rwa [rawCylinder_at]⟩]
      exact hj
    · intro hy n r
      obtain ⟨w,hw⟩ := mem_iUnion.mp r
      obtain ⟨j,hj⟩ := mem_iUnion.mp hw
      split at hj
      · rename_i cond
        have eq := Encodable.encode_injective cond.1
        exact (h x y).mpr ⟨j,hj,cond.2 (by simp [eq,rawCylinder])⟩ hy
      exact hj

end
end InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
