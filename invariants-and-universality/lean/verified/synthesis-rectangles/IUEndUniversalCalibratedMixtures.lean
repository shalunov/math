import IUEndExactControlledHaar

open Set Function MeasureTheory Topology
open scoped Classical Topology ENNReal
namespace InvariantsUniversality.Chapter18
open InvariantsUniversality.Transport.SimultaneousImprovement
noncomputable section

/-- A physical read either erases (left branch) or returns the displayed
Cantor label (right branch), exactly as in the calibrated test. -/
def endUniversal_labelHit {Ω : Type*} (read : Ω→Unit⊕FairTape) (B : Set FairTape) : Set Ω :=
  read ⁻¹' ((Sum.inr : FairTape→Unit⊕FairTape) '' B)

theorem endUniversal_labelHit_measurable {Ω : Type*} [MeasurableSpace Ω]
    (read : Ω→Unit⊕FairTape) (mr : Measurable read) (B : Set FairTape) (mB : MeasurableSet B) :
    MeasurableSet (endUniversal_labelHit read B) := by
  apply mr
  change MeasurableSet ((Sum.inl : Unit→Unit⊕FairTape) ⁻¹' ((Sum.inr : FairTape→Unit⊕FairTape) '' B)) ∧
    MeasurableSet ((Sum.inr : FairTape→Unit⊕FairTape) ⁻¹' ((Sum.inr : FairTape→Unit⊕FairTape) '' B))
  constructor
  · convert MeasurableSet.empty using 1
    ext p
    simp
  · convert mB using 1
    ext p
    simp

theorem endUniversal_labelHit_mono {Ω : Type*}
    (read : Ω→Unit⊕FairTape) {B C : Set FairTape} (h : B⊆C) :
    endUniversal_labelHit read B⊆endUniversal_labelHit read C :=
  preimage_mono (image_mono h)

theorem endUniversal_labelHit_disjoint {Ω : Type*}
    (read : Ω→Unit⊕FairTape) {B C : Set FairTape} (h : Disjoint B C) :
    Disjoint (endUniversal_labelHit read B) (endUniversal_labelHit read C) := by
  refine Set.disjoint_left.2 fun p hp hq=>?_
  obtain ⟨b,hb,eqb⟩ := hp
  obtain ⟨c,hc,eqc⟩ := hq
  exact Set.disjoint_left.1 h hb ((Sum.inr.inj (eqb.trans eqc.symm)).symm ▸ hc)

theorem endUniversal_single_calibrated_score {Ω : Type*} [MeasurableSpace Ω]
    (read : Ω→Unit⊕FairTape) (mr : Measurable read)
    (μ : Measure Ω) (q : ℝ≥0∞) (qfin : q≠∞)
    (B : Set FairTape) (t : FairTape)
    (cap : μ (endUniversal_labelHit read Set.univ)≤q)
    (sat : μ (endUniversal_labelHit read {t})=q) :
    μ (endUniversal_labelHit read B)=(if t∈B then q else 0) := by
  by_cases ht : t∈B
  · simp only [ht,ite_true]
    exact le_antisymm ((measure_mono (endUniversal_labelHit_mono read (subset_univ B))).trans cap)
      (sat ▸ measure_mono (endUniversal_labelHit_mono read (singleton_subset_iff.2 ht)))
  · simp only [ht,ite_false]
    have dj : Disjoint (endUniversal_labelHit read B) (endUniversal_labelHit read {t}) :=
      endUniversal_labelHit_disjoint read (Set.disjoint_left.2 (fun x hx hy=>ht ((mem_singleton_iff.mp hy) ▸ hx)))
    have hm := measure_union (μ:=μ) dj (endUniversal_labelHit_measurable read mr _ (MeasurableSet.singleton t))
    have u : μ (endUniversal_labelHit read B ∪ endUniversal_labelHit read {t})≤q :=
      (measure_mono (union_subset (endUniversal_labelHit_mono read (subset_univ B))
        (endUniversal_labelHit_mono read (subset_univ {t})))).trans cap
    rw [hm,sat] at u
    have u' : μ (endUniversal_labelHit read B)+q≤0+q := by simpa only [zero_add] using u
    exact le_antisymm ((ENNReal.add_le_add_iff_right qfin).1 u') zero_le

/-- The exact common score of a countable mixture of calibrated label
laws, simultaneously for every measurable set of labels. Arbitrary
joint Borel reward families can subsequently use these same cuts. -/
theorem endUniversal_calibratedCountableMixture {Ω : Type*} [MeasurableSpace Ω]
    (read : Ω→Unit⊕FairTape) (mr : Measurable read) (Q : Set (Measure Ω)) (q : ℝ≥0∞) (qfin : q≠∞)
    (closed : ∀ (w : ℕ→ℝ≥0∞) (p : ℕ→Measure Ω),(∑' n,w n)=1 →
      (∀ n,p n∈Q) → (Measure.sum (fun n=>w n • p n))∈Q)
    (cap : ∀ p∈Q,p (endUniversal_labelHit read Set.univ)≤q)
    (sat : ∀ t,∃ p∈Q,p (endUniversal_labelHit read {t})=q)
    (w : ℕ→ℝ≥0∞) (hw : (∑' n,w n)=1) (label : ℕ→FairTape) :
    ∃ μ∈Q,∀ B : Set FairTape,MeasurableSet B →
      μ (endUniversal_labelHit read B)=(∑' n,if label n∈B then w n else 0)*q := by
  choose p hp hsat using fun n=>sat (label n)
  refine ⟨Measure.sum (fun n=>w n • p n),closed w p hw hp,fun B mB=>?_⟩
  rw [Measure.sum_apply _ (endUniversal_labelHit_measurable read mr B mB),← ENNReal.tsum_mul_right]
  have eq (n : ℕ) :
      (w n • p n) (endUniversal_labelHit read B)=(if label n∈B then w n else 0)*q := by
    rw [Measure.smul_apply,smul_eq_mul,endUniversal_single_calibrated_score read mr (p n) q qfin
      B (label n) (cap _ (hp n)) (hsat n)]
    split_ifs <;> simp
  simp only [eq]


abbrev EndUniversalBitWord := Σ n : ℕ,Fin n→Bool

def endUniversal_wordBranch (w : EndUniversalBitWord) : FairTape :=
  fun n=>if h : n<w.1 then w.2 ⟨n,h⟩ else false

def endUniversal_wordSeq : ℕ→EndUniversalBitWord :=
  (exists_surjective_nat EndUniversalBitWord).choose

theorem endUniversal_wordSeq_surjective : Surjective endUniversal_wordSeq :=
  (exists_surjective_nat EndUniversalBitWord).choose_spec

def endUniversal_denseWords (n : ℕ) : FairTape := endUniversal_wordBranch (endUniversal_wordSeq n)

theorem endUniversal_denseWords_prefix (k : ℕ) (b : FairTape) :
    ∃ n,∀ j<k,endUniversal_denseWords n j=b j := by
  obtain ⟨n,hn⟩ := endUniversal_wordSeq_surjective ⟨k,fun i=>b i⟩
  refine ⟨n,fun j hj=>?_⟩
  unfold endUniversal_denseWords
  rw [hn]
  simp [endUniversal_wordBranch,hj]

def endUniversal_denseWeight (n : ℕ) : ℝ≥0∞ := (2⁻¹)^(n+1)

theorem endUniversal_denseWeight_eq (n : ℕ) :
    endUniversal_denseWeight n=((2^(n+1) : ℕ) : ℝ≥0∞)⁻¹ := by
  simp only [endUniversal_denseWeight,Nat.cast_pow,Nat.cast_ofNat,ENNReal.inv_pow]

theorem endUniversal_denseWeight_sum : (∑' n,endUniversal_denseWeight n)=1 := by
  simp only [endUniversal_denseWeight,ENNReal.tsum_geometric_add_one,ENNReal.one_sub_inv_two,inv_inv]
  exact ENNReal.inv_mul_cancel (by norm_num) ENNReal.ofNat_ne_top

theorem endUniversal_denseWeight_pos (n : ℕ) : 0<endUniversal_denseWeight n := by
  rw [endUniversal_denseWeight_eq]
  exact ENNReal.inv_pos.2 (ENNReal.natCast_ne_top _)

/-- Finite prefix cells all receive some uniform positive mass from one
countably supported prior. The particular dyadic exponent may depend
on k, so this does not need a fixed numerical convention for enumerating
words. The schedule waits beyond all cuts with smaller finite cap. -/
theorem endUniversal_denseWeight_prefixBound (k : ℕ) :
    ∃ M : ℕ,0<M ∧ ∀ b : FairTape,
      ((M : ℝ≥0∞)⁻¹) ≤ ∑' n,if (∀ j<k,endUniversal_denseWords n j=b j)
        then endUniversal_denseWeight n else 0 := by
  classical
  let ext (s : Fin k→Bool) : FairTape := fun j=>if h : j<k then s ⟨j,h⟩ else false
  choose m hm using fun s : Fin k→Bool=>endUniversal_denseWords_prefix k (ext s)
  let M := Finset.univ.sup (fun s : Fin k→Bool=>2^(m s+1))
  have Mp : 0 < M := (show 0<2^(m (fun _=>false)+1) by positivity).trans_le
    (Finset.le_sup (f:=fun s : Fin k→Bool=>2^(m s+1)) (Finset.mem_univ (fun _=>false)))
  refine ⟨M,Mp,fun b=>?_⟩
  let s : Fin k→Bool := fun j=>b j
  have hs : ∀ j<k,endUniversal_denseWords (m s) j=b j := by
    intro j hj
    simpa only [ext,dite_eq_left hj,s] using hm s j hj
  have hk : (2^(m s+1) : ℕ)≤M :=
    Finset.le_sup (f:=fun s : Fin k→Bool=>2^(m s+1)) (Finset.mem_univ s)
  calc
    ((M : ℝ≥0∞)⁻¹) ≤ endUniversal_denseWeight (m s) := by
      rw [endUniversal_denseWeight_eq]
      exact ENNReal.inv_le_inv.mpr (Nat.cast_le.2 hk)
    _ = (if (∀ j<k,endUniversal_denseWords (m s) j=b j) then endUniversal_denseWeight (m s) else 0) :=
      (ite_eq_left hs).symm
    _ ≤ ∑' n,if (∀ j<k,endUniversal_denseWords n j=b j) then endUniversal_denseWeight n else 0 :=
      ENNReal.le_tsum (f:=fun n=>if (∀ j<k,endUniversal_denseWords n j=b j) then endUniversal_denseWeight n else 0) (m s)

#print axioms endUniversal_denseWeight_prefixBound

#print axioms endUniversal_calibratedCountableMixture
end
end InvariantsUniversality.Chapter18
