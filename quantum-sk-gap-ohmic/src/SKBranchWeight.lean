module
public import SKSelectedIdentification

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK


variable {n m k l : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X D : Kern}
variable {N : ℕ → ℕ} {v : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}

variable {A E : Set ReplicaTape} {i j e : ℕ} {B : Set ↥Band}
variable {x y : ReplicaTape} {q : ℝ}

variable {U V : Finset ℕ} {c d : ℝ}

variable {W : CovPanel m → ℝ} {μ : Measure (History n)} [IsProbabilityMeasure μ]
variable {ν : Measure (History 1)} [IsProbabilityMeasure ν] {ε t : ℝ}
variable {α : Measure ↥Band} {z : ↥Band} {r : ↥Band}

def meetClass (i : Fin m) (t : ℝ) (p : ReplicaPanel m) : Finset (Fin m) :=
  insert i (rowClass i {z | t ≤ z.val} p)

theorem meet_size (i : Fin m) (t : ℝ) (p : ReplicaPanel m) :
    (meetClass i t p).card = (rowClass i {z | t ≤ z.val} p).card + 1 :=
  Finset.card_insert_of_notMem (by simp [rowClass])

theorem meet_mem (i h : Fin m) (t : ℝ) (p : ReplicaPanel m) :
    h ∈ meetClass i t p ↔ h = i ∨ t ≤ (p (i,h)).val := by
  by_cases a : h = i <;> simp [meetClass,rowClass,a]

def newChild (A : Set (ReplicaPanel m)) (e : Fin m) (b t : ℝ) (I : Finset (Fin m)) :=
  joins m A e {z | b ≤ z.val} \ ⋃ i ∈ I, joins m A i {z | t ≤ z.val}

theorem branch_weight (hg : 0 ≤ Γ) (hb : 0 < β) (s : SelectedArray Γ β γ X N v ρ)
    (e : Fin m) {A : Set (ReplicaPanel m)} (a : MeasurableSet A)
    {b t : ℝ} (h : b ≤ t) (I : Finset (Fin m)) (c : Fin m → ℕ)
    (f : ∀ p ∈ A, (meetClass e b p).card = k)
    (g : ∀ p ∈ A, ∀ i ∈ I, (meetClass i t p).card = c i)
    (j : ∀ p ∈ A, ∀ i ∈ I, i ∈ meetClass e b p)
    (r : ∀ p ∈ A, ∀ i ∈ I, ∀ l ∈ I, i ≠ l → l ∉ meetClass i t p)
    (u : ∑ i ∈ I, c i = k) :
    m * ρ.toMeasure.real (newChild A e b t I) =
      (I.card * (overlapMarginal ρ).real {z | z.val < t} -
        (overlapMarginal ρ).real {z | z.val < b}) * ρ.toMeasure.real (firstPanel m ⁻¹' A) := by
  let P := joins m A e {z | b ≤ z.val}
  let C := fun i => joins m A i {z | t ≤ z.val}
  let F := fun i => C i ∩ ρ.toMeasure.support
  have ma (i) (_ : i ∈ I) : MeasurableSet (F i) :=
    (((first_panel_cont m).measurable a).inter
      (measurable_pi_apply (i.val,m) (measurableSet_le measurable_const measurable_subtype_coe))).inter
      Measure.isClosed_support.measurableSet
  have sa : (⋃ i ∈ I, F i) ⊆ P := by
    intro x q
    obtain ⟨i,v,⟨y,z⟩,hx⟩ := Set.mem_iUnion₂.mp q
    change t ≤ pairRead x i m at z
    refine ⟨y,?_⟩
    by_cases l : i = e
    · subst i;exact h.trans z
    have d : b ≤ pairRead x e i := ((meet_mem ..).mp (j _ y i v)).resolve_left l
    have w := selected_ultrametric hg hb s hx e.isLt.ne i.isLt.ne.symm
      (Fin.val_ne_of_ne (show e ≠ i from Ne.symm l))
    rw [support_symmetry s hx m i] at w
    exact (le_min d (h.trans z)).trans w
  have pa : Set.PairwiseDisjoint (↑I) F := by
    intro i v l q o
    apply Set.disjoint_left.mpr
    rintro x ⟨⟨y,z⟩,hx⟩ ⟨⟨_,z'⟩,_⟩
    exact r _ y i v l q o ((meet_mem ..).mpr (Or.inr ((le_min z z').trans
      (selected_ultrametric hg hb s hx (Fin.val_ne_of_ne o) l.isLt.ne i.isLt.ne))))
  have z : ρ.toMeasure.real (newChild A e b t I) =
      ρ.toMeasure.real (P \ ⋃ i ∈ I, F i) := by
    apply measureReal_congr
    filter_upwards [Measure.support_mem_ae] with x hx
    apply propext
    change x ∈ newChild A e b t I ↔ x ∈ P \ ⋃ i ∈ I, F i
    simp [newChild,P,F,C,hx]
  have w (i) (v : i ∈ I) :
      m * ρ.toMeasure.real (F i) =
        (c i - (overlapMarginal ρ).real {z | z.val < t}) * ρ.toMeasure.real (firstPanel m ⁻¹' A) := by
    have o : ρ.toMeasure.real (F i) = ρ.toMeasure.real (C i) := by
      apply measureReal_congr
      filter_upwards [Measure.support_mem_ae] with x hx
      apply propext
      change x ∈ F i ↔ x ∈ C i
      simp [F,hx]
    rw [o]
    exact cluster_weight hg hb s i a t (fun p l => (meet_size i t p).symm.trans (g _ l i v))
  have p : m * ρ.toMeasure.real P = _ :=
    cluster_weight hg hb s e a b (k:=k) (fun p l => (meet_size e b p).symm.trans (f _ l))
  rw [z,measureReal_sdiff sa (I.measurableSet_biUnion ma),measureReal_biUnion_finset pa ma,
    mul_sub,p,Finset.mul_sum,Finset.sum_congr rfl w,← Finset.sum_mul,
    Finset.sum_sub_distrib,← Nat.cast_sum,u,Finset.sum_const,nsmul_eq_mul]
  ring

-- REPORTS
end SK
end
end
#check SK.meet_size
#print axioms SK.meet_size
#check SK.meet_mem
#print axioms SK.meet_mem
#check SK.branch_weight
#print axioms SK.branch_weight
