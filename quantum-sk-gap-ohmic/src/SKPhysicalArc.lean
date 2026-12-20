module
public import SKCountIntegral

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ}

open Matrix

def Outside (I : Set ℝ) (a b : ℝ) := ∀ t ∈ Ioo a b, t ∉ I

def PhysicalArc (β : ℝ) (I : Set ℝ) (ℓ : ℝ) : Prop :=
  MeasurableSet I ∧ ∃ a b, 0 ≤ a ∧ a ≤ b ∧ b ≤ β ∧
    ((ℓ = b-a ∧ Outside I 0 a ∧ Ioo a b ⊆ I ∧ Outside I b β) ∨
     (ℓ = β-(b-a) ∧ Ioo 0 a ⊆ I ∧ Outside I a b ∧ Ioo b β ⊆ I))

variable {a b β Γ ℓ : ℝ} {I : Set ℝ}
theorem arc_length (h : PhysicalArc β I ℓ) : 0 ≤ ℓ ∧ ℓ ≤ β := by
  rcases h.2 with ⟨a,b,ha,e,hb,h|h⟩ <;> constructor <;> linarith [h.1]

theorem direct_arc (ha : 0 ≤ a) (e : a ≤ b) (hb : b ≤ β)
    (me : MeasurableSet I) (l : Ioo a b ⊆ I) (r : I ⊆ Icc a b) :
    PhysicalArc β I (b-a) :=
  ⟨me,a,b,ha,e,hb,Or.inl ⟨rfl,fun _ hu ht => not_lt.mpr (r ht).1 hu.2,l,
    fun _ hu ht => not_lt.mpr (r ht).2 hu.1⟩⟩

theorem wrapped_arc (ha : 0 ≤ a) (e : a ≤ b) (hb : b ≤ β)
    (me : MeasurableSet I) (l : Ioo 0 a ∪ Ioo b β ⊆ I) (r : I ⊆ Icc 0 a ∪ Icc b β) :
    PhysicalArc β I (β-(b-a)) := by
  refine ⟨me,a,b,ha,e,hb,Or.inr ⟨rfl,fun _ h => l (.inl h),?_,fun _ h => l (.inr h)⟩⟩
  intro t ht h
  exact (r h).elim (fun p => not_lt.mpr p.2 ht.1) (fun p => not_lt.mpr p.1 ht.2)

def arcSet (β a ℓ : ℝ) :=
  if a+ℓ ≤ β then Ioc a (a+ℓ) else Ioc a β ∪ Ioc 0 (a+ℓ-β)

theorem arc_start (ha : a ∈ Icc 0 β) (hl : ℓ ∈ Icc 0 β) :
    PhysicalArc β (arcSet β a ℓ) ℓ := by
  unfold arcSet
  split
  next h =>
    simpa using direct_arc ha.1 (le_add_of_nonneg_right hl.1) h measurableSet_Ioc
      Ioo_subset_Ioc_self Ioc_subset_Icc_self
  next h =>
    have e := wrapped_arc (show 0 ≤ a+ℓ-β by linarith) (show a+ℓ-β ≤ a by linarith [hl.2]) ha.2
      (I := Ioc a β ∪ Ioc 0 (a+ℓ-β)) (measurableSet_Ioc.union measurableSet_Ioc)
      (fun _ m => m.elim (fun p => .inr (Ioo_subset_Ioc_self p))
        (fun p => .inl (Ioo_subset_Ioc_self p)))
      (fun _ m => m.elim (fun p => .inr (Ioc_subset_Icc_self p))
        (fun p => .inl (Ioc_subset_Icc_self p)))
    rwa [show β-(a-(a+ℓ-β)) = ℓ by ring] at e

theorem flat_out (W : Window) (Γ : ℝ) (h : Outside W.I a b) : Flat Γ W a b Γ := by
  intro t ht
  rw [factor,if_neg (h t ht),mul_one]

theorem flat_in (W : Window) (Γ : ℝ) (h : Ioo a b ⊆ W.I) :
    Flat Γ W a b (Γ * Real.exp W.u) := by
  intro t ht
  rw [factor,if_pos (h ht)]

def arcTrace (d : Cube n → ℝ) (β ℓ l m : ℝ) :=
  trace (energyExp (ham d l) (-((β-ℓ:ℝ):ℂ)) * energyExp (ham d m) (-(ℓ:ℂ)))

theorem count_trace (d : Cube n → ℝ) (hg : 0 ≤ Γ) (W : Window) {l m : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (ht : b ≤ β)
    (f : Flat Γ W 0 a l) (g : Flat Γ W a b m) (h : Flat Γ W b β l) :
    Integrable (mg W) (gibbsLoops d Γ β) ∧
    (↑(∫ p, mg W p ∂gibbsLoops d Γ β):ℂ) = arcTrace d β (b-a) l m / partition (basis d Γ) β := by
  have q := count_start d hg W ha hab ht f g h
  have hi (x : Cube n) := (q x).1
  rw [gibbsLoops,loopMass,Measure.sum_fintype]
  refine ⟨(integrable_finsetSum_measure.mpr (fun i _ => hi i)).smul_measure ENNReal.ofReal_ne_top,?_⟩
  rw [integral_smul_measure,integral_finsetSum_measure (fun x _ => hi x),
    ENNReal.toReal_ofReal (inv_nonneg.mpr (partition_pos _ _).le),smul_eq_mul,
    Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_sum,div_eq_inv_mul,arcTrace,←tri_trace]
  exact congrArg (_ * ·) (sum_congr rfl (fun x _ => (q x).2))

theorem interval_mgf (d : Cube n → ℝ) (hg : 0 ≤ Γ) (h : PhysicalArc β I ℓ) (u : ℝ) :
    Integrable (fun p => Real.exp (u * Jumps I p)) (gibbsLoops d Γ β) ∧
    (↑(∫ p, Real.exp (u * Jumps I p) ∂gibbsLoops d Γ β):ℂ) =
      arcTrace d β ℓ Γ (Γ * Real.exp u) / partition (basis d Γ) β := by
  let W : Window := ⟨I,h.1,u⟩
  rcases h.2 with ⟨a,b,ha,e,hb,r|r⟩
  · rw [r.1]
    exact count_trace d hg W ha e hb (flat_out W _ r.2.1) (flat_in W _ r.2.2.1) (flat_out W _ r.2.2.2)
  · rw [r.1,arcTrace,sub_sub_cancel,trace_mul_comm]
    exact count_trace d hg W ha e hb (flat_in W _ r.2.1) (flat_out W _ r.2.2.1) (flat_in W _ r.2.2.2)

-- REPORTS
end SK
end
end
#check SK.arc_length
#print axioms SK.arc_length
#check SK.direct_arc
#print axioms SK.direct_arc
#check SK.wrapped_arc
#print axioms SK.wrapped_arc
#check SK.arc_start
#print axioms SK.arc_start
#check SK.flat_out
#print axioms SK.flat_out
#check SK.flat_in
#print axioms SK.flat_in
#check SK.count_trace
#print axioms SK.count_trace
#check SK.interval_mgf
#print axioms SK.interval_mgf
