import RR.Universal
open Set MeasureTheory
open scoped ENNReal Classical
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.InvariantChoice.RelativeRandomness
open RR.Enum RR.Transport
namespace RR.Universal
noncomputable section

def proj (c : ℕ) (X : Record) : Record := {i | Nat.pair c i ∈ X}
theorem proj_op (c : ℕ) : Operator (proj c) :=
  test_mem (f:=Nat.pair c) (fun _ => .pair (.const _) .id)
@[simp] theorem left (X Y : Record) : proj 0 (columns X Y) = X :=
  Set.ext fun i => col_zero _ _ i
@[simp] theorem right (X Y : Record) : proj 1 (columns X Y) = Y :=
  Set.ext fun i => col_one _ _ i

theorem columns_op {F G : Record → Record} (h : Operator F) (g : Operator G) :
    Operator (fun X => columns (F X) (G X)) := by
  have a : Test (fun X i => i ∈ F X) := h
  have b : Test (fun X i => i ∈ G X) := g
  exact ((test_check (fun _ => Check.eq .left (.const 0))).and (a.sub fun _ => .right)).or
    ((test_check (fun _ => Check.eq .left (.const 1))).and (b.sub fun _ => .right))

def pull (X : Record) := raw (columns (Cube.forward (proj 0 X)) (proj 1 X))

theorem pull_test : Test pull := Operator.comp (F:=fun Y => {k | raw Y k})
  (G:=fun X => columns (Cube.forward (proj 0 X)) (proj 1 X)) raw_test
  (columns_op (Cube.forward_op.comp (proj_op 0)) (proj_op 1))

def pairInput (A : Record) (p : Tape × Tape) := columns (columns A (graph p.1)) (graph p.2)
def joint (A : Record) (m : ℕ) := {p | pull (pairInput A p) m}

theorem pull_exact (a : Cube.Point) : ∀ᵐ r ∂fairHaar, ∀ s m,
    (r,s) ∈ joint (Cube.cuts a) m ↔ s ∈ level (Cube.name a r) m := by
  filter_upwards [Cube.forward_ae a] with r h
  intro s m
  simp only [joint,Set.mem_ofPred_eq,pull,pairInput,left,right,h,raw_exact]

theorem graph_open {T : Type} [TopologicalSpace T] {f : T → Tape} (h : Continuous f)
    (i : ℕ) : IsOpen {p | i ∈ graph (f p)} := by
  let D := {b : Bool | i.unpair.2 = b.toNat}
  exact (isOpen_discrete D).preimage ((continuous_apply _).comp h)

theorem cols_open {T : Type} [TopologicalSpace T] {F G : T → Record}
    (a : ∀ i, IsOpen {p | i ∈ F p}) (b : ∀ i, IsOpen {p | i ∈ G p})
    (k : ℕ) : IsOpen {p | k ∈ columns (F p) (G p)} := by
  by_cases c : k.unpair.1 = 0
  · simpa [columns,c] using a k.unpair.2
  by_cases d : k.unpair.1 = 1
  · simpa [columns,d] using b k.unpair.2
  simp [columns,c,d]

theorem joint_open (A : Record) (m : ℕ) : IsOpen (joint A m) := by
  have a (i : ℕ) : IsOpen {p : Tape × Tape | i ∈ A} := by
    by_cases h : i ∈ A <;> simp [h]
  have b (i : ℕ) : IsOpen {p | i ∈ pairInput A p} :=
    cols_open (T:=Tape × Tape) (F:=fun p => columns A (graph p.1)) (G:=fun p => graph p.2)
      (cols_open (T:=Tape × Tape) (F:=fun _ => A) (G:=fun p => graph p.1) a (graph_open (f:=fun p : Tape × Tape => p.1) continuous_fst))
      (graph_open (f:=fun p : Tape × Tape => p.2) continuous_snd) i
  rw [isOpen_iff_forall_mem_open]
  intro p hp
  obtain ⟨s,hs,v⟩ := pull_test.1 m (pairInput A p) hp
  refine ⟨⋂ i ∈ s, {q | i ∈ pairInput A q},?_,isOpen_biInter_finset (fun i _ => b i),?_⟩
  · intro q h
    exact v _ fun i hi => mem_iInter₂.mp h i hi
  exact mem_iInter₂.mpr fun _ hi => hs hi

theorem joint_mass (a : Cube.Point) (m : ℕ) :
    (fairHaar.prod fairHaar) (joint (Cube.cuts a) m) ≤ fairTestBudget m := by
  rw [Measure.prod_apply (joint_open _ _).measurableSet]
  refine (lintegral_mono_ae (g:=fun _ => fairTestBudget m) ?_).trans (by simp)
  filter_upwards [pull_exact a] with r h
  have e : Prod.mk r ⁻¹' joint (Cube.cuts a) m = level (Cube.name a r) m :=
    Set.ext fun s => h s m
  rw [e]
  exact level_mass _ _

theorem extract_if_avoid (a : Cube.Point) :
    ∀ᵐ r ∂fairHaar, ∀ s, (∃ m, (r,s) ∉ joint (Cube.cuts a) m) →
      MartinLofRelative (Cube.name a r) s := by
  filter_upwards [pull_exact a] with r h
  rintro s ⟨m,v⟩
  exact avoid (m:=m) fun u => v ((h s m).mpr u)

end
end RR.Universal
