import IUGameBasic
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Data.Nat.Pairing

/-! A labelled version of the graph G₀. At level n the only permitted
flip has one specified prefix. Every cylinder has a subcylinder where an
edge of any prescribed label is available. -/
namespace IUA11.Shift
open Game Set Filter
open scoped Classical
noncomputable section
abbrev I := Fin 3
def toggle (n : ℕ) (x : X) : X := fun j => if j = n then !(x j) else x j

theorem toggle_apply (n : ℕ) (x : X) : toggle n x n ≠ x n := by simp [toggle]
theorem toggle_other {j n : ℕ} (hn : j ≠ n) (x : X) : toggle n x j = x j :=
  ite_eq_right hn
@[simp] theorem toggle_twice (n : ℕ) (x : X) : toggle n (toggle n x) = x := by
  funext j
  by_cases h : j = n <;> simp [toggle,h]

theorem toggle_ne (n : ℕ) (x : X) : toggle n x ≠ x :=
  fun h => toggle_apply n x (congrFun h n)

theorem toggle_inj (x : X) {m n : ℕ} (h : toggle m x = toggle n x) : m = n := by
  by_contra he
  exact toggle_apply m x ((congrFun h m).trans (toggle_other he x))

theorem toggle_cont (n : ℕ) : Continuous (toggle n) := by
  refine continuous_pi fun j => ?_
  by_cases he : j = n
  · simp only [toggle,he,↓reduceIte]
    exact (continuous_of_discreteTopology (f := Bool.not)).comp (continuous_apply n)
  · simp only [toggle,ite_eq_right he]
    exact continuous_apply j

theorem toggle_res (n : ℕ) {P : X → Prop} (h : ∀ᶠ x in residual X, P x) :
    ∀ᶠ x in residual X, P (toggle n x) := by
  obtain ⟨s,hs,hg,hd⟩ := (mem_residual (X := X)).mp h
  exact mem_residual.mpr ⟨toggle n ⁻¹' s,preimage_mono hs,hg.preimage (toggle_cont n),
    hd.preimage (IsOpenMap.of_inverse (toggle_cont n) (toggle_twice n) (toggle_twice n))⟩

private def index := (exists_surjective_nat (I × List Bool)).choose
def label (n : ℕ) : I := (index n.unpair.2).1
def seed (n : ℕ) : X := fun j => ((index n.unpair.2).2[j]?).getD false
def Ready (x : X) (i : I) (n : ℕ) :=
  label n = i ∧ x ∈ PiNat.cylinder (seed n) n

theorem ready_sub (x : X) (k : ℕ) (i : I) :
    ∃ n, label n = i ∧ PiNat.cylinder (seed n) n ⊆ PiNat.cylinder x k := by
  obtain ⟨j,hj⟩ := (show Function.Surjective index from
    (exists_surjective_nat (I × List Bool)).choose_spec) (i,past x k)
  refine ⟨Nat.pair k j,by simp [label,hj],?_⟩
  intro y hy
  refine PiNat.mem_cylinder_iff.mpr fun l hl => ?_
  rw [PiNat.mem_cylinder_iff.mp hy l (hl.trans_le (Nat.left_le_pair _ _))]
  simp only [seed,Nat.unpair_pair,hj,List.getElem?_eq_getElem
    (show l < (List.ofFn fun i : Fin k => x i.val).length by simpa),past,List.getElem_ofFn]
  rfl

theorem ready_meas (i : I) (n : ℕ) : MeasurableSet {x | Ready x i n} := by
  by_cases h : label n = i
  · simpa only [Ready,h,true_and,ofPred_mem_eq] using
      (PiNat.isOpen_cylinder (fun _ => Bool) (seed n) n).measurableSet
  · simp [Ready,h]

theorem ready_res (i : I) : ∀ᶠ x in residual X, ∃ n, Ready x i n := by
  apply residual_of_prefix
  intro x k
  obtain ⟨n,h,hs⟩ := ready_sub x k i
  exact ⟨seed n,hs (PiNat.self_mem_cylinder _ _),n,fun _ hz => ⟨n,h,hz⟩⟩

def moves (x : X) (js : List ℕ) : X := js.foldl (fun y j => toggle j y) x

def Rich (x : X) := ∀ l : List ℕ, ∀ i, ∃ n, Ready (moves x l) i n
theorem rich_res : ∀ᶠ x in residual X, Rich x := by
  unfold Rich
  refine eventually_countable_forall.mpr fun l => eventually_countable_forall.mpr fun i => ?_
  induction l with
  | nil => exact ready_res i
  | cons j js ih => exact toggle_res j ih

theorem Rich.toggle {x : X} (h : Rich x) (j : ℕ) : Rich (Shift.toggle j x) :=
  fun l => h (j :: l)

/-- Fallback to the least eligible level makes every move in the game total. -/
def idx (x : X) (i : I) (n : ℕ) : ℕ :=
  if Ready x i n then n else if h : ∃ k, Ready x i k then Nat.find h else 0

theorem idx_ready {x : X} (hx : Rich x) (i : I) (n : ℕ) : Ready x i (idx x i n) := by
  have h : ∃ k, Ready x i k := hx [] i
  unfold idx
  split
  · assumption
  · exact Nat.find_spec h

theorem idx_meas (i : I) (n : ℕ) : Measurable (fun x => idx x i n) := by
  have hx : MeasurableSet {x | ∃ k, Ready x i k} := by
    rw [ofPred_exists]
    exact MeasurableSet.iUnion (ready_meas i)
  have hm : Measurable (fun x : {x | ∃ k, Ready x i k} => Nat.find x.property) :=
    measurable_find (fun x : {x | ∃ k, Ready x i k} => x.property)
      (fun k => (ready_meas i k).preimage measurable_subtype_coe)
  unfold idx
  refine Measurable.ite (ready_meas i n) measurable_const ?_
  exact Measurable.dite hm (g := fun _ => 0) measurable_const hx

def step (x : X) (i : I) (n : ℕ) := toggle (idx x i n) x
def Along (i : I) (x y : X) := ∃ n, Ready x i n ∧ toggle n x = y
theorem step_meas (i : I) : Measurable (fun p : X × ℕ => step p.1 i p.2) := by
  apply measurable_from_prod_countable_left
  intro n
  exact (measurable_from_prod_countable_right (f := fun p : ℕ × X => toggle p.1 p.2)
    (fun j => (toggle_cont j).measurable)).comp ((idx_meas i n).prodMk measurable_id)

theorem step_edge {x : X} (h : Rich x) (i : I) (n : ℕ) : Along i x (step x i n) :=
  ⟨_,idx_ready h i n,rfl⟩
theorem step_rich {x : X} (h : Rich x) (i : I) (n : ℕ) : Rich (step x i n) :=
  h.toggle _

theorem Along.symm {i : I} {x y : X} (h : Along i x y) : Along i y x := by
  obtain ⟨n,⟨hn,hr⟩,rfl⟩ := h
  refine ⟨n,⟨hn,PiNat.mem_cylinder_iff.mpr fun j hj => ?_⟩,toggle_twice _ _⟩
  exact (toggle_other hj.ne _).trans (PiNat.mem_cylinder_iff.mp hr j hj)

theorem Along.chosen {i : I} {x y : X} (h : Along i x y) : ∃ n, step x i n = y := by
  obtain ⟨n,hn,rfl⟩ := h
  exact ⟨n,by rw [step,idx,ite_eq_left hn]⟩

theorem Along.ne {i : I} {x y : X} (h : Along i x y) : x ≠ y := by
  obtain ⟨n,_,rfl⟩ := h
  exact (toggle_ne _ _).symm

theorem Along.unique {i j : I} {x y : X} (h : Along i x y) (k : Along j x y) : i = j := by
  obtain ⟨n,hn,rfl⟩ := h
  obtain ⟨m,hm,he⟩ := k
  exact hn.1.symm.trans ((congrArg label (toggle_inj _ he).symm).trans hm.1)

end
end IUA11.Shift
