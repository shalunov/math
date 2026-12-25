import Matched
import Mathlib.ModelTheory.Encoding
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! The original comparison tree as a Borel function of two interpretation tables. -/

namespace SingleRows
open FirstOrder
open scoped Classical

variable {L : Language.{0,0}} {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Product coordinates for all symbols, including constants and nullary predicates. -/
abbrev Table (L : Language.{0,0}) :=
  ((k : ℕ) → L.Functions k → (Fin k → ℕ) → ℕ) ×
  ((k : ℕ) → L.Relations k → (Fin k → ℕ) → Prop)

def tables (L : Language.{0,0}) : L.Structure ℕ ≃ Table L where
  toFun A := (fun k => @Language.Structure.funMap L ℕ A k, fun _ => rel A)
  invFun c := ⟨fun {k} => c.1 k, fun {k} => c.2 k⟩
  left_inv _ := rfl
  right_inv _ := rfl

def Reading (M : X → L.Structure ℕ) : Prop := Measurable (tables L ∘ M)

variable {M N : X → L.Structure ℕ}

theorem Reading.comp (m : Reading M) {f : Y → X} (hf : Measurable f) :
    Reading (M ∘ f) := (show Measurable (tables L ∘ M) from m).comp hf

theorem read_table {c : X → Table L} (hc : Measurable c) :
    Reading ((tables L).symm ∘ c) := hc

/-- A countable product coordinate can itself be chosen measurably. -/
private theorem varying {I Z : Type*} [MeasurableSpace I] [Countable I]
    [MeasurableSingletonClass I] [MeasurableSpace Z] {f : X → I → Z}
    (h : Measurable f) {g : X → I} (hg : Measurable g) :
    Measurable fun x => f x (g x) := by
  have hf : Measurable fun p : X × I => f p.1 p.2 :=
    measurable_from_prod_countable_left fun i => (measurable_pi_apply i).comp h
  exact hf.comp (measurable_id.prodMk hg)

theorem Reading.term (m : Reading M) {k : ℕ} (u : Fin k → ℕ) (t : L.Term (Fin k)) :
    Measurable fun x => eval (M x) u t := by
  induction t with
  | var => exact measurable_const
  | @func n f ts ih =>
    have h : Measurable (tables L ∘ M) := m
    exact varying ((measurable_pi_apply f).comp ((measurable_pi_apply n).comp h.fst))
      (measurable_pi_iff.mpr ih)

theorem Reading.relation (m : Reading M) {k n : ℕ} (u : Fin k → ℕ)
    (r : L.Relations n) (t : Fin n → L.Term (Fin k)) :
    Measurable fun x => rel (M x) r (eval (M x) u ∘ t) := by
  have h : Measurable (tables L ∘ M) := m
  exact varying ((measurable_pi_apply r).comp ((measurable_pi_apply n).comp h.snd))
    (measurable_pi_iff.mpr fun i => m.term u (t i))

/-- Both coordinates are recorded since even the empty node may be absent. -/
noncomputable def treeCode (A B : L.Structure ℕ) : (Node → Bool) × (Node → Node → Bool) :=
  (fun s => if Legal A B s then true else false, fun t s => if Child A B t s then true else false)

@[simp]
theorem treeCode_node (A B : L.Structure ℕ) (s : Node) :
    (treeCode A B).1 s = true ↔ Legal A B s := by simp [treeCode]

@[simp]
theorem treeCode_edge (A B : L.Structure ℕ) (t s : Node) :
    (treeCode A B).2 t s = true ↔ Child A B t s := by simp [treeCode]

variable [∀ k, Countable (L.Functions k)] [∀ k, Countable (L.Relations k)]

theorem table_standard (L : Language.{0,0}) [∀ k, Countable (L.Functions k)]
    [∀ k, Countable (L.Relations k)] : StandardBorelSpace (Table L) := by infer_instance

theorem atomic_borel (m : Reading M) (n : Reading N) (s : Node) :
    MeasurableSet {x | Atomic (M x) (N x) s} := by
  unfold Atomic
  refine measurableSet_setOfPred.mpr (.forall fun k => .forall fun u => .forall fun v =>
    .imp measurable_const (.and (.forall fun t => .forall fun w => ?_)
      (.forall fun _ => .forall fun r => .forall fun t => ?_)))
  · exact ((m.term u t).eq (m.term u w)).iff ((n.term v t).eq (n.term v w))
  · exact (m.relation u r t).iff (n.relation v r t)

theorem legal_borel (m : Reading M) (n : Reading N) (s : Node) :
    MeasurableSet {x | Legal (M x) (N x) s} :=
  (MeasurableSet.const (Schedule s)).inter (atomic_borel m n s)

theorem child_borel (m : Reading M) (n : Reading N) (t s : Node) :
    MeasurableSet {x | Child (M x) (N x) t s} :=
  (legal_borel m n t).inter (MeasurableSet.const (∃ x y, t = (x, y) :: s))

theorem treeCode_measurable (m : Reading M) (n : Reading N) :
    Measurable fun x => treeCode (M x) (N x) :=
  Measurable.prodMk
    (measurable_pi_iff.mpr fun s => Measurable.ite (legal_borel m n s)
      measurable_const measurable_const)
    (measurable_pi_iff.mpr fun t => measurable_pi_iff.mpr fun s =>
      Measurable.ite (child_borel m n t s) measurable_const measurable_const)

theorem tables_tree_borel :
    Measurable fun p : Table L × Table L =>
      treeCode ((tables L).symm p.1) ((tables L).symm p.2) :=
  treeCode_measurable (read_table measurable_fst) (read_table measurable_snd)

end SingleRows
