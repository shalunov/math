import ReflectionHost

/-! §16.3.2, lines 3206–3211. Read an operation from its Boolean graph
by taking a mixed output. A host can be supplied entirely by predicates
on names, without any given operation values. -/
noncomputable section
namespace IU1632
open FirstOrder FirstOrder.Language
universe u
variable {B K : Type u} [CompleteBooleanAlgebra B] {L : Language.{u,u}} {p : B}

/-- The Boolean formulation of equality, relations and total, single-valued
function graphs on a presentation with repetitions. All laws are local to p. -/
structure GraphName (L : Language.{u,u}) (p : B) where
  X : Type u
  E : Index B X → Index B X → B
  R : ∀ {n}, L.Relations n → (Fin n → Index B X) → B
  G : ∀ {n}, L.Functions n → (Fin n → Index B X) → Index B X → B
  indexEq : ∀ x y, x.agree y ⊓ p ≤ E x y
  sym : ∀ x y, E x y ⊓ p ≤ E y x
  tr : ∀ x y z {b : B}, b ≤ p → b ≤ E x y → b ≤ E y z → b ≤ E x z
  relEq : ∀ {n} (r : L.Relations n) x y {b : B}, b ≤ p →
    (∀ i, b ≤ E (x i) (y i)) → b ≤ R r x → b ≤ R r y
  graphEq : ∀ {n} (f : L.Functions n) x y v w {b : B}, b ≤ p →
    (∀ i, b ≤ E (x i) (y i)) → b ≤ E v w → b ≤ G f x v → b ≤ G f y w
  total : ∀ {n} (f : L.Functions n) x, p ≤ ⨆ y, G f x y
  functional : ∀ {n} (f : L.Functions n) x v w {b : B}, b ≤ p →
    b ≤ G f x v → b ≤ G f x w → b ≤ E v w

namespace GraphName
variable (A : GraphName L p)

def small (K : Type u) : Prop :=
  p ≤ ⨆ e : K → Index B A.X, ⨅ x, ⨆ i, A.E (e i) x

theorem inhabited [Nonempty K] (hp : ⊥ < p) (hs : A.small K) :
    Nonempty (Index B A.X) := by
  by_contra h
  exact hp.not_ge (hs.trans (iSup_le fun e => (h ⟨e (Classical.arbitrary K)⟩).elim))

private theorem same (x) {b : B} (h : b ≤ p) : b ≤ A.E x x := by
  have hx := A.indexEq x x
  rw [Index.agree_self, top_inf_eq] at hx
  exact h.trans hx

variable [Nonempty (Index B A.X)]

theorem chooseValue {n} (f : L.Functions n) (x : Fin n → Index B A.X) :
    ∃ y, p ≤ A.G f x y := by
  obtain ⟨y,hy⟩ := Index.maximum (fun z => p ⊓ A.G f x z) (by
    intro v w
    have hp : v.agree w ⊓ (p ⊓ A.G f x w) ≤ p := inf_le_right.trans inf_le_left
    exact le_inf hp (A.graphEq f x x w v hp (fun i => A.same (x i) hp)
      ((le_inf (inf_le_left.trans (Index.agree_symm v w).le) hp).trans (A.indexEq w v))
      (inf_le_right.trans inf_le_right)))
  rw [← inf_iSup_eq, inf_eq_left.mpr (A.total f x)] at hy
  exact ⟨y, hy.symm.le.trans inf_le_right⟩

def host : Host L p where
  X := A.X
  E := A.E
  R := A.R
  op := fun f x => (A.chooseValue f x).choose
  indexEq := A.indexEq
  sym := A.sym
  tr := A.tr
  relEq := A.relEq
  opEq := by
    intro n f x y b hb h
    exact A.functional f y _ _ hb
      (A.graphEq f x y _ _ hb h (A.same _ hb) (hb.trans (A.chooseValue f x).choose_spec))
      (hb.trans (A.chooseValue f y).choose_spec)

theorem host_small (hs : A.small K) : A.host.small K := by
  apply hs.trans
  exact iSup_mono fun e => iInf_mono fun x => iSup_mono fun i =>
    le_himp_iff.mpr inf_le_left

/-- Membership in U of the original graph value is precisely the graph
of the operation on classes. -/
theorem graph_ground (U : Ultra B) (hp : U.holds p) {n} (f : L.Functions n)
    (x : Fin n → Index B A.X) (y : Index B A.X) :
    Structure.funMap f (A.host.cls U ∘ x) = A.host.cls U y ↔ U.holds (A.G f x y) := by
  erw [A.host.op_ground U f x, A.host.cls_eq U _ y]
  have hv : p ≤ A.G f x (A.host.op f x) := (A.chooseValue f x).choose_spec
  constructor
  · intro h
    exact U.up (A.graphEq f x x _ _ inf_le_right (fun i => A.same _ inf_le_right)
      (le_himp_iff.mp le_rfl) (inf_le_right.trans hv)) (U.meet h hp)
  · intro h
    exact U.up (le_himp_iff.mpr
      (A.functional f x _ _ inf_le_right (inf_le_right.trans hv) inf_le_left)) h

end GraphName
end IU1632

#print axioms IU1632.GraphName.inhabited
#print axioms IU1632.GraphName.host_small
#print axioms IU1632.GraphName.graph_ground
