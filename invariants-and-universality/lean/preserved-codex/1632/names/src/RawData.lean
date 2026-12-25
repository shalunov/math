import RawFamily
import ReflectionApplication

/-! §16.3.2. Read one arbitrary well-founded name for an L-structure.
Finite tuples use nested ordered pairs with terminator ∅. -/
noncomputable section
namespace IU1632.Raw
open EastonBV EastonBV.Name FirstOrder FirstOrder.Language
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {L : Language.{u,u}} {p c : B}

def tuple : ∀ {n : ℕ}, (Fin n → Name B) → Name B
  | 0, _ => empty
  | n+1, x => pair (x 0) (tuple (n := n) (fun i => x i.succ))

theorem tuple_congr {n : ℕ} (x y : Fin n → Name B) (h : ∀ i, c ≤ beq (x i) (y i)) :
    c ≤ beq (tuple x) (tuple y) := by
  induction n with
  | zero => change c ≤ beq (empty : Name B) empty; rw [beq_refl]; exact le_top
  | succ n ih => exact pair_congr (h 0) (ih _ _ fun i => h i.succ)

theorem substitute {x y A : Name B} (h : c ≤ beq x y) (hx : c ≤ mem x A) :
    c ≤ mem y A := (le_inf h hx).trans (mem_congr_item _ _ _)

theorem same {x : Name B} : c ≤ beq x x := by rw [beq_refl]; exact le_top

theorem flip {x y : Name B} (h : c ≤ beq x y) : c ≤ beq y x :=
  h.trans_eq (beq_symm _ _)

theorem chain {x y z : Name B} (h : c ≤ beq x y) (k : c ≤ beq y z) : c ≤ beq x z :=
  (le_inf h k).trans (beq_trans _ _ _)

structure Components (L : Language.{u,u}) (B : Type u) [CompleteBooleanAlgebra B] where
  A : Name B
  relations : ∀ {n}, L.Relations n → Name B
  functions : ∀ {n}, L.Functions n → Name B

abbrev Keys (L : Language.{u,u}) :=
  Option ((Σ n, L.Functions n) ⊕ (Σ n, L.Relations n))

def decode (L : Language.{u,u}) (s : Name B) : Components L B where
  A := read s (none : Keys L)
  relations := fun {n} r => read s (some (.inr ⟨n,r⟩) : Keys L)
  functions := fun {n} f => read s (some (.inl ⟨n,f⟩) : Keys L)

namespace Components
variable (S : Components L B)

def rel {n} (r : L.Relations n) (x : Fin n → Name B) : B :=
  mem (tuple x) (S.relations r)

def graph {n} (f : L.Functions n) (x : Fin n → Name B) (y : Name B) : B :=
  mem (pair (tuple x) y) (S.functions f)

/-- Boolean value of totality and single-valuedness on the named domain.
As for bankFunctionTruth, only the restriction to the specified sets matters. -/
def lawful : B :=
  ⨅ n, ⨅ f : L.Functions n, ⨅ x : Fin n → Name B, (⨅ i, mem (x i) S.A) ⇨
    ((⨆ y, mem y S.A ⊓ S.graph f x y) ⊓
      ⨅ y, ⨅ z, ((mem y S.A ⊓ S.graph f x y) ⊓ (mem z S.A ⊓ S.graph f x z)) ⇨ beq y z)

theorem graph_congr {n} (f : L.Functions n) {x y : Fin n → Name B} {z w : Name B}
    (h : ∀ i, c ≤ beq (x i) (y i)) (hz : c ≤ beq z w) (hx : c ≤ S.graph f x z) :
    c ≤ S.graph f y w :=
  substitute (pair_congr (tuple_congr x y h) hz) hx

theorem output_exists {n} (f : L.Functions n) (x : Fin n → Name B) :
    ∃ y, mem y S.A ⊓ S.graph f x y = ⨆ z, mem z S.A ⊓ S.graph f x z := by
  apply Raw.maximum
  intro y z
  refine le_inf (substitute inf_le_left (inf_le_right.trans inf_le_left)) ?_
  exact S.graph_congr f (x := x) (fun _ => same) inf_le_left
    (inf_le_right.trans inf_le_right)

def output {n} (f : L.Functions n) (x : Fin n → Name B) : Name B :=
  (S.output_exists f x).choose

theorem output_spec (hs : c ≤ S.lawful) {n} (f : L.Functions n) (x : Fin n → Name B)
    (hx : ∀ i, c ≤ mem (x i) S.A) :
    c ≤ mem (S.output f x) S.A ⊓ S.graph f x (S.output f x) := by
  simp only [lawful, le_iInf_iff, le_himp_iff, le_inf_iff] at hs
  rw [output, (S.output_exists f x).choose_spec]
  exact (le_inf le_rfl (le_iInf hx)).trans (hs n f x).1

theorem unique (hs : c ≤ S.lawful) {n} (f : L.Functions n) (x : Fin n → Name B)
    (hx : ∀ i, c ≤ mem (x i) S.A) {y z : Name B}
    (hy : c ≤ mem y S.A ⊓ S.graph f x y) (hz : c ≤ mem z S.A ⊓ S.graph f x z) :
    c ≤ beq y z := by
  simp only [lawful, le_iInf_iff, le_himp_iff, le_inf_iff] at hs
  exact (le_inf (le_inf le_rfl (le_iInf hx)) (le_inf hy hz)).trans ((hs n f x).2 y z)

variable {α : Type*}

def term (x : α → Name B) : L.Term α → Name B
  | .var i => x i
  | .func f t => S.output f (fun i => term x (t i))

def value (x : α → Name B) : ∀ {n}, L.BoundedFormula α n → (Fin n → Name B) → B
  | _, .falsum, _ => ⊥
  | _, .equal t s, v => beq (S.term (Sum.elim x v) t) (S.term (Sum.elim x v) s)
  | _, .rel r t, v => S.rel r (fun i => S.term (Sum.elim x v) (t i))
  | _, .imp φ ψ, v => (value x φ v)ᶜ ⊔ value x ψ v
  | _, .all φ, v => allNameAll S.A (fun z => value x φ (Fin.snoc v z))

def formula (φ : L.Formula α) (x : α → Name B) := S.value x φ default

def sentence (φ : L.Sentence) := S.formula φ default

end Components
end IU1632.Raw

#print axioms IU1632.Raw.Components.output_spec
#print axioms IU1632.Raw.Components.unique
