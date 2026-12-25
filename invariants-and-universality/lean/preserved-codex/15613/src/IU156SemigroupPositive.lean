module
public import IU156WordReduction
public import UniformArrayCoreExact
public import Mathlib.Logic.Equiv.Basic

@[expose] public section
open scoped Cardinal Classical
universe u
namespace IU.Root.Ch17.JointGroups.Boundary
open IU.Root.Packing
noncomputable section

namespace SemigroupTests
variable {c : Cardinal.{u}}

/-- Read the two coordinates of the public array separately. The two maps
need not be injective. -/
theorem square_labels
    (hU : ∃ H : IU.Root.Packing.Array 2 c (Slot c),
      ∀ A : IU.Root.Packing.Array 2 c (Slot c), ArrayReceives A H) :
    ∃ D : Slot c → Slot c → Slot c, ∀ F : Slot c → Slot c → Slot c,
      ∃ r s : Slot c → Slot c, ∀ x y, D (r x) (s y) = F x y := by
  obtain ⟨H,hH⟩ := hU
  let pair (x y : Slot c) : Fin 2 → Slot c := Fin.cases x (fun _ => y)
  refine ⟨fun x y => H (pair x y), fun F => ?_⟩
  obtain ⟨l,hl⟩ := hH (fun a => F (a 0) (a 1))
  refine ⟨l 0,l 1,fun x y => ?_⟩
  have he : pair (l 0 x) (l 1 y) = fun i => l i (pair x y i) := by
    funext i
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl|rfl <;> rfl
  exact (congrArg H he).trans (hl (pair x y))

/-- A tag, a row and a column. -/
abbrev Label (c : Cardinal.{u}) := Slot c × Slot c × Slot c

variable (E : Set (Word × Word)) (z : Slot c) (D : Slot c → Slot c → Slot c)

/-- Zero out both directions of a bad pair and enforce the diagonal tests. -/
def read (p q : Label c) : Slot c :=
  if NullLaw.{u} E ∨ (p = q ∧ SquareLaw.{u} E) ∨
      (CommLaw.{u} E ∧ D p.2.1 q.2.2 ≠ D q.2.1 p.2.2)
  then z else D p.2.1 q.2.2

inductive Node (E : Set (Word × Word)) {c : Cardinal.{u}} (z : Slot c)
    (D : Slot c → Slot c → Slot c) where
  | ann (a : Slot c)
  | gen (p : Label c)

def nodeMul : Node E z D → Node E z D → Node E z D
  | .gen p, .gen q => .ann (read E z D p q)
  | _, _ => .ann z

instance : SemigroupWithZero (Node E z D) where
  zero := .ann z
  mul := nodeMul E z D
  zero_mul x := by cases x <;> rfl
  mul_zero x := by cases x <;> rfl
  mul_assoc x y w := by cases x <;> cases y <;> cases w <;> rfl

theorem node_nil (x y w : Node E z D) : x * y * w = 0 := by
  cases x <;> cases y <;> cases w <;> rfl

theorem node_tests (h : ¬TrivialLaw.{u} E) : Tests E (Node E z D) where
  trivial ht := (h ht).elim
  null hn x y := by
    cases x <;> cases y <;> try rfl
    rename_i p q
    change Node.ann (read E z D p q) = (Node.ann z : Node E z D)
    simp [read,hn]
  square hs x := by
    cases x
    · rfl
    · rename_i p
      change Node.ann (read E z D p p) = (Node.ann z : Node E z D)
      simp [read,hs]
  comm hc x y := by
    cases x <;> cases y <;> try rfl
    rename_i p q
    change Node.ann (read E z D p q) = (Node.ann (read E z D q p) : Node E z D)
    by_cases he : D p.2.1 q.2.2 = D q.2.1 p.2.2
    · simp only [read,he,eq_comm (a := q) (b := p)]
    · simp [read,hc,he,Ne.symm he]

theorem node_card (hc : ℵ₀ ≤ c) : Cardinal.mk (Node E z D) ≤ c := by
  let enc : Node E z D → Slot c ⊕ Label c
    | .ann x => .inl x
    | .gen p => .inr p
  have hinj : Function.Injective enc := by
    intro x y he
    cases x <;> cases y <;> simp_all only [enc, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq]
  have hs : Cardinal.mk (Slot c) ≤ c := (Cardinal.mk_ord_toType _).le
  refine (Cardinal.mk_le_of_injective hinj).trans ?_
  rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
  exact (add_le_add hs (slot_card_pair hc hs (slot_card_pair hc hs hs))).trans_eq
    (Cardinal.add_eq_self hc)

variable {E z D}
variable {S : Type u} [SemigroupWithZero S]

/-- No repair changes an entry on the guest's rectangle. -/
theorem read_guest (hS : Models E S) (e : S ↪ Slot c) (he : e 0 = z)
    (g : S ↪ Label c) (hg : ∀ x y, D (g x).2.1 (g y).2.2 = e (x * y)) (x y : S) :
    read E z D (g x) (g y) = e (x * y) := by
  unfold read
  split
  · next h =>
      rcases h with hn | ⟨hxy, hs⟩ | ⟨hc, hne⟩
      · rw [hn S hS x y, he]
      · rw [g.injective hxy, hs S hS y, he]
      · exact (hne (by rw [hg,hg,hc S hS x y])).elim
  · exact hg x y

/-- The product layer S² contains zero and annihilates the entire guest. -/
def InSquare (x : S) : Prop := ∃ a b : S, a * b = x

theorem square_zero : InSquare (0 : S) := ⟨0,0,zero_mul _⟩

theorem node_receives (hS : Models E S) (hnil : ∀ x y z : S, x * y * z = 0)
    (e : S ↪ Slot c) (he : e 0 = z) (g : S ↪ Label c)
    (hg : ∀ x y, D (g x).2.1 (g y).2.2 = e (x * y)) :
    ∃ f : S ↪ Node E z D, f 0 = 0 ∧ ∀ x y, f (x * y) = f x * f y := by
  let f (x : S) : Node E z D := if InSquare x then .ann (e x) else .gen (g x)
  have hinj : Function.Injective f := by
    intro x y hf
    unfold f at hf
    split at hf <;> split at hf
    · exact e.injective (Node.ann.inj hf)
    · contradiction
    · contradiction
    · exact g.injective (Node.gen.inj hf)
  refine ⟨⟨f,hinj⟩, ?_, ?_⟩
  · change f 0 = .ann z
    simp [f,square_zero,he]
  · intro x y
    change f (x * y) = f x * f y
    have hxy : InSquare (x * y) := ⟨x,y,rfl⟩
    unfold f
    rw [ite_eq_left hxy]
    by_cases hx : InSquare x
    · rw [ite_eq_left hx]
      obtain ⟨a,b,rfl⟩ := hx
      rw [hnil,he]
      split <;> rfl
    · rw [ite_eq_right hx]
      by_cases hy : InSquare y
      · rw [ite_eq_left hy]
        obtain ⟨a,b,rfl⟩ := hy
        rw [← mul_assoc,hnil,he]
        rfl
      · rw [ite_eq_right hy,← read_guest hS e he g hg x y]
        rfl

theorem receive_from_table (hS : Models E S) (hnil : ∀ x y z : S, x * y * z = 0)
    (hsize : Cardinal.mk S ≤ c) (hD : ∀ F : Slot c → Slot c → Slot c,
      ∃ r s : Slot c → Slot c, ∀ x y, D (r x) (s y) = F x y) :
    ∃ f : S ↪ Node E z D, f 0 = 0 ∧ ∀ x y, f (x * y) = f x * f y := by
  let t := toOrdinalSlots hsize
  let e := t.trans (Equiv.swap (t 0) z).toEmbedding
  have he : e 0 = z := Equiv.swap_apply_left _ _
  let d := Function.invFun e
  have hd (x : S) : d (e x) = x := Function.leftInverse_invFun e.injective x
  obtain ⟨r,s,h⟩ := hD (fun i j => e (d i * d j))
  let g : S ↪ Label c := ⟨fun x => (e x,r (e x),s (e x)),
    fun _ _ heq => e.injective (congrArg Prod.fst heq)⟩
  apply node_receives hS hnil e he g
  intro x y
  change D (r (e x)) (s (e y)) = e (x * y)
  rw [h,hd,hd]

end SemigroupTests
open SemigroupTests

/-- Theorem 15.6.1, positive semigroup-with-zero row (p. 298). The proof
uses only the infinitude and square table parts of the printed hypotheses. -/
theorem semigroup_positive {c : Cardinal.{u}} (hc : ℵ₀ ≤ c)
    (hU : ∃ H : IU.Root.Packing.Array 2 c (Slot c),
      ∀ A : IU.Root.Packing.Array 2 c (Slot c), ArrayReceives A H)
    (E : Set (Word × Word))
    (hnil : ∀ (S : Type u) [SemigroupWithZero S], Models E S → ∀ x y z : S, x * y * z = 0) :
    ∃ (T : Type u) (inst : SemigroupWithZero T), letI := inst
      Cardinal.mk T ≤ c ∧ Models E T ∧ ∀ (S : Type u) [SemigroupWithZero S],
        Cardinal.mk S ≤ c → Models E S → ∃ f : S ↪ T, f 0 = 0 ∧ ∀ x y, f (x * y) = f x * f y := by
  by_cases ht : TrivialLaw.{u} E
  · let inst : SemigroupWithZero PUnit.{u+1} :=
      { zero := PUnit.unit
        mul := fun _ _ => PUnit.unit
        mul_assoc := fun _ _ _ => rfl
        zero_mul := fun _ => rfl
        mul_zero := fun _ => rfl }
    refine ⟨PUnit.{u+1},inst,?_,fun _ _ _ => Subsingleton.elim _ _,?_⟩
    · exact (by simp : Cardinal.mk PUnit.{u+1} = 1).trans_le (Cardinal.one_le_aleph0.trans hc)
    · intro S instS _ hS
      refine ⟨⟨fun _ => PUnit.unit,?_⟩,rfl,fun _ _ => rfl⟩
      intro x y _
      exact (ht S hS x).trans (ht S hS y).symm
  · obtain ⟨D,hD⟩ := square_labels hU
    let z := zeroSlot hc
    exact ⟨Node E z D,inferInstance,node_card E z D hc,
      models_of_tests (node_tests E z D ht) hnil (node_nil E z D),
      fun S _ hs hS => receive_from_table hS (hnil S hS) hs hD⟩

#print axioms semigroup_positive
end
end IU.Root.Ch17.JointGroups.Boundary
