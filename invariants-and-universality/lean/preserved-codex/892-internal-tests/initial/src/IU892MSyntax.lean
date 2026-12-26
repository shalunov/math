import IU892MGroups

/-! A uniform, model-independent sentence. Only one binary relation
symbol is used. The bound parameters are locally scoped by disjoint sums. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

open FirstOrder Language
namespace IU.SmallTests
universe u
variable {M : Type u} [L.Structure M]

namespace Code
noncomputable section
variable {α : Type}

def atom (i j : α) : L.Formula α := Relations.formula₂ (L := L) Rel.member (.var i) (.var j)
def equal (i j : α) : L.Formula α := Term.equal (.var i) (.var j)
def universal (p : L.Formula (α ⊕ Unit)) : L.Formula α := p.iAlls Unit
def existential (p : L.Formula (α ⊕ Unit)) : L.Formula α := p.iExs Unit
def both (p q : L.Formula α) := p ⊓ q
def either (p q : L.Formula α) := p ⊔ q
def implies (p q : L.Formula α) := p.imp q
def equiv (p q : L.Formula α) := p.iff q
def neg (p : L.Formula α) := p.not

variable (v : α → M)

theorem atom_read (i j : α) : (atom i j).Realize v ↔ v i ∈ₘ v j := Formula.realize_rel₂
theorem equal_read (i j : α) : (equal i j).Realize v ↔ v i = v j := Formula.realize_equal

theorem universal_read (p : L.Formula (α ⊕ Unit)) :
    (universal p).Realize v ↔ ∀ x : M, p.Realize (Sum.elim v (fun _ => x)) := by
  refine Formula.realize_iAlls.trans ⟨fun h x => h (fun _ => x),fun h i => ?_⟩
  have e : (fun _ : Unit => i ()) = i := by funext u; cases u; rfl
  simpa only [e] using h (i ())

theorem existential_read (p : L.Formula (α ⊕ Unit)) :
    (existential p).Realize v ↔ ∃ x : M, p.Realize (Sum.elim v (fun _ => x)) := by
  apply Formula.realize_iExs.trans
  constructor
  · rintro ⟨i,hi⟩
    have e : (fun _ : Unit => i ()) = i := by funext u; cases u; rfl
    exact ⟨i (),by rw [e]; exact hi⟩
  · exact fun ⟨x,hx⟩ => ⟨fun _ => x,hx⟩

theorem both_read (p q : L.Formula α) : (both p q).Realize v ↔ p.Realize v ∧ q.Realize v :=
  Formula.realize_inf
theorem either_read (p q : L.Formula α) : (either p q).Realize v ↔ p.Realize v ∨ q.Realize v :=
  Formula.realize_sup
theorem implies_read (p q : L.Formula α) : (implies p q).Realize v ↔ (p.Realize v → q.Realize v) :=
  Formula.realize_imp
theorem equiv_read (p q : L.Formula α) : (equiv p q).Realize v ↔ (p.Realize v ↔ q.Realize v) :=
  Formula.realize_iff
theorem neg_read (p : L.Formula α) : (neg p).Realize v ↔ ¬ p.Realize v := Formula.realize_not

end
end Code
end IU.SmallTests
