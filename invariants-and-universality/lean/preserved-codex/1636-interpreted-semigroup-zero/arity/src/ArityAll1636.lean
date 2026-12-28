import ArityFactor1636

/-! Every positive arity of the interpreted universe, including
arities larger than all standard numerals. -/
noncomputable section
namespace IU.Model1636.Extension
open EastonGround EastonBV EastonBV.Name IU1632 IU1633 IU1633.Names Steps
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A]

def AllArities (V : Ultra A) : Prop :=
  ∀ n ∈ omega V, UniversalArity (adj n n) (card V lam)

theorem internal_arities {W : Name A} (h : NamedDecoder W) (V : Ultra A) : AllArities V := by
  let S (U : Ultra A) (n : Obj U) := UniversalArity (adj n n) (card U lam)
  refine Local.finite (S := S) ?_ ?_ V
  · intro n
    exact ((SectionName.raw n).insert (.raw n)).universal_arity (.raw (oname lam.ord))
  · intro n U
    obtain ⟨f⟩ := Hosts.finite_operations h n
    unfold S
    rw [adj_at]
    exact arity_at (position_list (n+1)) (ordinal_list lam.ord) f U

theorem interpreted_arities {g : IU1635.Gates theta nu} {L : Hosts.Ladder} {F : Table g.Full}
    {e : Roster} {W : Name (PosetRO (Pair F e))} (h : Mixed.Calculation L F e W)
    (U : Ultra (PosetRO (Pair F e))) : Interpreted U W ∧ AllArities U :=
  ⟨interpret h U,internal_arities h.model.test U⟩

end IU.Model1636.Extension
