import IUBorel

/-!
# Boolean values of the membership bits

A Boolean truth value is specified by its least-upper-bound property
modulo null sets. The upper sets quantified over here may even be external.
-/
noncomputable section
namespace IU1082
open IUActualGroundForcing ZFSet MeasureTheory
open InvariantsUniversality.JPCube (Cantor fairHaar)
open scoped Classical

namespace RandomModel
variable {M : ZFSet.{0}} (A : RandomModel M)

/-- Upper bound in the measure algebra for all conditions forcing this bit. -/
def Upper (τ : ZFSet.{0}) (n : ℕ) (U : Set Cantor) : Prop :=
  ∀ q, AtomicForcesMem A.P q (checkName A.P (nat n)) τ →
    fairHaar ((A.rep q).denote \ U) = 0

theorem boolean_values (hM : ModelsGround M) {τ} (hτ : τ ∈ M) :
    ∃ c : ℕ → Code, graph (fun n => (c n).raw) ∈ M ∧ Measurable (evaluate c) ∧
      ∀ n, A.Upper τ n (c n).denote ∧
        (∀ U, A.Upper τ n U → fairHaar ((c n).denote \ U) = 0) ∧
        ∀ x ∈ R M, (evaluate c x n = true ↔ nat n ∈ val A.P (A.G x) τ) := by
  obtain ⟨hd,_,hr⟩ := ground_table A.P hM hτ
  obtain ⟨c,hc,h⟩ := A.row_joins hd
  refine ⟨c,hc,evaluate_measurable c,fun n => ?_⟩
  let p : A.P.Conditions := ⟨nat n,A.nat_condition n⟩
  have eq (q : A.P.Conditions) : pair (nat n) q.val ∈ groundMembershipTable A.P τ ↔
      AtomicForcesMem A.P q (checkName A.P (nat n)) τ :=
    mem_groundMembershipTable A.P τ p q
  refine ⟨fun q hq => (h n).1 q ((eq q).mpr hq),?_,?_⟩
  · intro U hU
    let := A.count
    let : Countable A.P.Conditions := countable_conditions A.P
    have hh : ∀ᵐ x ∂fairHaar, ∀ q : A.P.Conditions,
        pair (nat n) q.val ∈ groundMembershipTable A.P τ →
          x ∈ (A.rep q).denote → x ∈ U := by
      apply ae_all_iff.mpr
      intro q
      by_cases hq : pair (nat n) q.val ∈ groundMembershipTable A.P τ
      · filter_upwards [ae_le_set.mpr (hU q ((eq q).mp hq))] with x hx
        exact fun _ => hx
      · exact Filter.Eventually.of_forall fun _ h' => (hq h').elim
    apply ae_le_set.mp
    filter_upwards [R_ae M A.count,hh] with x hx hx'
    intro hx''
    obtain ⟨q,hq,hdq⟩ := ((h n).2 x hx).mp hx''
    exact hx' q hdq hq
  · intro x hx
    rw [evaluate,decide_eq_true_eq,(h n).2 x hx]
    exact (hr _ (A.generic hx) p).symm

end RandomModel
end IU1082
