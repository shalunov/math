import IU1636Nodes

/-! Local comparison and multiplication in the named host. -/
noncomputable section
namespace IU.Model1636.Hosts.Semi.Nodes
open Steps IU1632 IU1645 IU.Root.Ch17.JointGroups.Boundary SemigroupTests
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A] {E : Theory A} {D : Table A}
variable {p q : A} {x y : Space E D} {a b : Point A} {B : Host E D}

namespace Host.Represents

theorem mono (h : B.Represents p x a) (hq : q ≤ p) : B.Represents q x a :=
  ⟨hq.trans h.1,hq.trans h.2⟩

theorem agree (h : B.Represents p x a) (k : B.Represents p y b) :
    p ≤ a.agree b ↔ p ≤ B.C.v.eqv (mask x) (mask y) := by
  exact ⟨fun g => B.C.v.trans (B.C.v.rev h.2) (B.C.v.trans (g.trans (B.C.decode_congr _ _)) k.2),
    fun g => Test.trans h.1 (Test.trans (B.C.enc (B.C.hasDecode _) (B.C.hasDecode _)
      (B.C.v.trans h.2 (B.C.v.trans g (B.C.v.rev k.2)))) (rev k.1))⟩

theorem equal (h : B.Represents p x a) (k : B.Represents p y b)
    (e : ∀ U : Ultra A, U.holds p → ¬TrivialLaw.{0} (shortTheory E U) → x U = y U) :
    p ≤ a.agree b := by
  refine (h.agree k).mpr ((B.read _).ge.trans (B.C.v.mono fun U hu => ?_))
  change mask x U = mask y U
  funext W
  unfold mask
  split
  · next hc => exact e W (hc.1.symm ▸ hu) hc.2
  · rfl

theorem different (h : B.Represents p x a) (k : B.Represents p y b)
    (e : ∀ U : Ultra A, U.holds p → ¬TrivialLaw.{0} (shortTheory E U) ∧ x U ≠ y U) :
    p ≤ (a.agree b)ᶜ := by
  apply le_compl_iff_disjoint_right.mpr
  apply disjoint_iff_inf_le.mpr
  have hv := ((h.mono (show p ⊓ a.agree b ≤ p from inf_le_left)).agree
    (k.mono inf_le_left)).mp inf_le_right
  have hn : p ≤ (B.C.v.eqv (mask x) (mask y))ᶜ := by
    rw [Eval.eqv,B.C.v.neg]
    refine (B.read _).ge.trans (B.C.v.mono fun U hu he => ?_)
    have he' := congrFun (show mask x U = mask y U from he) U
    obtain ⟨ht,hxy⟩ := e U hu
    simp only [mask,ht,not_false_eq_true,and_self,ite_true] at he'
    exact hxy he'
  exact (le_inf hv (inf_le_left.trans hn)).trans_eq inf_compl_eq_bot

theorem product (h : B.Represents p x a) (k : B.Represents p y b) :
    B.Represents p (x*y) (B.C.object.mul a b) := by
  have he : mask (x*y) = mask x * mask y := by
    funext U W
    change mask (x*y) U W = mask x U W * mask y U W
    unfold mask
    split
    · rfl
    · exact (zero_mul _).symm
  have hh := B.C.closed (B.C.hasDecode a) (B.C.hasDecode b)
  refine ⟨B.C.mem hh,B.C.v.trans (B.C.decoded hh) ?_⟩
  rw [he]
  exact B.C.prod h.2 k.2

theorem zero (B : Host E D) (p : A) : B.Represents p 0 (B.C.encode 0) := by
  have h : mask (0 : Space E D) = 0 := by
    funext U W
    unfold mask
    split <;> rfl
  refine ⟨B.C.mem B.C.zero,?_⟩
  rw [h]
  exact B.C.decoded B.C.zero

end Host.Represents

def chosen (x : Point A) (U : Ultra A) : V :=
  if h : ∃ i, U.holds (x.piece i) then h.choose else z

theorem chosen_at {U : Ultra A} {i : V} (h : U.holds (a.piece i)) : chosen a U = i := by
  have ht : ∃ i, U.holds (a.piece i) := ⟨i,h⟩
  rw [chosen,dite_eq_left ht]
  by_contra ne
  exact U.bot (U.up (a.apart ne).le_bot (U.meet ht.choose_spec h))

theorem atom_agree {U : Ultra A} {i j : V} (ha : U.holds (a.piece i)) (hb : U.holds (b.piece j))
    (h : U.holds (a.agree b)) : i = j := by
  have hh : U.holds (b.piece i) := by
    rw [← Test.atom_at]
    exact U.up (Test.trans (rev inf_le_left) (inf_le_right.trans_eq (Test.atom_at a i).symm))
      (U.meet h ha)
  exact (chosen_at hh).symm.trans (chosen_at hb)

theorem decide_point (x : Point A) (hp : ⊥ < p) :
    ∃ q : A, ⊥ < q ∧ q ≤ p ∧ ∃ i, q ≤ x.piece i :=
  pick hp (le_top.trans_eq x.total.symm)

end IU.Model1636.Hosts.Semi.Nodes
