import CountableFinish824
import IdealFinish824

/-! Invariants and Universality, §8.2.4, inv:c:zf. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3800000
set_option maxRecDepth 5200
open IU16410
namespace Brief824
universe u

/-- Both clauses with the membership circuit and internal register programs. -/
theorem corollary824 : Corollary824.{u} := by
  intro M h
  have v := Degree.zf_ideal h
  exact ⟨v,fun _ => Degree.function_of_ideals h v⟩

open Ordinary UnionCode
/-- The same two assertions with ordinary countable-union, complement and
cylinder codes, unary tally oracle programs, and a single real coding all
basic-open preimages of the function. No invariance of either input. -/
theorem inv_c_zf :
    ∀ M : Sets.{u}, ∀ h : ZF M,
      (∀ q, Borel h q → (∀ x, real M x → closedIdeal M (test h q x)) →
        (∀ r, real M r → eventually M (fun x => test h q x r)) →
        eventually M (fun x => test h q x x)) ∧
      (∀ f, Word.allBasic h f →
        (∀ r, real M r → eventually M (fun x => Abacus.computes M r (M.app f x))) →
        eventually M (fun x => Abacus.computes M x (M.app f x))) :=
  Ordinary.statement_iff.mpr corollary824

end Brief824
