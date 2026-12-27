import SmallCarrier824

set_option autoImplicit false
set_option warningAsError true
open IU16410
namespace Brief824.Degree
universe u
variable {M : Sets.{u}}

/-- The three unused symbols in the ZF reduct can name arbitrary parameters.
The map remains elementary for the entire pure membership language. -/
theorem small_zf_with (h : ZF M) (a b c : M.obj) :
    ∃ (N : Sets.{0}) (_ : ZF N), Countable N.obj ∧ ∃ e : N.obj → M.obj,
      Downward.Closed N M e ∧ e N.K = a ∧ e N.omegaOne = b ∧ e N.omegaTwo = c := by
  let A : Sets := { M with K := a, omegaOne := b, omegaTwo := c }
  obtain ⟨N,k,e,j,x,y,z⟩ := Downward.small_closed A
  have f : Downward.Closed N M e :=
    ⟨j.elementary,j.empty,j.omega,j.pair,j.union,j.power,j.app⟩
  exact ⟨N,f.zf h,k,e,f,x,y,z⟩

/-- Downward countability is external and does not change the interpretation
of any standard formula, including tests using internal natural numbers. -/
theorem small_zf (h : ZF M) :
    ∃ (N : Sets.{0}) (_ : ZF N), Countable N.obj ∧ ∃ e : N.obj → M.obj,
      (∀ (p : Formula) (s : Nat → N.obj), p.holds N.mem s ↔ p.holds M.mem (e ∘ s)) ∧
      e N.omega = M.omega ∧ e N.empty = M.empty ∧ e N.one = M.one ∧ e N.two = M.two := by
  obtain ⟨N,k,e,j,_⟩ := Downward.small_closed M
  exact ⟨N,j.zf h,k,e,j.elementary,j.omega,j.empty,j.one,j.two⟩

end Brief824.Degree
