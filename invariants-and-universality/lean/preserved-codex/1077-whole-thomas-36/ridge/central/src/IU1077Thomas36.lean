import IU1077MovingQuotient
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077
noncomputable section
open Function Subgroup Set

open Cap Cap.Filling

/-- A genuine free central quotient of the multiplier, obtained by
simultaneous integral prescriptions on commutator words. -/
theorem integral_quotient :
    ∃ M : Stage, Infinite M.Q ∧ IsSimpleGroup M.Q ∧ QuasiFinite M.Q ∧ Kazhdan M.Q ∧
      (∃ p : Cover.Multiplier M.Q →* FreeCentre, Surjective p) ∧
      ∃ D : Ledger M, FullLog D := by
  obtain ⟨q,h⟩ := all_queries
  let M := lastLevel q
  have i : Infinite M.Q := log_infinite q
  have z : QuasiFinite M.Q := log_quasi q h
  have s : IsSimpleGroup M.Q := icc_simple (log_icc q h) z
  have : Group.IsPerfect M.Q := simple_perfect
  exact ⟨M,i,s,z,stage_property M,log_multiplier_onto (lastRecord q) (log_total q h)
    (simple_center M.Q),lastRecord q,log_total q h⟩

/-- Corollary 10.7.7 (Thomas 3.6). The first factor uses a quasi-finite
simple group with a perfect central extension whose centre is free abelian
of countably infinite rank. The multiplier need only map onto this centre.
Both conclusions apply to one and the same group. -/
theorem thomas36 : Printed := by
  obtain ⟨M,hi,hs,hj,_,_,C,g⟩ := integral_quotient
  obtain ⟨D,d,di,ds,hd,hk⟩ := kazhdan_exists
  have : Group.FG M.Q := kazhdan_fg hj (stage_property M)
  have : Group.IsPerfect M.Q := simple_perfect
  have : Group.FG D := kazhdan_fg hd hk
  have := countable_fg D
  have : Group.IsPerfect (Extension C) := log_perfect C g
  have : Group.FG (Extension C) := perfect_lifts (forget C) (forget_onto C) (central_forget C)
  obtain ⟨v,s,_⟩ := cover_onto_log C g
  refine ⟨Witness M.Q D,inferInstance,witness_countable,witness_fg,?_,?_⟩
  · intro X mx sx ax cx univ
    obtain ⟨f,hf⟩ := probe_test (J := M.Q) (D := D) univ
    exact no_probe hj hd hk f hf
  intro K gk ck X mx sx ax cx fx bad
  obtain ⟨f,hf⟩ := bad
  have hc := simple_center M.Q
  exact layer_quotients (K := K) hd hk (forget C) (forget_onto C) (centre_kernel C hc)
    (centre_equiv C hc) v s f hf

end
end IU1077
