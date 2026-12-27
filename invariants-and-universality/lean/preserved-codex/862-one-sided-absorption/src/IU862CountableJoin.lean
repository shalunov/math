import IU861NativePrinted

/-!
The countable iteration used in §8.6.2 agrees on every internal event
with the independent degree law of the given representing probabilities.
The identification uses one internal ordered roster at all model lengths.
-/

open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Iteration
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3200000
set_option maxRecDepth 5000

theorem empty_array_ultra_eq {P Q : M.obj}
    (p : Ultra M (Arrays M (0 : N M).v) P)
    (q : Ultra M (Arrays M (0 : N M).v) Q) : P = Q := by
  have single (x : M.obj) (hx : M.mem x (Arrays M (0 : N M).v)) : x = M.empty := by
    apply Raw.maps_eq_at ((arrays_spec _ _).mp hx) ((arrays_spec _ _).mp (empty_array M))
    exact fun i hi => (M.empty_spec i hi).elim
  have test {U : M.obj} (u : Ultra M (Arrays M (0 : N M).v) U) (E : M.obj) :
      M.mem E U ↔ M.sub E (Arrays M (0 : N M).v) ∧ M.mem M.empty E := by
    constructor
    · intro h
      obtain ⟨x,hx,hE⟩ := u.witness ((u.big_iff (u.sub h)).mpr h)
      exact ⟨u.sub h,(single x hx) ▸ hE⟩
    · rintro ⟨e,h⟩
      exact u.up u.top e (fun x hx => by rw [single x hx]; exact h)
  exact M.ext _ _ fun E => (test p E).trans (test q E).symm

/-- The order and the individual factors determine the entire internal roster. -/
theorem finite_tensor_roster_unique {P Q W : M.obj}
    (p : FiniteTensorRoster M P W) (q : FiniteTensorRoster M Q W) : P = Q := by
  obtain ⟨pm,_,pu,w,pe,_⟩ := p
  obtain ⟨qm,_,qu,_,qe,_⟩ := q
  have same (n : N M) : read M P n.v = read M Q n.v := by
    apply D.ind (r:=fun i : N M => read M P i.v = read M Q i.v) _
      (empty_array_ultra_eq (pu 0) (qu 0)) _ n
    · let i := Num.norm (V.root M)
      exact ((V.const P).rd i.v).eq ((V.const Q).rd i.v)
    · intro i e
      rw [tensorNext_eq_of_extend W (pu i) (w i) (pu (S i)) (pe i),
        tensorNext_eq_of_extend W (qu i) (w i) (qu (S i)) (qe i),e]
  exact Raw.maps_eq_at pm qm (fun i hi => same ⟨i,hi⟩)

theorem marginal_bank_read (F L : M.obj) (n : N M) :
    read M (MarginalBank M F L) n.v = Marginal M F L n := by
  rw [at_read (marginal_bank_graph F L) n.ok,asN_v]

theorem marginal_bank_roster {F L W : M.obj} (f : WitnessBank M F)
    (l : Ultra M (Deg M) L) (m : Martin M L) (law : FactorBank M F L W) :
    FiniteTensorRoster M (MarginalBank M F L) W := by
  have step := (actual_finite_marginals f l m law).2.1
  refine ⟨maps_of_graph (marginal_bank_graph F L) ?_,law.1,?_,fun i => (law.2 i).1,?_,?_⟩
  · intro i _
    exact tensorLawSpace_of_sub (n:=asN M i) (fun _ e => (marginal_is_ultra f l _).1.sub e)
  · intro i
    rw [marginal_bank_read]
    exact (marginal_is_ultra f l _).1
  · intro i
    rw [marginal_bank_read,marginal_bank_read]
    exact step i
  · intro i j ij
    rw [marginal_bank_read,marginal_bank_read]
    exact marginal_restriction f l ij

end IU862.Native.Iteration

namespace IU862.Native.Arithmetic
open IU862.Native.Iteration
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3200000
set_option maxRecDepth 5000

/-- The independent law is unchanged by replacing a supplied internal
roster with any other roster representing the same degree factors. -/
theorem actual_degree_full_roster_independent (ad : AD M) {laws laws' W : M.obj}
    (r : GenuineRepresentingRows M laws W) (s : GenuineRepresentingRows M laws' W) :
    ActualDegreeFull M laws = ActualDegreeFull M laws' := by
  obtain ⟨P,p,_,u,e,_⟩ := printed_determination_by_finite_marginals_8_6_1 ad r
  obtain ⟨Q,q,_,_,_,uniq⟩ := printed_determination_by_finite_marginals_8_6_1 ad s
  exact uniq _ u (finite_tensor_roster_unique p q ▸ e)

/-- The full graph of the iteration realizes the independent law on all
events, including those depending on unboundedly many coordinates. -/
theorem countable_iteration_identification (ad : AD M) {F L W laws : M.obj}
    (f : WitnessBank M F) (l : Ultra M (Deg M) L) (m : Martin M L)
    (law : FactorBank M F L W) (r : GenuineRepresentingRows M laws W) :
    Ultra M (Arrays M M.omega) (ActualDegreeFull M laws) ∧
    Maps M (Deg M) (Arrays M M.omega) (FullOutcomeGraph M F) ∧
    Pushes M (Deg M) L (Arrays M M.omega) (ActualDegreeFull M laws) (FullOutcomeGraph M F) := by
  obtain ⟨Q,q,_,a,_,uniq⟩ := printed_determination_by_finite_marginals_8_6_1 ad r
  obtain ⟨U,u,p,steps⟩ := actual_countable_pushforward f l
  have eq := finite_tensor_roster_unique q (marginal_bank_roster f l m law)
  have init : InitialLaw M U Q := by
    intro n
    rw [eq,marginal_bank_read]
    exact steps n
  exact ⟨a,(full_outcome_map f).1,uniq U u init ▸ p⟩

/-- The strictness inference uses self-commutation of this full law. -/
theorem countable_iteration_strict_of_commutes (ad : AD M) {F L W laws : M.obj}
    (f : WitnessBank M F) (l : Ultra M (Deg M) L) (m : Martin M L)
    (law : FactorBank M F L W) (r : GenuineRepresentingRows M laws W)
    (c : Commutes M (ActualDegreeFull M laws)) :
    Strict M (Deg M) L (Arrays M M.omega) (ActualDegreeFull M laws) := by
  obtain ⟨u,g,p⟩ := countable_iteration_identification ad f l m law r
  exact ⟨u,⟨_,g,p⟩,fun reverse => martin_asymmetric l m (c.image u l reverse)⟩

end IU862.Native.Arithmetic
end
