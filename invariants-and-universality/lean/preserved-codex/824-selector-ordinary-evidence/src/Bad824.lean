import Transport824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
open IU16410
namespace Brief824.Bad
open Approx
universe u v
variable {N : Sets.{u}} {M : Sets.{v}} (j : Inner N M) {p r : N.obj}

/-- Emptiness compiler. The existential projection is over the full
coded search path. It need not preserve the original first coordinate. -/
theorem compile (cp : code N p) (rr : real N r) (d sign : Bool) :
    ∃ q, real N q ∧
      ((∃ x, Tree.projection N q x) ↔ exampleAt N p r d sign) ∧
      ((∃ x, Tree.projection M (j.i q) x) ↔ exampleAt M (j.i p) (j.i r) d sign) ∧
      ((¬ exampleAt N p r d sign) →
        ∃ E G, records N q E ∧ records M (j.i q) (j.i E) ∧
          Rank.ranking N N.omega E G ∧ Rank.ranking M M.omega (j.i E) (j.i G)) := by
  obtain ⟨D,e⟩ := system j.inside cp.1 rr d sign
  obtain ⟨q,rq,a,b,t⟩ := project_both j D
  have u := exact_test j.inside e cp rr
  have v := exact_test j.outside (raised j cp.1 rr e)
    (((internal_transfer j).2.2.2.1 p).mpr cp) ((j.real_iff _).mpr rr)
  exact ⟨q,rq,a.trans u,b.trans v,fun no => t (fun s => no (u.mp s))⟩

theorem same_test (cp : code N p) (rr : real N r) (d sign : Bool) :
    (¬ exampleAt M (j.i p) (j.i r) d sign) ↔ ¬ exampleAt N p r d sign := by
  obtain ⟨q,rq,a,b,_⟩ := compile j cp rr d sign
  rw [← a,← b]
  exact ((internal_transfer j).2.2.1 q rq).1

theorem no_bad (A : Sets.{u}) (c s : A.obj) (d : Bool) :
    (¬ exampleAt A c s d false) ↔ ∀ x, real A x → I A c x (input A d x s) := by
  constructor
  · intro no x rx
    exact Classical.byContradiction fun e => no ⟨x,rx,iff_of_false e Bool.false_ne_true⟩
  · exact fun f ⟨x,rx,e⟩ => Bool.false_ne_true (e.mp (f x rx))

theorem diagonal (cp : code N p) :
    (∀ x, real M x → I M (j.i p) x x) ↔ ∀ x, real N x → I N p x x :=
  (no_bad M (j.i p) (j.i p) true).symm.trans ((same_test j cp cp.1 true false).trans
    (no_bad N p p true))

theorem section_test (cp : code N p) (rr : real N r) :
    (∀ x, real M x → I M (j.i p) x (j.i r)) ↔ ∀ x, real N x → I N p x r :=
  (no_bad M (j.i p) (j.i r) false).symm.trans ((same_test j cp rr false false).trans
    (no_bad N p r false))
end Brief824.Bad
