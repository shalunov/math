import RunWires824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2100000
open IU16410
namespace Brief824.Run
open Indexed Approx UnionCode
universe u v
variable {M : Sets.{u}} {N : Sets.{v}} (h : ZF M)
def witness (q : Program M) (b p r : M.obj) (d sign : Bool) :=
  ∃ x, real M x ∧ (I M p x (Bad.input M d x r) ↔ sign = true) ∧
    ∀ n, nat M n → run q b x n

theorem solution {q : Program M} {W b p r : M.obj} {D : System M} {d sign : Bool}
    (pq : program q) (w : works M W) (u : Bad.realizes h D p r d sign)
    (cp : code M p) (rr : real M r) :
    (∃ V, sat D V ∧ Layer.cover (openAt q b W) (wire h W true) (wire h W false) (Holds M V)) ↔
      witness q b p r d sign := by
  constructor
  · rintro ⟨V,s,c⟩
    obtain ⟨x,rx,a⟩ := Bad.first h V
    have y : real M (Bad.input M d x r) := by cases d;exact rr;exact rx
    exact ⟨x,rx,(emitted h cp rx y (Bad.read h u s a) (zero h)).trans
      (Bad.prescription h u s _ sign (.inl ⟨rfl,rfl⟩)),(covers h pq rx w a).mp c⟩
  · rintro ⟨x,rx,e,t⟩
    obtain ⟨V,s,a⟩ := Bad.specific_solution h u cp rr rx e
    exact ⟨V,s,(covers h pq rx w a).mpr t⟩

variable (j : Inner N M) {q : Program N} {p b r : N.obj}

/-- For one program and either sign, compile a counterexample containing
the entire internal totality test. The old and new projecting reals agree. -/
theorem cone_graph (pq : program q) (cp : code N p) (rb : real N b) (rr : real N r)
    (d sign : Bool) :
    ∃ c, real N c ∧
      ((∃ x, Tree.projection N c x) ↔ witness q b p r d sign) ∧
      ((∃ x, Tree.projection M (j.i c) x) ↔
        witness (up j q) (j.i b) (j.i p) (j.i r) d sign) ∧
      ((¬ witness q b p r d sign) → ∃ E G, records N c E ∧ records M (j.i c) (j.i E) ∧
        Rank.ranking N N.omega E G ∧ Rank.ranking M M.omega (j.i E) (j.i G)) := by
  obtain ⟨D,e⟩ := Bad.system j.inside cp.1 rr d sign
  obtain ⟨W,w⟩ := dictionary j.inside
  obtain ⟨c,rc,x,y,t⟩ := Layer.projection j D (open_table j.inside pq rb W)
    (wires j.inside W true) (wires j.inside W false) (same_open j pq rb W)
    (same_wires j W true) (same_wires j W false)
  have a := solution (b := b) j.inside pq w e cp rr
  have z := solution (b := j.i b) j.outside (program_up j pq) (upward j w)
    (Bad.raised j cp.1 rr e) (((internal_transfer j).2.2.2.1 p).mpr cp) ((j.real_iff _).mpr rr)
  exact ⟨c,rc,x.trans a,y.trans z,fun no => t (fun t' => no (a.mp t'))⟩

theorem same_program (pq : program q) (cp : code N p) (rb : real N b) (rr : real N r)
    (d sign : Bool) :
    (¬ witness (up j q) (j.i b) (j.i p) (j.i r) d sign) ↔ ¬ witness q b p r d sign := by
  obtain ⟨c,rc,a,z,_⟩ := cone_graph j pq cp rb rr d sign
  rw [← a,← z]
  exact ((internal_transfer j).2.2.1 c rc).1
end Brief824.Run
