import Witness824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
open IU16410
namespace Brief824.Bad
open Indexed UnionCode Approx
universe u
variable {M : Sets.{u}} (h : ZF M) {D : System M} {p r V x : M.obj} {d sign : Bool}

theorem respects (cp : code M p) (rr : real M r) (rx : real M x)
    (e : I M p x (input M d x r) ↔ sign = true)
    (v : Circuit.correct M p x (input M d x r) V)
    (i : O M) (value : Bool) (f : forced h r d sign value i) :
    Holds M V i ↔ value = true := by
  rcases f with ⟨rfl,rfl⟩|⟨rfl,k,rfl,a⟩
  · have y : real M (input M d x r) := by cases d;exact rr;exact rx
    exact (emitted h cp rx y v (zero h)).symm.trans e
  · exact (leaves h v k).2.trans a

theorem specific_solution (u : realizes h D p r d sign) (cp : code M p)
    (rr : real M r) (rx : real M x) (e : I M p x (input M d x r) ↔ sign = true) :
    ∃ V, sat D V ∧ ∀ i, Holds M V (pair h (zero h) i) ↔ onBit M x i := by
  have y : real M (input M d x r) := by cases d;exact rr;exact rx
  obtain ⟨A,v,_⟩ := Circuit.semantics h cp rx y
  refine ⟨A,⟨v.1,?_⟩,fun i => (leaves h v i).1⟩
  intro i ni
  let a : O M := ⟨i,ni⟩
  refine ⟨fun w => (respects h cp rr rx e v a true ((u.2.2.2.1 _).mp w)).mpr rfl,
    fun w b => Bool.false_ne_true ((respects h cp rr rx e v a false ((u.2.2.2.2 _).mp w)).mp b),
    ?_,?_⟩
  · intro j nj ij
    obtain ⟨rfl,k,xk,yk⟩ := (u.2.2.1 a ⟨j,nj⟩).mp ij
    change Holds M A a ↔ Holds M A ⟨j,nj⟩
    rw [xk,yk]
    exact (leaves h v k).1.trans (leaves h v k).2.symm
  · intro gi
    obtain ⟨l,k,b,g⟩ := (u.2.1 a).mp gi
    have nz : l ≠ M.empty := fun q => g (q.symm ▸ h.zero_le (h.succ_nat h.zero_nat))
    have no : l ≠ M.one := fun q => g (q.symm ▸ (h.succ_iff ..).mpr (.inl rfl))
    have ve := v.2 l k i b
    simp only [nz,no,g,false_and,false_or,not_false_eq_true,true_and] at ve
    rw [ve]
    constructor
    · exact fun z j nj ij => z _ ((u.1 _ _ ni nj).mp ij)
    · intro z j ij vj
      exact z j (v.1 j vj) ((u.1 _ _ ni (v.1 j vj)).mpr ij) vj

theorem example_solution (u : realizes h D p r d sign) (cp : code M p)
    (rr : real M r) (t : exampleAt M p r d sign) : ∃ V, sat D V := by
  obtain ⟨x,rx,e⟩ := t
  obtain ⟨A,a,_⟩ := specific_solution h u cp rr rx e
  exact ⟨A,a⟩

theorem exact_test (u : realizes h D p r d sign) (cp : code M p) (rr : real M r) :
    (∃ V, sat D V) ↔ exampleAt M p r d sign :=
  ⟨fun ⟨_,v⟩ => solution_example h u cp rr v,example_solution h u cp rr⟩
end Brief824.Bad
