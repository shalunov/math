import IU225Fibres
open IU16410 IU823FO Classical
noncomputable section
namespace IU225.Shuffle
open IU225.Avoid IU823FO.Machine
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000

variable {A B : ListCode M} {U d : M.obj}

def spare (A : ListCode M) := cp 0 (A.len 0)
theorem spare_out (A : ListCode M) : ¬ A.Pos (spare A) :=
  fun h => ir _ ((A.pos_pair _ _).mp h).2

/-- Unused input bits go into an unused row. Each orientation needs only
an injection, so no choice of a bijection between the two complements. -/
theorem extendWire (R : N M → N M → Prop) (blank : N M)
    (dr : D (base M).up (fun t => R (asN M t.1) (asN M t.2)))
    (fn : ∀ i j k, R i j → R i k → j = k)
    (inj : ∀ i j k, R i k → R j k → i = j)
    (away : ∀ i j k, R i j → j ≠ cp blank k) :
    ∃ g, Inject M g ∧ ∀ i j, R i j → val M g i = j := by
  let f : Fn M := fun i => if ∃ j, R i j then pick 0 (R i) else cp blank i
  obtain ⟨g,e⟩ := code (f:=f) (by
    unfold f; apply Num.cond
    · exact D.exN dr
    · exact Num.pick dr
    · fd)
  have active (i j) (h : R i j) : val M g i = j := by
    rw [e]; unfold f
    rw [ite_eq_left (show ∃ j, R i j from ⟨_,h⟩)]
    exact pick_spec h (fun _ u => fn _ _ _ u h)
  have idle (i) (h : ¬ ∃ j, R i j) : val M g i = cp blank i := by
    rw [e]; unfold f; rw [ite_eq_right h]
  refine ⟨g,?_,active⟩
  intro i j eq
  by_cases p : ∃ k, R i k
  · obtain ⟨k,h⟩ := p
    rw [active _ _ h] at eq
    by_cases q : ∃ l, R j l
    · obtain ⟨l,v⟩ := q
      rw [active _ _ v] at eq
      exact inj _ _ _ h (eq.symm ▸ v)
    exact (away _ _ _ h (eq.trans (idle _ q))).elim
  rw [idle _ p] at eq
  by_cases q : ∃ l, R j l
  · obtain ⟨l,v⟩ := q
    exact (away _ _ _ v ((active _ _ v).symm.trans eq.symm)).elim
  exact (cp_inj (eq.trans (idle _ q))).2

def Linked (U d : M.obj) (r s : Real M) :=
  ∀ x k, Has U x → (Has r.v (cp x k) ↔ Has s.v (send U d x k))

theorem full_link (m : Routing A B U d) {P Q : Real M → Prop}
    (h : ∀ r s, Linked U d r s → (P r ↔ Q s)) : Full P ↔ Full Q := by
  let R := fun i j => ∃ x k, Has U x ∧ i = cp x k ∧ j = send U d x k
  have fn : ∀ i j k, R i j → R i k → j = k := by
    rintro _ _ _ ⟨x,i,_,rfl,rfl⟩ ⟨y,j,_,e,rfl⟩
    obtain ⟨rfl,rfl⟩ := cp_inj e; rfl
  have inj : ∀ i j k, R i k → R j k → i = j := by
    rintro _ _ _ ⟨x,i,hx,rfl,rfl⟩ ⟨y,j,hy,rfl,e⟩
    obtain ⟨rfl,rfl⟩ := send_inj m hx hy e; rfl
  constructor
  · have away : ∀ i j k, R i j → j ≠ cp (spare B) k := by
      rintro _ _ _ ⟨x,i,hx,rfl,rfl⟩ e
      exact spare_out B ((cp_inj e).1 ▸ m.maps x hx)
    obtain ⟨g,u,e⟩ := extendWire R (spare B) (by
      unfold R Has; repeat' first | with_reducible apply sendD | fo4) fn inj away
    apply transfer u
    intro s r v
    apply (h r s ?_).mp
    intro x k hx
    have t := v (cp x k)
    rw [e _ _ ⟨x,k,hx,rfl,rfl⟩] at t
    exact t.symm
  · have away : ∀ i j k, R j i → j ≠ cp (spare A) k := by
      rintro _ _ _ ⟨x,i,hx,rfl,rfl⟩ e
      exact spare_out A ((cp_inj e).1 ▸ m.sub x hx)
    obtain ⟨g,u,e⟩ := extendWire (fun j i => R i j) (spare A) (by
      unfold R Has; repeat' first | with_reducible apply sendD | fo4)
      (fun i j k => inj j k i) (fun i j k => fn k i j) away
    apply transfer u
    intro r s v
    apply (h r s ?_).mpr
    intro x k hx
    have t := v (send U d x k)
    rw [e _ _ ⟨x,k,hx,rfl,rfl⟩] at t
    exact t
end IU225.Shuffle
