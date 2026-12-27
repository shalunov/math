import FirstChosen
/-! Build the small-model generic itself from an actual ambient enumeration
of the internal family of subsets of its first order. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.FirstTrace
variable {V M : ZFCModel.{0}}

variable {S B f a p U : V.obj}

theorem later_row (d : Desc V f) {i j : V.obj} (hi : V.mem i V.omega) (hj : V.mem j V.omega) :
    ∃ n, V.mem n V.omega ∧ V.sub (V.app f i) (V.app f n) ∧ V.sub (V.app f j) (V.app f n) := by
  rcases V.omega_ord.2.2 _ _ hi hj with t|t|t
  · subst i
    exact ⟨j,hj,fun _ b => b,fun _ b => b⟩
  · exact ⟨j,hj,earlier d hj t,fun _ b => b⟩
  · exact ⟨i,hi,fun _ b => b,earlier d hi t⟩

variable (e : Inclusion M V)

theorem lifted_carrier : V.sub (e.j (pres M).carrier) (pres V).carrier := by
  intro z hz
  obtain ⟨u,h,rfl⟩ := (e.members _ _).mp hz
  exact ((pres V).valid _).mpr (lift_valid e (((pres M).valid _).mp h))

theorem lift_dense {A D : M.obj} (h : DenseIn M A D) : DenseIn V (e.j A) (e.j D) := by
  refine ⟨(transferSub e _ _).mpr h.1,?_⟩
  intro x m
  obtain ⟨p,b,rfl⟩ := (e.members _ _).mp m
  obtain ⟨q,k,l⟩ := h.2 p b
  exact ⟨_,(e.mem _ _).mpr k,(transferSub e _ _).mpr l⟩

def generatedBy (f : V.obj) : Set M.obj := {q | Valid M q ∧ Chosen V f (e.j q)}

abbrev CandidateWalk (p : M.obj) (f : V.obj) :=
  Walk V (e.j (pres M).carrier) (e.j (M.power (pres M).carrier)) (e.j p) f

theorem row_mem {p : M.obj} (h : CandidateWalk e p f) {n : V.obj} (hn : V.mem n V.omega) :
    ∃ q ∈ generatedBy e f, e.j q = V.app f n := by
  obtain ⟨q,hq,l⟩ := (e.members _ _).mp (h.rows.2 _ hn).1
  have m := ((pres M).valid _).mp hq
  refine ⟨q,⟨m,n,hn,?_⟩,l⟩
  rw [← l]
  exact IU11121.Forcing.self (lift_valid e m)

theorem walk_generic {p : M.obj} (h : CandidateWalk e p f) :
    Generic (first M) (generatedBy e f) ∧ p ∈ generatedBy e f ∧
      CofinalRows e (generatedBy e f) f := by
  have initial : p ∈ generatedBy e f := by
    obtain ⟨q,hq,d⟩ := row_mem e h V.laws.infinity.1.1
    exact e.inj _ _ (d.trans h.start) ▸ hq
  refine ⟨generic_of_meets ?_ ⟨p,initial⟩ (fun _ g => g.1) ?_ ?_,initial,
    fun _ hn => row_mem e h hn,fun _ g => g.2⟩
  · intro D d
    have b := (e.mem _ _).mpr ((M.laws.power_spec _ _).mpr d.1)
    obtain ⟨n,hn,m⟩ := h.meets _ b (lift_dense e d)
    obtain ⟨q,hq,u⟩ := row_mem e h hn
    exact ⟨q,hq,(e.mem _ _).mp (u.symm ▸ m)⟩
  · rintro x ⟨_,i,hi,l⟩ y t
    exact ⟨t.2.1,i,hi,l.trans (lift_refines e t)⟩
  · rintro x ⟨hx,i,hi,l⟩ y ⟨hy,j,hj,k⟩
    obtain ⟨n,hn,b,c⟩ := later_row h.desc hi hj
    obtain ⟨q,hq,w⟩ := row_mem e h hn
    have m : Valid M q := hq.1
    rw [← w] at b c
    exact ⟨q,hq,⟨m,hx,(transferSub e _ _).mp (fun _ v => b _ (l.2.2 _ v))⟩,
      m,hy,(transferSub e _ _).mp (fun _ v => c _ (k.2.2 _ v))⟩

theorem enumerated_master {p : M.obj} (hp : Valid M p) {w : V.obj}
    (enum : V.Map w V.omega (e.j (M.power (pres M).carrier)))
    (onto : V.Onto w V.omega (e.j (M.power (pres M).carrier))) :
    ∃ f H a, CandidateWalk e p f ∧ Generic (first M) H ∧ p ∈ H ∧
      Induces e H f a ∧ Refines (first V) a (e.j p) := by
  obtain ⟨f,t⟩ := walk_onto (lifted_carrier e) ((e.mem _ _).mpr (((pres M).valid _).mpr hp)) enum onto
  obtain ⟨g,k,u⟩ := walk_generic e t
  obtain ⟨a,h⟩ := chosen_trace e g t.desc u
  exact ⟨f,_,a,t,g,k,h,h.extendsEvery p k⟩

theorem small_master {p : M.obj} (hp : Valid M p) (small : Count V (e.j (M.power (pres M).carrier))) :
    ∃ f H a, CandidateWalk e p f ∧ Generic (first M) H ∧ p ∈ H ∧
      Induces e H f a ∧ Refines (first V) a (e.j p) := by
  have nonempty : M.mem (pres M).carrier (M.power (pres M).carrier) :=
    (M.laws.power_spec _ _).mpr (fun _ b => b)
  obtain ⟨w,m,o⟩ := onto_of_small small ⟨_,(e.mem _ _).mpr nonempty⟩
  exact enumerated_master e hp m o

theorem collapse_master {p : M.obj} (hp : Valid M p) (small : Count V U) (transU : V.isTrans U)
    (inside : V.mem (e.j (M.power (pres M).carrier)) U) :
    ∃ f H a, CandidateWalk e p f ∧ Generic (first M) H ∧ p ∈ H ∧
      Induces e H f a ∧ Refines (first V) a (e.j p) :=
  small_master e hp (trans (sub_bound (transU _ inside)) small)

end IU13B2.Dyadic.FirstTrace
