import LargerUnion1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a X Y Z i : ZFSet.{u}}

include B in
theorem StepBound.bounded (h : StepBound M omega a) (_hx : X ∈ M) (hz : Z ∈ M)
    (hy : Y ∈ M) (k : Below M Y omega) (sub : Y ⊆ PastRows M X Z a) :
    ∃ i ∈ a, Y ⊆ PastRows M X Z i := by
  have v := h.square B
  let R := relation Y a (fun y j => pair j y ∈ Z)
  have r : R ∈ M := B.rel hy v.mem (by internal_def)
  obtain ⟨F,hf,f,s⟩ := Ranked.pick B (v.rank v.mem (B.idBound v.mem)) hy r (by
    intro y u
    obtain ⟨_,j,_,ja,t⟩ := mem_sep.mp (sub u)
    exact ⟨j,ja,rel_mem.mpr ⟨u,ja,t⟩⟩)
  let L := relation Y a (fun y i => ∃ j ∈ M, pair y j ∈ F ∧ (i ∈ j ∨ i = j))
  have lm : L ∈ M := B.rel hy v.mem (by internal_def)
  have ord := v.inf.1.1
  have no : ∃ i ∈ a, ¬ ∃ y ∈ Y, pair y i ∈ L := by
    by_contra bad
    have cover : ∀ i ∈ a, ∃ y ∈ Y, pair y i ∈ L :=
      fun i u => Classical.byContradiction (fun d => bad ⟨i,u,d⟩)
    have rank := v.rank (B.space.prod v.mem B.nat)
      (v.mul B v.mem B.nat (B.idBound v.mem) (v.omega_le B))
    apply h.next.2.1.2 _ h.next.1
    refine B.countable_union v.mem hy lm rank k ?_ v.mem (fun _ x => x) cover
    intro y u
    obtain ⟨j,p,_⟩ := f.2 y u
    have jc := (pair_mem_prod.mp (f.1 p)).2
    have w := (cardinal_closed B.space v.mem h.next.1 h.next.2.1).2 j jc
    refine ⟨_,B.transitive v.mem w,fun _ t => ord.1 _ w _ t,B.short h.next B.nat v.mem w,?_⟩
    intro i _ t
    obtain ⟨_,_,j',_,p',e⟩ := rel_mem.mp t
    rw [func_single f p' p] at e
    exact mem_insert_iff.mpr e.symm
  obtain ⟨i,ic,avoid⟩ := no
  refine ⟨i,ic,fun y u => ?_⟩
  obtain ⟨j,p,_⟩ := f.2 y u
  obtain ⟨_,jc,t⟩ := rel_mem.mp (s p)
  have lt : j ∈ i := (ord.2.2 j jc i ic).resolve_right (by
    intro e
    exact avoid ⟨y,u,rel_mem.mpr ⟨u,ic,_,B.transitive v.mem jc,p,
      e.elim (fun a => .inr a.symm) Or.inl⟩⟩)
  exact mem_sep.mpr ⟨(mem_sep.mp (sub u)).1,_,B.transitive v.mem jc,lt,t⟩

include B in
theorem StepBound.row_bound (h : StepBound M omega a) (hx : X ∈ M)
    (rank : Ranked M (prod X a)) (hr : Z ∈ M) (hi : i ∈ M) (s : i ⊆ a)
    (k : ∀ j ∈ i, ∃ D ∈ M, D ⊆ X ∧ Below M D a ∧ ∀ x ∈ X, pair j x ∈ Z → x ∈ D) :
    Below M (PastRows M X Z i) a := by
  refine (h.square B).union B hx hi hr rank (B.below_sub hi h.mem s) k
    (B.past hx hr hi) (fun _ u => (mem_sep.mp u).1) ?_
  intro x u
  obtain ⟨_,j,_,l,p⟩ := mem_sep.mp u
  exact ⟨j,l,p⟩

end IU1634.Internal
