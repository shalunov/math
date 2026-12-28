import SmallTails1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {X F : ZFSet.{u}}

def InitialPart (M F n D : ZFSet.{u}) :=
  ∀ x ∈ M, x ∈ D → ∃ i ∈ M, i ∈ n ∧ pair x i ∈ F

include B in
theorem finite_part (f : Injects X omega F) (S : Set ZFSet.{u}) (h : S.Finite)
    (t : S ⊆ (X : Set ZFSet.{u})) :
    ∃ n ∈ omega, ∀ x ∈ S, ∃ i ∈ M, i ∈ n ∧ pair x i ∈ F := by
  have o := B.natInfinite.1.1
  induction S,h using Set.Finite.induction_on with
  | empty => exact ⟨_,omega_zero,fun _ a => a.elim⟩
  | @insert x S _ _ ih =>
    obtain ⟨n,u,g⟩ := ih (fun _ a => t (Set.mem_insert_of_mem _ a))
    obtain ⟨i,p,_⟩ := f.1.2 x (t (Set.mem_insert _ _))
    have a := (pair_mem_prod.mp (f.1.1 p)).2
    have k : ∃ r ∈ omega, i ∈ r ∧ n ⊆ r := by
      rcases o.2.2 _ a _ u with e|e|e
      · exact ⟨_,u,e,fun _ h => h⟩
      · exact ⟨_,omega_succ a,mem_insert _ _,fun _ h => mem_insert_of_mem _ (e.symm ▸ h)⟩
      exact ⟨_,omega_succ a,mem_insert _ _,fun _ h => mem_insert_of_mem _ (o.2.1 _ a _ e _ h)⟩
    obtain ⟨r,j,m,s⟩ := k
    refine ⟨_,j,?_⟩
    intro y l
    rcases Set.mem_insert_iff.mp l with rfl|b
    · exact ⟨_,B.transitive B.nat a,m,p⟩
    obtain ⟨t,d,w,z⟩ := g y b
    exact ⟨t,d,s w,z⟩

include B in
theorem AtMost.finite_sets (u : AtMost M omega X) : AtMost M omega (IU1634.Internal.fin M X) := by
  obtain ⟨xm,F,fm,f⟩ := u
  have y := fin_in B.space B.nat xm
  let T := relation omega (IU1634.Internal.fin M X) (InitialPart M F)
  have tm : T ∈ M := B.rel B.nat y (by unfold InitialPart; internal_def)
  have o := B.omega_square
  have r := o.rank xm ⟨F,fm,f⟩
  obtain ⟨A,k⟩ := B.space.power xm
  have z := Ranked.subset B (Ranked.power B r k) y (fun _ h =>
    (k.2 _).mpr ⟨(fin_mem.mp h).2.1,(fin_mem.mp h).1⟩)
  refine ⟨y,o.union B y B.nat tm (Ranked.mul B z (o.rank B.nat (B.idBound B.nat)))
    (B.idBound B.nat) ?_ y (fun _ h => h) ?_⟩
  · intro n i
    have nm := B.transitive B.nat i
    let Y := ZFSet.sep (fun D => pair n D ∈ T) (IU1634.Internal.fin M X)
    have ym : Y ∈ M := B.sep y (by internal_def)
    refine ⟨Y,ym,fun _ h => (mem_sep.mp h).1,B.finite_bound ym ?_,
      fun _ t a => mem_sep.mpr ⟨t,a⟩⟩
    let enc := fun D : ZFSet.{u} => {j | j ∈ n ∧ ∃ x ∈ D, pair x j ∈ F}
    refine Set.Finite.of_injOn (f := enc) ?_ ?_ (finite_member i).powerset
    · intro d _ j m
      exact m.1
    have aux {D E} (u : D ∈ Y) (e : enc D = enc E) : D ⊆ E := by
      intro x p
      obtain ⟨h,t⟩ := mem_sep.mp u
      obtain ⟨j,_,a,b⟩ := (rel_mem.mp t).2.2 x (B.transitive (B.transitive y h) p) p
      obtain ⟨_,x',l,w⟩ := (show j ∈ enc E from e ▸ (show j ∈ enc D from ⟨a,x,p,b⟩))
      exact f.2 _ _ _ w b ▸ l
    exact fun _ a _ b e => ZFSet.ext fun _ => ⟨fun t => aux a e t,fun t => aux b e.symm t⟩
  intro D t
  obtain ⟨s,_,w⟩ := fin_mem.mp t
  obtain ⟨n,i,h⟩ := finite_part B f _ (finite_domain w) (coe_subset_coe.mpr s)
  exact ⟨_,i,rel_mem.mpr ⟨i,t,fun x _ => h x⟩⟩

include B in
theorem open_count : AtMost M omega (opens M) := by
  have o := B.omega_square
  have n := o.self B
  have b : AtMost M omega digits := ⟨B.bits,o.digits_le B⟩
  have c := (b.times B (n.times B b o) o).finite_sets B
  exact (n.times B (n.times B c o) o).finite_sets B

end IU1634.Internal
