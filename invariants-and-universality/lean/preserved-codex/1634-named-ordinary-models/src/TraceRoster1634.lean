import TraceRecords1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a V X d : ZFSet.{u}}

include B in
theorem finite_stages (S : Set ZFSet.{u}) (h : S.Finite)
    (k : ∀ z ∈ S, ∃ i ∈ omega, ∃ x ∈ M, z = pair i x) :
    ∃ n ∈ omega, ∀ z ∈ S, ∃ i ∈ n, ∃ x ∈ M, z = pair i x := by
  have o := B.natInfinite.1.1
  induction S,h using Set.Finite.induction_on with
  | empty => exact ⟨_,omega_zero,fun _ m => m.elim⟩
  | @insert z S _ _ ih =>
    obtain ⟨n,u,g⟩ := ih (fun _ m => k _ (Set.mem_insert_of_mem _ m))
    obtain ⟨i,a,x,b,e⟩ := k z (Set.mem_insert _ _)
    have v : ∃ r ∈ omega, i ∈ r ∧ n ⊆ r := by
      rcases o.2.2 _ a _ u with e|e|e
      · exact ⟨_,u,e,fun _ h => h⟩
      · exact ⟨_,omega_succ a,mem_insert _ _,fun _ h => mem_insert_of_mem _ (e.symm ▸ h)⟩
      exact ⟨_,omega_succ a,mem_insert _ _,fun _ h => mem_insert_of_mem _ (o.2.1 _ a _ e _ h)⟩
    obtain ⟨r,j,m,s⟩ := v
    refine ⟨_,j,?_⟩
    intro y l
    rcases Set.mem_insert_iff.mp l with rfl|t
    · exact ⟨_,m,_,b,e⟩
    obtain ⟨_,v,q⟩ := g _ t
    exact ⟨_,s v,q⟩

include B in
theorem record_bounded (k : d ∈ records M V) : ∃ n ∈ omega, BoundedRecord M d n := by
  obtain ⟨b,e,_,t,rfl⟩ := mem_prod.mp k
  obtain ⟨i,u,j,v,rfl⟩ := mem_prod.mp t
  obtain ⟨s,m,h⟩ := fin_mem.mp u
  obtain ⟨z,l,q⟩ := fin_mem.mp v
  have aux {X A : ZFSet.{u}} (xm : X ∈ M) (k : X ⊆ prod omega A) (y) (i : y ∈ X) :
      ∃ n ∈ omega, ∃ x ∈ M, y = pair n x := by
    obtain ⟨a,m,b,_,rfl⟩ := mem_prod.mp (k i)
    exact ⟨_,m,_,B.transitive (B.transitive (B.transitive xm i)
      (mem_pair.mpr (.inr rfl))) (mem_pair.mpr (.inr rfl)),rfl⟩
  obtain ⟨n,i,g⟩ := finite_stages B _ ((finite_domain h).union (finite_domain q))
    (fun _ t => t.elim (aux m s _) (aux l z _))
  exact ⟨_,i,_,(fin_mem.mp e).2.1,_,m,_,l,rfl,fun _ t => g _ (.inl t),fun _ t => g _ (.inr t)⟩

structure Roster (M V X r : ZFSet.{u}) : Prop where
  mem : r ∈ M
  sub : r ⊆ prod V X
  unique : ∀ x y z, pair x y ∈ r → pair x z ∈ r → y = z
  total : ∀ d ∈ X, ∃ x ∈ V, pair x d ∈ r
  blank : ∃ x ∈ V, ∀ y, pair x y ∉ r

include B in
theorem roster_exists (k : Square M V) (u : AtMost M V X) : ∃ r, Roster M V X r := by
  have z := B.transitive B.bits zero_digit
  have o := B.transitive B.bits one_digit
  have s : AtMost M V digits :=
    ⟨B.bits,B.compose B.bits k.mem (B.finite_bound B.bits (by
      change (({∅,one} : ZFSet.{u}) : Set ZFSet.{u}).Finite
      rw [coe_insert,coe_singleton]
      exact (Set.finite_singleton _).insert _)) (k.omega_le B)⟩
  obtain ⟨F,m,f⟩ := (s.times B (u.sum B
    ⟨singleton_in B.space z,B.singleton_bound k z⟩ k) k).2
  let r := relation V X (fun i x => ∃ d ∈ M, d = pair ∅ x ∧ pair d i ∈ F)
  have rm : r ∈ M := B.rel k.mem u.1 (by internal_def)
  refine ⟨r,rm,fun _ h => (mem_sep.mp h).1,?_,?_,?_⟩
  · intro i x y h t
    obtain ⟨_,_,_,_,rfl,l⟩ := rel_mem.mp h
    obtain ⟨_,_,_,_,rfl,g⟩ := rel_mem.mp t
    exact (pair_inj.mp (f.2 _ _ _ l g)).2
  · intro x t
    obtain ⟨i,y,_⟩ := f.1.2 _ (pair_mem_prod.mpr ⟨zero_digit,mem_union.mpr (.inl t)⟩)
    have j := (pair_mem_prod.mp (f.1.1 y)).2
    exact ⟨_,j,rel_mem.mpr ⟨j,t,_,B.space.pairing z (B.transitive u.1 t),rfl,y⟩⟩
  obtain ⟨i,y,_⟩ := f.1.2 _ (pair_mem_prod.mpr
    ⟨one_digit,mem_union.mpr (.inr (mem_singleton.mpr rfl))⟩)
  refine ⟨_,(pair_mem_prod.mp (f.1.1 y)).2,?_⟩
  intro x t
  obtain ⟨_,_,_,_,rfl,g⟩ := rel_mem.mp t
  exact zero_ne_one (pair_inj.mp (f.2 _ _ _ g y)).1

end IU1634.Internal
