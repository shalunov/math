import SecondGeneric1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {P Q R : InternalForcing M} {N X Y Z F A D i : ZFSet.{u}}
    (U : Space N) (inc : M ⊆ N) (h : IsCohen M X omega Q)

include B in
theorem finite_from_ground (s : Y ⊆ M) (k : (Y : Set ZFSet.{u}).Finite) : Y ∈ M := by
  have a (S : Set ZFSet.{u}) (f : S.Finite) (b : ∀ i ∈ S, i ∈ M) :
      ∃ T ∈ M, (T : Set ZFSet.{u}) = S := by
    induction S, f using Set.Finite.induction_on with
    | empty => exact ⟨_,B.transitive B.nat omega_zero,coe_empty⟩
    | @insert x S _ _ ih =>
      obtain ⟨T,tm,t⟩ := ih (fun _ j => b _ (Set.mem_insert_of_mem _ j))
      exact ⟨_,insert_in B.space (b x (Set.mem_insert _ _)) tm,by rw [coe_insert,t]⟩
  obtain ⟨T,tm,t⟩ := a _ k (fun _ j => s j)
  exact (show T = Y from ZFSet.ext fun z => Set.ext_iff.mp t z) ▸ tm

include B h in
theorem cohen_absolute (xm : X ∈ M) : IsCohen N X omega (inModel Q U inc) := by
  refine ⟨?_,h.order⟩
  intro q
  change q ∈ Q.carrier ↔ _
  rw [h.cond]
  constructor
  · rintro ⟨m,d,dm,r,⟨i,k,f,fm,u⟩,s⟩
    exact ⟨inc m,d,inc dm,r,⟨i,k,f,inc fm,u⟩,s⟩
  rintro ⟨_,d,_,r,k,s⟩
  have df := finite_domain k
  have dm := finite_from_ground B (Y := d) (fun _ a => B.transitive xm (r a)) df
  have qm : q ∈ M := by
    have digit : (digits.{u} : Set ZFSet.{u}).Finite := by
      change (({∅,one} : ZFSet.{u}) : Set ZFSet.{u}).Finite
      rw [coe_insert,coe_singleton]
      exact (Set.finite_singleton _).insert _
    refine finite_from_ground B (fun _ a => B.transitive (B.space.prod dm B.bits) (s.1 a))
      (((df.prod digit).image (fun u => pair u.1 u.2)).subset ?_)
    intro z hz
    obtain ⟨x,i,y,j,rfl⟩ := mem_prod.mp (s.1 hz)
    exact ⟨(x,y),⟨i,j⟩,rfl⟩
  exact ⟨qm,d,dm,r,B.finite_small dm df,s⟩

include B h in
theorem antichain_fiber (w : AntichainIn (inModel Q U inc) D) (j : i ∈ omega) :
    ∃ A ∈ M, Below M A omega ∧ A ⊆ Q.carrier ∧ ∀ q ∈ D, Width M q i → q ∈ A := by
  let S := {q : Q.Conditions | q.val ∈ D ∧ Width M q.val i}
  have s : S.Finite := by
    by_contra bad
    let n := clashBound (i : Set ZFSet.{u}).ncard
    obtain ⟨T,r,e⟩ := (show S.Infinite from bad).exists_subset_ncard_eq (n+1)
    refine Nat.not_succ_le_self n (e.2.ge.trans
      (cohen_width_bound B h j T id e.1 (fun _ k => (r k).2) ?_))
    intro p u q v a z b c
    exact a (w.2 p q (r u).1 (r v).1 z b c)
  obtain ⟨A,am,b,e⟩ := finite_condition_set B S s
  have f : (A : Set ZFSet.{u}).Finite := (s.image (fun x : Q.Conditions => x.val)).subset fun z => (e z).mp
  exact ⟨A,am,B.finite_bound am f,b,fun q u k => (e q).mpr ⟨⟨q,w.1 u⟩,⟨u,k⟩,rfl⟩⟩


include B h in
theorem cohen_ccc_inside (q : Ranked M Q.carrier) (m : D ∈ N)
    (w : AntichainIn (inModel Q U inc) D) : Below N D omega := by
  let W := relation omega Q.carrier (fun i p => Width M p i)
  have wm : W ∈ M := B.rel B.nat q.1 (by unfold Width Coding; internal_def)
  obtain ⟨Y,⟨ym,k,km,o,F,fm,e⟩,un,a⟩ := cover_catalog B q
  obtain ⟨L,lm,l,j⟩ := column_choice U m (inc B.nat) (inc B.nat) (inc wm)
    (inc ym) (inc km) o.1.1 ⟨F,inc fm,e⟩ (by
      intro i b
      obtain ⟨A,am,r,s,f⟩ := antichain_fiber B U inc h w b
      obtain ⟨E,t,u⟩ := a A ⟨am,r⟩ s
      exact ⟨_,t,fun z v y => u _ (f z v (rel_mem.mp y).2.2)⟩)
  obtain ⟨J,jm,r⟩ := B.grid_small
  obtain ⟨A,am,small,sub⟩ := column_index U m (inc B.nat) (inc B.nat) (inc wm)
    (inc ym) lm l un j B.natInfinite.1.1 ⟨J,inc jm,r⟩
  have b : D ⊆ A := by
    intro p i
    have d : p ∈ Q.carrier := w.1 i
    obtain ⟨n,t,v⟩ := B.width (B.transitive q.1 d) (h.finite ⟨_,d⟩)
    exact sub n t p i (rel_mem.mpr ⟨t,d,v⟩)
  have u : relation D A (fun x y => x = y) ∈ N :=
    relation_mem U m am (two m am) (Test.eq Slot.new.up Slot.new)
  exact least_index U m am (inc B.nat) B.natInfinite.1.1 small u
    (fun _ i => ⟨_,b i,rel_mem.mpr ⟨i,b i,rfl⟩⟩)
    (fun _ _ _ x y => (rel_mem.mp x).2.2.trans (rel_mem.mp y).2.2.symm)

end IU1634.Internal
