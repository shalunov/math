import CohenRoot1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {N D X V r p : ZFSet.{u}} (U : TransitiveZFC N) (inc : M ⊆ N)
    {Q : InternalForcing M} (w : IsCohen M X omega Q)

def SharedOutside (X r p q : ZFSet.{u}) :=
  ∃ x ∈ X, ∃ a ∈ digits, ∃ b ∈ digits, pair x a ∈ p ∧ pair x a ∉ r ∧
    pair x b ∈ q ∧ pair x b ∉ r

def PetalGraph (X V r : ZFSet.{u}) :=
  relation V V (fun p q => p = q ∨ SharedOutside X r p q)

include B U inc in
theorem petal_graph_in (vm : V ∈ N) (xm : X ∈ M) (rm : r ∈ N) :
    PetalGraph X V r ∈ N := by
  have u := U.toSpace
  have a := (two (inc xm) rm).cons (inc B.bits)
  have t := (a.cons vm).cons vm
  exact relation_mem u vm vm a (by unfold SharedOutside; space_def u t)

include B U inc w in
theorem petal_row_small (h : RootFamily N D V r) (s : D ⊆ Q.carrier)
    (xm : X ∈ M) (j : p ∈ V) :
    ColumnCover N V (PetalGraph X V r) p := by
  obtain ⟨vm,sub,_,rm,_,star⟩ := h
  obtain ⟨pm,d,dm,_,m,f⟩ := (w.cond p).mp (s (sub j))
  have u := U.toSpace
  have em := B.transitive B.nat omega_zero
  let I : ZFSet.{u} := insert ∅ (prod d digits)
  have im := insert_in B.space em (B.space.prod dm B.bits)
  have k : (digits.{u} : Set ZFSet.{u}).Finite := by
    change (({∅,one} : ZFSet.{u}) : Set ZFSet.{u}).Finite
    rw [coe_insert,coe_singleton]
    exact (Set.finite_singleton _).insert _
  have sm : (I : Set ZFSet.{u}).Finite := by
    unfold I
    rw [coe_insert]
    apply Set.Finite.insert
    apply (((finite_domain m).prod k).image (fun z => pair z.1 z.2)).subset
    intro z b
    obtain ⟨x,a,y,c,rfl⟩ := mem_prod.mp b
    exact ⟨(x,y),⟨a,c⟩,rfl⟩
  obtain ⟨L,lm,l⟩ := B.finite_bound im sm
  let E := PetalGraph X V r
  have g := petal_graph_in B U inc vm xm rm
  let A := ZFSet.sep (fun q => pair p q ∈ E) V
  have a := two g (inc pm)
  have am : A ∈ N := coded u vm a (by space_def u a)
  refine ⟨A,am,?_,fun _ t b => mem_sep.mpr ⟨t,b⟩⟩
  let T := relation I A (fun z q => (z = ∅ ∧ q = p) ∨
    (¬ z = ∅ ∧ z ∉ r ∧ z ∈ q))
  have b := (two (inc em) (inc pm)).cons rm
  have t := (b.cons am).cons (inc im)
  have tm : T ∈ N := relation_mem u (inc im) am b (by space_def u t)
  apply small_columns B U inc am (inc im) tm ⟨L,inc lm,l⟩
  · intro q o
    rcases (rel_mem.mp (mem_sep.mp o).2).2.2 with e|c
    · have z : ∅ ∈ I := mem_insert _ _
      exact ⟨_,z,rel_mem.mpr ⟨z,o,.inl ⟨rfl,e.symm⟩⟩⟩
    obtain ⟨x,_,a,_,b,c,h,_,v,l⟩ := c
    have z : pair x b ∈ I := mem_insert_iff.mpr (.inr
      (pair_mem_prod.mpr ⟨(pair_mem_prod.mp (f.1 h)).1,c⟩))
    have ne : pair x b ≠ ∅ := fun e => notMem_empty _ (e ▸
      (show ({x} : ZFSet.{u}) ∈ pair x b from mem_insert _ _))
    exact ⟨_,z,rel_mem.mpr ⟨z,o,.inr ⟨ne,l,v⟩⟩⟩
  intro z l
  by_cases e : z ≠ ∅ ∧ z ∉ r
  · have zn := u.down (inc im) l
    have q := two zn vm
    have c : WithLiteral V z ∈ N := coded u vm q (by space_def u q)
    refine ⟨_,c,star z zn e.2,?_⟩
    intro x o i
    exact mem_sep.mpr ⟨(mem_sep.mp o).1,((rel_mem.mp i).2.2.resolve_left
      (fun a => e.1 a.1)).2.2⟩
  obtain ⟨H,y,f⟩ := B.singleton_bound B.omega_square pm
  refine ⟨_,inc (singleton_in B.space pm),⟨H,inc y,f⟩,?_⟩
  intro x _ b
  exact mem_singleton.mpr (((rel_mem.mp b).2.2.resolve_right
    (fun t => e ⟨t.1,t.2.1⟩)).2)

end IU1634.Internal
