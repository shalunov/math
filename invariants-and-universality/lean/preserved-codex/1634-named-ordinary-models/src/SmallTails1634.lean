import GraphPower1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {P R : InternalForcing M} {a b c t O H τ r X : ZFSet.{u}}

include B in
theorem Above.small_tail (h : Above P R) (k : Chain P b) (s : Square M b)
    (m : AtMost M b X) (z : R.carrier ⊆ prod P.carrier X) : Chain R b := by
  have r := Ranked.subset B (Ranked.mul B k.ranked (s.rank m.1 m.2)) R.carrier_mem z
  refine ⟨r,?_⟩
  intro D dm d
  let Y := relation X R.carrier (fun x z => z ∈ D ∧ ∃ p ∈ M, z = pair p x)
  have ym : Y ∈ M := B.rel m.1 R.carrier_mem (by internal_def)
  apply s.union B R.carrier_mem m.1 ym (Ranked.mul B r (s.rank s.mem (B.idBound s.mem)))
    m.2 _ dm d.1
  · intro y u
    obtain ⟨p,i,x,j,e⟩ := mem_prod.mp (z (d.1 u))
    exact ⟨_,j,rel_mem.mpr ⟨j,d.1 u,u,p,B.transitive P.carrier_mem i,e⟩⟩
  intro x i
  have xm := B.transitive m.1 i
  let E := ZFSet.sep (fun p => pair p x ∈ D) P.carrier
  have em : E ∈ M := B.sep P.carrier_mem (by internal_def)
  have sub : E ⊆ P.carrier := fun _ l => (mem_sep.mp l).1
  have bound : Below M E b := by
    apply k.limit E em
    refine ⟨sub,?_⟩
    intro p q u v w l r
    let y : R.Conditions := ⟨_,d.1 (mem_sep.mp u).2⟩
    let t : R.Conditions := ⟨_,d.1 (mem_sep.mp v).2⟩
    obtain ⟨a,j,e⟩ := h.move y p w x rfl l
    obtain ⟨b,k,f⟩ := h.move t q w x rfl r
    have eq : b = a := Subtype.ext (f.trans e.symm)
    have b' := d.2 y t (mem_sep.mp u).2 (mem_sep.mp v).2 a j (eq ▸ k)
    exact Subtype.ext (pair_inj.mp (congrArg Subtype.val b' : pair p.val x = pair q.val x)).1
  let F := ZFSet.sep (fun y => y ∈ D) (prod E {x})
  have lm := singleton_in B.space xm
  have fm : F ∈ M := B.sep (B.space.prod em lm) (by internal_def)
  have a' : AtMost M b E := ⟨em,bound⟩
  have w := a'.times B ⟨lm,B.singleton_bound s xm⟩ s
  refine ⟨_,fm,fun _ t => d.1 (mem_sep.mp t).2,
    (w.subset B s.mem fm (fun _ u => (mem_sep.mp u).1)).2,?_⟩
  intro y j e
  obtain ⟨_,_,u,p,_,rfl⟩ := rel_mem.mp e
  exact mem_sep.mpr ⟨pair_mem_prod.mpr
    ⟨mem_sep.mpr ⟨(pair_mem_prod.mp (z j)).1,u⟩,mem_singleton.mpr rfl⟩,u⟩

variable {D : Plain M a b c} (v : Levels M l a b c t) (C : Comparison D O H)

include B v C in
theorem tail_chains (k : Chain C.graph b) (A : Continuation C τ r) :
    Chain C.full b ∧ Chain A.full b := by
  have s := (v.steps B).2.1
  have w : AtMost M b D.add.carrier := ⟨D.add.carrier_mem,s.cohen_size B D.reals⟩
  refine ⟨C.ending.above.small_tail B k (s.square B) w (by rw [C.ending.carrier]),
    A.above.small_tail B k (s.square B) (records_size B s) ?_⟩
  rw [A.pair.carrier]
  exact fun _ m => (mem_sep.mp m).1

end IU1634.Internal
