import OrdinalSequences1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {P Q R : InternalForcing M} {a b c t : ZFSet.{u}}

include B in
theorem Chain.factor (J : IsProduct P Q R) (d : Chain R a)
    (r : Ranked M P.carrier) (ha : a ∈ M) (q : Q.Conditions) : Chain P a := by
  refine ⟨r,fun D m k => ?_⟩
  have u := Q.down Q.carrier_mem q.property
  let E := prod D ({q.val} : ZFSet.{u})
  have em := B.space.prod m (singleton_in B.space u)
  have e (p : P.Conditions) (s : Q.Conditions) :
      (J.pack p s).val ∈ E ↔ p.val ∈ D ∧ s.val = q.val := by
    exact pair_mem_prod.trans (and_congr_right fun _ => mem_singleton)
  have h : AntichainIn R E := by
    constructor
    · intro z w
      obtain ⟨x,a,y,b,rfl⟩ := mem_prod.mp w
      rw [J.carrier]
      exact pair_mem_prod.mpr ⟨k.1 a,(mem_singleton.mp b).symm ▸ q.property⟩
    intro p s a b z v t
    obtain ⟨i,j,rfl⟩ := J.unpack p
    obtain ⟨i',j',rfl⟩ := J.unpack s
    obtain ⟨x,y,rfl⟩ := J.unpack z
    obtain ⟨l,g⟩ := (e i j).mp a
    obtain ⟨l',g'⟩ := (e i' j').mp b
    have w := k.2 i i' l l' x ((J.order _ _ _ _).mp v).1 ((J.order _ _ _ _).mp t).1
    exact Subtype.ext (pair_inj.mpr ⟨congrArg Subtype.val w,g.trans g'.symm⟩)
  have lm : relation D E (fun x z => z = pair x q.val) ∈ M :=
    B.rel m em (by internal_def)
  refine B.compose m ha ⟨_,lm,⟨fun _ w => (mem_sep.mp w).1,?_⟩,?_⟩ (d.limit _ em h)
  · intro x a
    exact ⟨_,rel_mem.mpr ⟨a,pair_mem_prod.mpr ⟨a,mem_singleton.mpr rfl⟩,rfl⟩,
      fun _ b => (rel_mem.mp b).2.2⟩
  intro x y z a b
  exact (pair_inj.mp ((rel_mem.mp a).2.2.symm.trans (rel_mem.mp b).2.2)).1

include B in
theorem prep_arithmetic (v : Levels M l a b c t) (D : FirstStages M a c t)
    {G : Set D.full.Conditions} (g : Generic D.full G) :
    let N := extension D.prep (D.m3.left G)
    Chain D.prep a ∧ Next N omega a ∧ Next N a b ∧ Next N b c ∧
      PowerSize N omega a ∧ ∃ W, Sequences N omega c W ∧ EqualSize N W c := by
  obtain ⟨q,q'⟩ := D.m3.project (B.axioms.basic.checkFragment D.full).toGroundBase g
  have inc := stock_in_extension D.prep q B.axioms.basic
  obtain ⟨r,_⟩ := q'.nonempty
  obtain ⟨ha,p,old⟩ := second_stage B v D g
  obtain ⟨nb,nc⟩ := first_higher B v D g
  have fb := D.m3.above.no_collapse B g v.second.1 nb
  have fc := D.m3.above.no_collapse B g v.third.1 nc
  rw [D.m3.project_eq g] at fb fc
  obtain ⟨W,d,F,m,k⟩ := (v.steps B).2.2.sequences B
  refine ⟨(first_chain B v D).factor B D.m3 (B.prep_rank v D.m2) v.first.1 r,ha,
    (successor_iff B.axioms q v.second.2.1).mpr fb,
    (successor_iff B.axioms q v.third.2.1).mpr fc,p,W,⟨inc d.1,?_⟩,F,inc m,k⟩
  intro f
  rw [d.2]
  exact ⟨fun h => ⟨inc h.1,h.2⟩,fun h =>
    ⟨old _ B.nat (B.idBound B.nat) _ v.third.1 f h.1 h.2,h.2⟩⟩

end IU1634.Internal
