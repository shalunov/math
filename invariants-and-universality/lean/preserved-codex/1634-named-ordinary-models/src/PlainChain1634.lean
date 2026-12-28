import BlockConflict1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {P Q R : InternalForcing M} (J : IsProduct P Q R)
    {a b c t : ZFSet.{u}}

include B J in
theorem Chain.left_small (h : Chain Q b) (s : Square M b) (p : Below M P.carrier b) :
    Chain R b := by
  have pm := P.carrier_mem
  have qm := Q.carrier_mem
  have rm := R.carrier_mem
  have r : Ranked M R.carrier := J.carrier.symm ▸ Ranked.mul B (s.rank pm p) h.ranked
  refine ⟨r,?_⟩
  intro D dm d
  let Y := relation P.carrier R.carrier (fun x z => z ∈ D ∧ ∃ q ∈ M, z = pair x q)
  have ym : Y ∈ M := B.rel pm rm (by internal_def)
  apply s.union B rm pm ym (Ranked.mul B r (s.rank s.mem (B.idBound s.mem))) p _ dm d.1
  · intro z u
    obtain ⟨x,i,y,j,e⟩ := mem_prod.mp (J.carrier ▸ d.1 u : z ∈ prod P.carrier Q.carrier)
    exact ⟨_,i,rel_mem.mpr ⟨i,d.1 u,u,y,B.transitive qm j,e⟩⟩
  intro x i
  let a : P.Conditions := ⟨x,i⟩
  have xm := B.transitive pm i
  let E := ZFSet.sep (fun y => pair x y ∈ D) Q.carrier
  have em : E ∈ M := B.sep qm (by internal_def)
  have sub : E ⊆ Q.carrier := fun _ l => (mem_sep.mp l).1
  have k : Below M E b := by
    apply h.limit E em
    refine ⟨sub,?_⟩
    intro u v e f w l r
    have t := d.2 (J.pack a u) (J.pack a v) (mem_sep.mp e).2 (mem_sep.mp f).2 (J.pack a w)
      ((J.order _ _ _ _).mpr ⟨P.refl a,l⟩) ((J.order _ _ _ _).mpr ⟨P.refl a,r⟩)
    exact Subtype.ext (pair_inj.mp (congrArg Subtype.val t :
      pair x u.val = pair x v.val)).2
  have m := singleton_in B.space xm
  refine ⟨_,B.space.prod m em,?_,s.mul B m em (B.singleton_bound s xm) k,?_⟩
  · intro z j
    obtain ⟨_,u,_,v,rfl⟩ := mem_prod.mp j
    rw [J.carrier,mem_singleton.mp u]
    exact pair_mem_prod.mpr ⟨i,sub v⟩
  intro z _ y
  obtain ⟨_,v,e,q,_,rfl⟩ := rel_mem.mp y
  rw [J.carrier] at v
  exact pair_mem_prod.mpr ⟨mem_singleton.mpr rfl,mem_sep.mpr ⟨(pair_mem_prod.mp v).2,e⟩⟩

include B in
theorem plain_chain (v : Levels M l a b c t) (D : Plain M a b c) : Chain D.full b :=
  (locked_chain B v D.q).left_small B D.last (v.steps B).2.2.base
    ((v.steps B).2.1.cohen_size B D.reals)

include B in
theorem plain_third (v : Levels M l a b c t) (D : Plain M a b c)
    {G : Set D.full.Conditions} (g : Generic D.full G) : NoCollapse D.full G c :=
  (plain_chain B v D).preserve B v.second.1 (v.steps B).2.2 (B.idBound v.second.1) g

end IU1634.Internal
