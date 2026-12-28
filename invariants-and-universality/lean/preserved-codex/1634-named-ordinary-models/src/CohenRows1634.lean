import RowLift1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {P Q R : InternalForcing M} {V I X : ZFSet.{u}}
    (w : IsProduct P Q R) (f : IsCohen M V omega Q)

def CLevel (M k z : ZFSet.{u}) :=
  ∃ i ∈ M, ∃ n ∈ M, k = pair i n ∧ ∃ y ∈ M, z = pair i y ∧
    ∃ p ∈ M, ∃ q ∈ M, y = pair p q ∧ Width M q n

include B w f in
theorem cohen_row_width (u : CompatibleRow R I X) :
    HomogeneousWidth P X (prod I omega) (relation (prod I omega) X (CLevel M))
      (relation P.carrier X (ActiveRecord M P.orderCode)) := by
  intro k i
  obtain ⟨a,_,n,l,rfl⟩ := mem_prod.mp i
  refine ⟨clashBound (n : Set ZFSet.{u}).ncard,?_⟩
  intro p S m j
  rcases S.eq_empty_or_nonempty with rfl|⟨z,s⟩
  · simp
  have aux (z) (e : z ∈ S) : ∃ q : Q.Conditions, ∃ r : P.Conditions,
      z = pair a (pair r.val q.val) ∧ Width M q.val n ∧ P.le p r := by
    obtain ⟨_,_,_,_,_,_,eq,_,_,rfl,_,_,_,_,rfl,y⟩ := rel_mem.mp (j _ e).2.1
    obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
    have b := (pair_mem_prod.mp (u.1 (j _ e).1)).2
    rw [w.carrier] at b
    obtain ⟨i,t⟩ := pair_mem_prod.mp b
    exact ⟨⟨_,t⟩,⟨_,i⟩,rfl,y,active_entry (rel_mem.mp (j _ e).2.2).2.2 rfl⟩
  obtain ⟨q,r,_⟩ := aux z s
  let _ : Nonempty Q.Conditions := ⟨q⟩
  let _ : Nonempty P.Conditions := ⟨r⟩
  choose! F T e wid le using aux
  refine cohen_width_bound B f l S F m wid ?_
  intro x i y t ne v o b
  have a' := u.2 a _ _ ((e x i) ▸ (j x i).1) ((e y t) ▸ (j y t).1) _
    (w.pack p v).property ((w.order _ _ _ _).mpr ⟨le x i,o⟩) ((w.order _ _ _ _).mpr ⟨le y t,b⟩)
  exact ne ((e _ i).trans ((pair_inj.mpr ⟨rfl,a'⟩).trans (e _ t).symm))

include B w f in
theorem IsProduct.rows (d : ClosedIn P) {J : Set P.Conditions} (j : Generic P J) :
    RowBound P R J := by
  intro I X i x u
  have a := B.omega_square
  have k := i.times B (a.self B) a
  let T := relation (prod I omega) X (CLevel M)
  let L := relation P.carrier X (ActiveRecord M P.orderCode)
  have tm : T ∈ M := B.rel k.1 x.1 (by unfold CLevel Width Coding; internal_def)
  have o := P.order_mem
  have lm : L ∈ M := B.rel P.carrier_mem x.1 (by unfold ActiveRecord; internal_def)
  have y : LocalVis P X (prod I omega) T L := by
    refine ⟨x,k,tm,lm,?_,?_,cohen_row_width B w f u⟩
    · intro z b
      obtain ⟨t,r,h,s,rfl⟩ := mem_prod.mp (u.1 b)
      have hs := R.down R.carrier_mem s
      rw [w.carrier] at s
      obtain ⟨p,l,q,m,rfl⟩ := mem_prod.mp s
      have qm := Q.down Q.carrier_mem m
      obtain ⟨n,j,g⟩ := B.width qm (f.finite ⟨q,m⟩)
      have sn := pair_mem_prod.mpr ⟨r,j⟩
      exact ⟨_,sn,rel_mem.mpr ⟨sn,b,_,B.transitive i.1 r,_,B.transitive B.nat j,rfl,
        _,hs,rfl,_,P.down P.carrier_mem l,_,qm,rfl,g⟩⟩
    intro p q l z a b
    obtain ⟨_,_,_,m,_,n,e,_,t,_,v,f,j⟩ := rel_mem.mp b
    exact rel_mem.mpr ⟨q.property,a,_,m,_,n,e,_,t,_,v,f,order_mid P l j⟩
  obtain ⟨_,_,Y,m,s,_,e⟩ := y.capture B d j
  exact ⟨Y,m,s,fun q a _ t u => e q a _ t (rel_mem.mpr ⟨q.property,t,u⟩)⟩

end IU1634.Internal
