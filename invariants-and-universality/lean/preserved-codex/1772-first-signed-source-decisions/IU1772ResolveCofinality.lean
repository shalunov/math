import IU1772ResolveLadders
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 4800000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed
open IUActualGroundForcing ZFSet
variable {M D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {P : InternalForcing M}


namespace Fusion
variable {d h l s Z I B₀ : ZFSet.{u}}

theorem cofinal_ladder (W : Space M) (hn : Indexed M n) (reg : Regular M n)
    (hz : z ∈ M) (o : OrdinalSet z) (fm : f ∈ M) (fn : IsFunc n z f)
    (asc : Ascending n f) (co : ∀ y ∈ z, ∃ j ∈ n, ∃ w, pair j w ∈ f ∧ y ∈ w) :
    Cof M z n := by
  refine ⟨reg.1.1,⟨_,fm,fn,?_⟩,?_⟩
  · intro y hy
    obtain ⟨j,k,w,e,l⟩ := co y hy
    exact ⟨j,k,w,(pair_mem_prod.mp (fn.1 e)).2,e,.inr l⟩
  rintro I hi ⟨g,gm,gn,up⟩
  let R := pairSep (fun i j => ∃ y ∈ z, pair i y ∈ g ∧ ∃ w ∈ z, pair j w ∈ f ∧ y ∈ w) I n
  have v := (two gm fm).cons hz
  have im := W.down hn.1 hi
  have rm : R ∈ M := relation W im hn.1 v _
    (Test.someIn W (parameter v 0).up.up
      ((Test.edge W Slot.new.up.up Slot.new (parameter v 1).up.up.up).and
        (Test.someIn W (parameter v 0).up.up.up
          ((Test.edge W Slot.new.up.up Slot.new (parameter v 2).up.up.up.up).and
            (Test.mem Slot.new.up Slot.new)))))
  obtain ⟨G,Gm,one,sub,full⟩ := choose_relation W im hn rm
  apply reg.2.2.2 _ hi
  refine ⟨_,inter_mem W Gm (W.prod im hn.1),⟨fun _ e => (mem_inter.mp e).2,?_⟩,?_⟩
  · intro i l
    obtain ⟨y,k,_⟩ := gn.2 _ l
    have yz := (pair_mem_prod.mp (gn.1 k)).2
    obtain ⟨j,u,w,e,b⟩ := co y yz
    obtain ⟨a,h,r⟩ := full _ l _ u
      (rel_pair.mpr ⟨l,u,y,yz,k,w,(pair_mem_prod.mp (fn.1 e)).2,e,b⟩)
    exact ⟨a,mem_inter.mpr ⟨r,pair_mem_prod.mpr ⟨l,h⟩⟩,
      fun _ m => one _ _ _ (mem_inter.mp m).1 r⟩
  intro j k
  obtain ⟨a,e,_⟩ := fn.2 _ k
  have az := (pair_mem_prod.mp (fn.1 e)).2
  obtain ⟨i,l,y,yz,p,h⟩ := up a az
  obtain ⟨s,u,w,b,c⟩ := co y yz
  obtain ⟨m,mn,r⟩ := full _ l _ u
    (rel_pair.mpr ⟨l,u,y,yz,p,w,(pair_mem_prod.mp (fn.1 b)).2,b,c⟩)
  obtain ⟨_,_,d,_,d',v',vz,q,lt⟩ := rel_pair.mp (sub _ _ r)
  obtain ⟨_,_,unique⟩ := gn.2 _ l
  have eq := (unique _ d').trans (unique _ p).symm
  have av : a ∈ v' := by
    subst d
    rcases h with rfl|h
    · exact lt
    exact o.2.1 _ vz _ lt _ h
  refine ⟨i,l,m,mn,mem_inter.mpr ⟨r,pair_mem_prod.mpr ⟨l,mn⟩⟩,?_⟩
  rcases reg.1.1.2.2 _ k _ mn with a'|a'|a'
  · exact .inr a'
  · exact .inl a'
  exact (mem_asymm av (asc _ k _ a' _ _ q e)).elim

theorem limit_ladder (W : Space M) (hn : Indexed M n) (reg : Regular M n)
    (dn : D ∈ n) (hi : i ∈ D) (ht : t ∈ M) (rt : Regular M t) (nt : n ∈ t)
    (fm : f ∈ M) (fn : IsFunc n t f) (asc : Ascending n f) :
    ∃ z ∈ t, Cof M z n ∧ (∀ j y, pair j y ∈ f → y ∈ z) ∧
      (∀ y ∈ z, ∃ j ∈ n, ∃ w, pair j w ∈ f ∧ y ∈ w) := by
  have o := rt.1.1
  obtain ⟨z,⟨zt,b,least⟩,_⟩ := o.least (bounded_func rt nt fm fn)
  have low (j y) (e : pair j y ∈ f) := b _ (pair_mem_prod.mp (fn.1 e)).1 _ e
  have co (y) (hy : y ∈ z) : ∃ j ∈ n, ∃ w, pair j w ∈ f ∧ y ∈ w := by
    have no := least y hy
    push Not at no
    obtain ⟨j,k,v,e,l⟩ := no
    obtain ⟨m,h,jm⟩ := larger W (W.down hn.1 dn) dn hi hn.1 reg k
    obtain ⟨w,p,_⟩ := fn.2 _ h
    have vw := asc _ h _ jm _ _ e p
    refine ⟨m,h,w,p,?_⟩
    rcases (o.sub zt).2.2 _ hy _ (low _ _ e) with u|u|u
    · exact o.2.1 _ (pair_mem_prod.mp (fn.1 p)).2 _ vw _ u
    · exact u.symm ▸ vw
    exact (l u).elim
  refine ⟨z,zt,cofinal_ladder W hn reg (W.down ht zt) (o.sub zt) fm ⟨?_,fn.2⟩ asc co,low,co⟩
  intro v hv
  obtain ⟨j,hj,w,_,rfl⟩ := mem_prod.mp (fn.1 hv)
  exact pair_mem_prod.mpr ⟨hj,low _ _ hv⟩

end Fusion

end MixedBV.Ground.Relative.Native.Signed
end
