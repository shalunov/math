import IU1772ResolveCofinality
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

theorem small_bound (W : Space M) (ht : Indexed M t) (rt : Regular M t)
    (ha : a ∈ M) (sub : a ⊆ t) (sm : SmallIn M t a) :
    ∃ k ∈ t, a ⊆ k := by
  obtain ⟨I,it,_,F,fm,fn,inj⟩ := sm
  have im := W.down ht.1 it
  let R := pairSep (fun j x => pair x j ∈ F ∨ ∀ y ∈ a, pair y j ∉ F) I t
  have v := two fm ha
  have rm : R ∈ M := relation W im ht.1 v _
    ((Test.edge W Slot.new Slot.new.up (parameter v 0).up.up).or
      (Test.every W (parameter v 1).up.up
        (Test.edge W Slot.new Slot.new.up.up (parameter v 0).up.up.up).not))
  obtain ⟨G,gm,one,h,all⟩ := choose_relation W im ht rm
  have g : IsFunc I t (part I t G) := by
    refine ⟨fun _ e => (mem_inter.mp e).2,?_⟩
    intro j hj
    have ex : ∃ x ∈ t, pair j x ∈ R := by
      by_cases l : ∃ y ∈ a, pair y j ∈ F
      · obtain ⟨y,k,b⟩ := l
        exact ⟨_,sub k,rel_pair.mpr ⟨hj,sub k,.inl b⟩⟩
      exact ⟨_,it,rel_pair.mpr ⟨hj,it,.inr (fun y k m => l ⟨y,k,m⟩)⟩⟩
    obtain ⟨x,k,b⟩ := ex
    obtain ⟨y,u,c⟩ := all j hj x k b
    exact ⟨_,part_pair.mpr ⟨c,hj,u⟩,fun _ e => one _ _ _ (part_pair.mp e).1 c⟩
  obtain ⟨k,kt,b⟩ := bounded_func rt it (inter_mem W gm (W.prod im ht.1)) g
  refine ⟨k,kt,?_⟩
  intro x hx
  obtain ⟨j,p,_⟩ := fn.2 x hx
  have ji := (pair_mem_prod.mp (fn.1 p)).2
  obtain ⟨y,q,_⟩ := g.2 _ ji
  have r := (rel_pair.mp (h _ _ (part_pair.mp q).1)).2.2.resolve_right (fun l => l _ hx p)
  exact inj _ _ _ r p ▸ b j ji y q

theorem tier_bound (W : Space M) (hypM : Hyp M D L) (ht : Indexed M t)
    (rt : Regular M t) (ha : a ∈ M) (hf : f ∈ M) (u : Tier M e t t a f) :
    ∃ k ∈ t, ∀ j y, pair j y ∈ f → y ∈ k := by
  obtain ⟨I,it,_,F,fm,fn,inj⟩ := u.2.2.1
  have im := W.down ht.1 it
  let R := pairSep (fun i x => ∃ j ∈ a, pair j i ∈ F ∧ pair j x ∈ f) I t
  have v := (two fm hf).cons ha
  have rm : R ∈ M := relation W im ht.1 v _
    (Test.someIn W (parameter v 0).up.up
      ((Test.edge W Slot.new Slot.new.up.up (parameter v 1).up.up.up).and
        (Test.edge W Slot.new Slot.new.up (parameter v 2).up.up.up)))
  have sm (i) (hi : i ∈ I) : SmallIn M t (payload t R i) := by
    have m := payload_mem' W ht.1 rm (W.down im hi)
    by_cases old : ∃ j ∈ a, pair j i ∈ F
    · obtain ⟨j,k,l⟩ := old
      refine small_sub W ht.1 (u.2.2.2 _ (u.1 k)).2 m ?_
      intro y h
      obtain ⟨_,yt,d,_,b,c⟩ := rel_pair.mp (payload_iff.mp h).2
      exact payload_iff.mpr ⟨yt,inj _ _ _ b l ▸ c⟩
    refine small_sub W ht.1 (SmallIn.empty (empty_mem W ht.1) (rt.1.1.sub it) it) m ?_
    intro y h
    obtain ⟨_,_,d,k,b,_⟩ := rel_pair.mp (payload_iff.mp h).2
    exact (old ⟨d,k,b⟩).elim
  obtain ⟨k,kt,b⟩ := small_bound W ht rt (collect_mem W ht.1 im rm)
    (fun _ k => (collect_iff.mp k).1) (regular_sum W hypM ht rt ht rm it sm)
  refine ⟨k,kt,?_⟩
  intro j y l
  obtain ⟨ja,yt⟩ := pair_mem_prod.mp (u.2.1 l)
  obtain ⟨i,p,_⟩ := fn.2 _ ja
  have h := (pair_mem_prod.mp (fn.1 p)).2
  exact b (collect_iff.mpr ⟨yt,i,h,rel_pair.mpr ⟨h,yt,j,ja,p,l⟩⟩)

end Fusion

end MixedBV.Ground.Relative.Native.Signed
end
