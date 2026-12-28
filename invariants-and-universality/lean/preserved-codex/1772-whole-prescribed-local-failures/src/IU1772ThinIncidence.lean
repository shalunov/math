import IU1772ThinSmall
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Thin
open IUActualGroundForcing ZFSet
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d h l s Z I B₀ : ZFSet.{u}}
variable {P : InternalForcing M}


theorem along (W : Space M) (hn : n ∈ M) (ha : a ∈ M) (hb : b ∈ M)
    (l : Below M a b) (s : SmallIn M n b) : SmallIn M n a := by
  obtain ⟨k,h,o,r⟩ := s
  exact ⟨k,h,o,compose_injections W ha hb (W.down hn h) l r⟩

theorem lower_size (W : Space M) (H : Hyp M D L) (hn : Indexed M n) (reg : Regular M n)
    (he : Indexed M e) (ht : Indexed M t) (am : a ∈ M) (fm : f ∈ M)
    (u : Tier M e t n a f) : SmallIn M n f := by
  obtain ⟨I,l,_,F,m,fn,inj⟩ := u.2.2.1
  have im := W.down hn.1 l
  have idx := Indexed.sub W (Indexed.product W H (Indexed.sub W he am u.1) ht) fm u.2.1
  let R := pairSep (fun i p => ∃ j ∈ a, pair j i ∈ F ∧ ∃ y ∈ t, p = pair j y) I f
  have v := (two am ht.1).cons m
  have rm : R ∈ M := relation W im fm v _
    (Test.someIn W (parameter v 1).up.up
      ((Test.edge W Slot.new Slot.new.up.up (parameter v 0).up.up.up).and
        (Test.someIn W (parameter v 2).up.up.up
          (Test.pairIs W Slot.new.up Slot.new Slot.new.up.up))))
  have sm (i) (k : i ∈ I) : SmallIn M n (payload f R i) := by
    have pm := payload_mem' W fm rm (W.down im k)
    by_cases r : ∃ j ∈ a, pair j i ∈ F
    · obtain ⟨j,b,p⟩ := r
      obtain ⟨ym,s⟩ := u.2.2.2 _ (u.1 b)
      let Y := pairSep (fun z y => z = pair j y) (payload f R i) (payload t f j)
      have w := two (W.down am b) am
      have hm : Y ∈ M := relation W pm ym w _ (Test.pairIs W (parameter w 0).up.up Slot.new Slot.new.up)
      refine along W hn.1 pm ym
        (thin_relation W pm (Indexed.sub W ht ym (fun _ m => (payload_iff.mp m).1)) hm ?_ ?_) s
      · intro x h
        obtain ⟨xf,g⟩ := payload_iff.mp h
        obtain ⟨_,_,d,_,c,y,yt,rfl⟩ := rel_pair.mp g
        obtain rfl := inj _ _ _ c p
        have b := payload_iff.mpr ⟨yt,xf⟩
        exact ⟨_,b,rel_pair.mpr ⟨h,b,rfl⟩⟩
      exact fun _ _ _ r s => (rel_pair.mp r).2.2.trans (rel_pair.mp s).2.2.symm
    refine small_sub W hn.1 (SmallIn.empty (empty_mem W am) (reg.1.1.sub l) l) pm ?_
    intro x h
    obtain ⟨_,_,d,b,c,_⟩ := rel_pair.mp (payload_iff.mp h).2
    exact (r ⟨d,b,c⟩).elim
  refine small_sub W hn.1 (regular_sum W H hn reg idx rm l sm) fm ?_
  intro p k
  obtain ⟨j,b,y,yt,rfl⟩ := mem_prod.mp (u.2.1 k)
  obtain ⟨i,d,_⟩ := fn.2 _ b
  have e := (pair_mem_prod.mp (fn.1 d)).2
  exact collect_iff.mpr ⟨k,i,e,rel_pair.mpr ⟨e,k,j,b,d,y,yt,rfl⟩⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Thin
end
