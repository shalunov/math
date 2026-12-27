import IU1772ResolveActual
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

/- The actual table successor is regular in the same ground. -/
variable (W : Space M) (hypM : Hyp M D L) (hn : Indexed M n) (reg : Regular M n)
  (dn : D ∈ n) (hi : i ∈ D) (ht : Indexed M t) (nt : Next M n t)
include W hypM hn reg dn hi ht nt

theorem closed_segment (hz : z ∈ t) : SmallIn M t (insert z z) := by
  have hd := W.down hn.1 dn
  have ii := reg.1.1.1 _ dn _ hi
  have zm := W.down ht.1 hz
  have v := (two hd (W.down hd hi)).cons zm
  let R := pairSep (fun j x => j = i ∧ x ∈ z ∨ j = D ∧ x = z) n t
  have rm : R ∈ M := relation W hn.1 ht.1 v _
    (((Test.eq Slot.new.up (parameter v 2).up.up).and (Test.mem Slot.new (parameter v 0).up.up)).or
      ((Test.eq Slot.new.up (parameter v 1).up.up).and (Test.eq Slot.new (parameter v 0).up.up)))
  have sm (j) (hj : j ∈ n) : SmallIn M t (payload t R j) := by
    have pm := payload_mem' W ht.1 rm (W.down hn.1 hj)
    by_cases k : j = D
    · have s := room W hd dn hi hn.1 reg
        (SmallIn.empty (empty_mem W hd) (reg.1.1.sub dn) dn) zm (notMem_empty _)
      obtain ⟨a,b,c,d⟩ := s
      refine small_sub W ht.1 ⟨a,nt.2.1.1.1 _ nt.1 _ b,c,d⟩ pm ?_
      intro x hx
      rcases (rel_pair.mp (payload_iff.mp hx).2).2.2 with u|u
      · have m : D ∈ D := (u.1.symm.trans k) ▸ hi
        exact (mem_asymm m m).elim
      exact mem_insert_iff.mpr (.inl u.2)
    refine small_sub W ht.1 ⟨z,hz,nt.2.1.1.sub hz,identity_below W zm (fun _ l => l)⟩ pm ?_
    intro x hx
    exact (((rel_pair.mp (payload_iff.mp hx).2).2.2).resolve_right (fun h => k h.1)).2
  have b := successor_sum W hypM hn reg dn hi ht nt ht rm nt.1 sm
  refine small_sub W ht.1 b (insert_mem W zm zm) ?_
  intro x hx
  rcases mem_insert_iff.mp hx with rfl|k
  · exact collect_iff.mpr ⟨hz,D,dn,rel_pair.mpr ⟨dn,hz,.inr ⟨rfl,rfl⟩⟩⟩
  have xt := nt.2.1.1.1 _ hz _ k
  exact collect_iff.mpr ⟨xt,i,ii,rel_pair.mpr ⟨ii,xt,.inl ⟨rfl,k⟩⟩⟩

theorem successor_regular : Regular M t := by
  refine ⟨nt.2.1,nt.2.1.1,W.diagonal ht.1,?_⟩
  rintro I hI ⟨f,fm,fn,cof⟩
  let R := pairSep (fun j x => ∃ z ∈ t, pair j z ∈ f ∧ (x = z ∨ x ∈ z)) I t
  have v := two ht.1 fm
  have im := W.down ht.1 hI
  have rm : R ∈ M := relation W im ht.1 v _
    (Test.someIn W (parameter v 0).up.up
      ((Test.edge W Slot.new.up.up Slot.new (parameter v 1).up.up.up).and
        ((Test.eq Slot.new.up Slot.new).or (Test.mem Slot.new.up Slot.new))))
  have sm (j) (hj : j ∈ I) : SmallIn M t (payload t R j) := by
    obtain ⟨z,k,u⟩ := fn.2 j hj
    have hz := (pair_mem_prod.mp (fn.1 k)).2
    refine small_sub W ht.1 (closed_segment W hypM hn reg dn hi ht nt hz)
      (payload_mem' W ht.1 rm (W.down im hj)) ?_
    intro x l
    obtain ⟨_,_,y,_,fy,e⟩ := rel_pair.mp (payload_iff.mp l).2
    exact mem_insert_iff.mpr (u _ fy ▸ e)
  have b := successor_sum W hypM hn reg dn hi ht nt ht rm hI sm
  have sub : t ⊆ collect t I R := by
    intro x hx
    obtain ⟨j,hj,z,hz,k,r⟩ := cof x hx
    exact collect_iff.mpr ⟨hx,j,hj,rel_pair.mpr ⟨hj,hx,z,hz,k,r⟩⟩
  obtain ⟨a,ha,_,l⟩ := small_sub W ht.1 b ht.1 sub
  exact nt.2.1.2 _ ha l

end Fusion

end MixedBV.Ground.Relative.Native.Signed
end
