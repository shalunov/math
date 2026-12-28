import IU1772CeilingSuccessors
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Ceiling
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d h l s Z I B₀ : ZFSet.{u}}
variable {P : InternalForcing M}
variable {S Z₀ Q Γ Ξ Ω Δ χ κ τ μ : ZFSet.{u}}


theorem regular_next_square (W : Space M) (H : Hyp M D L) (om : O ∈ M) (o : Digits O)
    (os : O ⊆ s) (hs : Indexed M s) (sq : Below M (prod s s) s)
    (ht : Indexed M t) (st : Next M s t) : Regular M t := by
  have ord := st.2.1.1
  refine ⟨st.2.1,ord,W.diagonal ht.1,?_⟩
  rintro I it ⟨f,fm,fn,cof⟩
  have im := indexed_part W ht ord it
  let R := pairSep (fun j x => ∃ z ∈ t, pair j z ∈ f ∧ (x = z ∨ x ∈ z)) I t
  have v := two ht.1 fm
  have rm : R ∈ M := relation W im.1 ht.1 v _
    (Test.someIn W (parameter v 0).up.up
      ((Test.edge W Slot.new.up.up Slot.new (parameter v 1).up.up.up).and
        ((Test.eq Slot.new.up Slot.new).or (Test.mem Slot.new.up Slot.new))))
  have row (j) (ji : j ∈ I) : Below M (payload t R j) s := by
    obtain ⟨z,k,u⟩ := fn.2 j ji
    have zt := (pair_mem_prod.mp (fn.1 k)).2
    have zm := W.down ht.1 zt
    refine restrict_below W (payload_mem' W ht.1 rm (W.down im.1 ji))
      (insert_mem W zm zm) hs.1 ?_ (add_one W hs.1 zm (previous W ht.1 st zt) om o os)
    intro x l
    obtain ⟨_,_,y,_,fy,e⟩ := rel_pair.mp (payload_iff.mp l).2
    exact mem_insert_iff.mpr (u _ fy ▸ e)
  have all : t ⊆ collect t I R := by
    intro x hx
    obtain ⟨j,hj,z,hz,k,r⟩ := cof x hx
    exact collect_iff.mpr ⟨hx,j,hj,rel_pair.mpr ⟨hj,hx,z,hz,k,r⟩⟩
  have a := restrict_below W ht.1 (collect_mem W ht.1 im.1 rm) (W.prod im.1 hs.1) all
    (join_family W H im hs ht rm row)
  have b := times W im.1 hs.1 hs.1 hs.1 (previous W ht.1 st it)
    (identity_below W hs.1 (fun _ l => l))
  exact st.2.1.2 _ st.1 (compose_injections W ht.1 (W.prod im.1 hs.1) hs.1 a
    (compose_injections W (W.prod im.1 hs.1) (W.prod hs.1 hs.1) hs.1 b sq))

theorem high_regular (W : Space M) (H : Hyp M D L) (om : O ∈ M) (o : Digits O)
    (sm : s ∈ M) (hs : Infinite M s) (os : O ⊆ s) :
    ∃ χ ∈ M, s ∈ χ ∧ Infinite M χ ∧ Regular M χ := by
  obtain ⟨n,nm,sn,inf,sq⟩ := square_above W H om o sm hs os
  obtain ⟨χ,cm,nc,ic,_⟩ := step_power W H nm inf
  have inc : O ⊆ n := fun _ l => inf.1.1.1 _ sn _ (os l)
  exact ⟨χ,cm,ic.1.1.1 _ nc.1 _ sn,ic,regular_next_square W H om o inc
    (self_index W nm inf) sq (self_index W cm ic) nc⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Ceiling
end
