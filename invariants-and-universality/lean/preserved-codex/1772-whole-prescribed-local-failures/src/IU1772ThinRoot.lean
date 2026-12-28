import IU1772ThinPatterns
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


theorem join_cut (oz : OrdinalSet z) (high : High z z) (a : i ∈ z) (b : j ∈ z) :
    ∃ k ∈ z, i ∈ k ∧ j ∈ k := by
  rcases oz.2.2 _ a _ b with h|h|h
  · obtain ⟨k,l,r⟩ := high _ b
    exact ⟨_,l,oz.2.1 _ l _ r _ h,r⟩
  · subst i
    obtain ⟨k,l,r⟩ := high _ b
    exact ⟨_,l,r,r⟩
  obtain ⟨k,l,r⟩ := high _ a
  exact ⟨_,l,r,oz.2.1 _ l _ r _ h⟩

theorem root_cut (W : Space N) (hn : n ∈ N) (hz : Indexed N z) (oz : OrdinalSet z)
    (cf : Cof N z n) (nz : ∃ y, y ∈ z) (am : A ∈ N)
    (bm : b ∈ N) (sm : SmallIn N n b) :
    ∃ k ∈ z, ∀ x ∈ b, x ∈ collect e z A → x ∈ collect e k A := by
  let R := pairSep (fun x i => pair i x ∈ A ∧ ∀ j ∈ i, pair j x ∉ A) b z
  have v := two am bm
  have rm : R ∈ N := relation W bm hz.1 v _
    ((Test.edge W Slot.new Slot.new.up (parameter v 0).up.up).and
      (Test.every W Slot.new (Test.edge W Slot.new Slot.new.up.up (parameter v 0).up.up.up).not))
  have one (x) (_ : x ∈ b) (i) (iz : i ∈ z) (j) (jz : j ∈ z)
      (s : pair x i ∈ R) (r : pair x j ∈ R) : i = j := by
    rcases oz.2.2 _ iz _ jz with h|h|h
    · exact ((rel_pair.mp r).2.2.2 _ h (rel_pair.mp s).2.2.1).elim
    · exact h
    exact ((rel_pair.mp s).2.2.2 _ h (rel_pair.mp r).2.2.1).elim
  obtain ⟨k,l,r⟩ := press W hn hz oz cf nz bm sm rm one
  refine ⟨k,l,?_⟩
  intro x h g
  obtain ⟨xe,p⟩ := collect_iff.mp g
  obtain ⟨i,⟨iz,f,q⟩,_⟩ := oz.least p
  exact collect_iff.mpr ⟨xe,i,r _ h _ iz (rel_pair.mpr ⟨h,iz,f,q⟩),f⟩

theorem point_cut (W : Space N) (hn : n ∈ N) (hz : Indexed N z) (oz : OrdinalSet z)
    (cf : Cof N z n) (nz : ∃ y, y ∈ z) (em : e ∈ N)
    (gm : g ∈ N) (sm : SmallIn N n g) :
    ∃ k ∈ z, ∀ x ∈ e, ∀ y ∈ z, pair x y ∈ g → y ∈ k := by
  let R := pairSep (fun p y => ∃ x ∈ e, p = pair x y) g z
  have v := two em gm
  have rm : R ∈ N := relation W gm hz.1 v _
    (Test.someIn W (parameter v 0).up.up (Test.pairIs W Slot.new Slot.new.up Slot.new.up.up))
  obtain ⟨k,h,r⟩ := press W hn hz oz cf nz gm sm rm (by
    intro p _ y _ w _ a b
    obtain ⟨_,_,x,_,u⟩ := rel_pair.mp a
    obtain ⟨_,_,x',_,l⟩ := rel_pair.mp b
    exact (pair_inj.mp (u.symm.trans l)).2)
  exact ⟨k,h,fun x xe y yz l => r _ l _ yz (rel_pair.mpr ⟨l,yz,x,xe,rfl⟩)⟩

theorem cap_cut (ot : OrdinalSet t) (zt : z ∈ t)
    (cl : Reflects t (leastBound t (cap t e R)) z) (bd : Bounded t (cap t e R))
    {a f : El t → ZFSet.{u}} (top : ∀ j, Tier M e t t (a j) (f j))
    (r : Matrix (prod e t) R f) (j : El t) (jz : j.val ∈ z) :
    ∃ k ∈ z, ∀ x y, pair x y ∈ f j → y ∈ k := by
  obtain ⟨k,⟨kt,b,l⟩,_⟩ := ot.least (bd _ (ot.1 _ zt _ jz))
  refine ⟨k,cl _ jz _ kt (rel_pair.mpr ⟨j.property,kt,b,l⟩),?_⟩
  intro x y u
  obtain ⟨xa,yt⟩ := pair_mem_prod.mp ((top j).2.1 u)
  have xe := (top j).1 xa
  exact b _ yt (rel_pair.mpr ⟨j.property,yt,x,xe,(r.read j (pair_mem_prod.mpr ⟨xe,yt⟩)).mp u⟩)

end MixedBV.Ground.Relative.Native.Signed.Fusion.Thin
end
